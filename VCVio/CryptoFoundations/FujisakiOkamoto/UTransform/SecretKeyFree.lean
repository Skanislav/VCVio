/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Phase
public import VCVio.CryptoFoundations.AsymmEncAlg.PRCPA

/-!
# Secret-key-free run of an IND-CCA adversary on a given ciphertext

For the implicit-rejection U-transform `uKEM pke prf`, an IND-CCA adversary can be run without the
secret key once the hash oracles are simulated by tables. The coin oracle is an eager table
`g : M → R`. A lazy table `T` on ciphertexts answers a key query on `x` by
`T (encrypt pk x (g x))` and a decapsulation query on `c'` by `T c'`. The run below logs every
message queried to the coin or key oracle.

* `skFreeRun adv g pk c`: the pre-challenge phase, then a uniform key `k`, then the post-challenge
  phase on `(c, k)` with decapsulation refusing `c`. It returns the adversary's bit and the log.
* `outDistinguisher adv`, `hitDistinguisher adv`: the PR-CPA distinguishers that draw `g` and run
  `skFreeRun` on the given public key and ciphertext. The first outputs the adversary's bit, the
  second whether the given message was queried to the coin or key oracle.

They are the PR-CPA reductions of the SPR-CCA bound of `uKEM pke prf`
(`UTransformSecurity.SPR_CCA_Advantage_le`).
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ## The secret-key-free run -/

/-- The oracles of the secret-key-free run on the logged state `(T, log)`. A coin query on `x`
logs `x` and returns `g x`; a key query on `x` logs `x` and returns `T (encrypt pk x (g x))`;
decapsulation is `dec`. -/
@[expose]
noncomputable def skFreeImpl (g : M → R) (pk : PK)
    (dec : C → StateT (OwState M C K) ProbComp (Option K)) :
    QueryImpl (IND_CCA_oracleSpec (uKEM pke prf)) (StateT (OwState M C K) ProbComp) :=
  ccaHandler (pke := pke) (prf := prf) (fun x => g2Log x *> pure (g x))
    (fun x => g2Log x *> g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk x (g x)))) dec

/-- Secret-key-free decapsulation: the table `T` at the ciphertext. -/
@[expose]
noncomputable def skFreeDec (c' : C) : StateT (OwState M C K) ProbComp (Option K) :=
  some <$> g2Lazy (M := M) ((C →ₒ K).randomOracle c')

/-- The secret-key-free run of `adv` on the public key `pk` and the ciphertext `c`, with coin
table `g`. The pre-challenge phase runs from the empty table and log; then a uniform key `k` is
drawn; then the post-challenge phase runs on `(c, k)` with decapsulation refusing `c`. The result
is the adversary's bit and the messages queried to the coin or key oracle, in order. -/
@[expose]
noncomputable def skFreeRun (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (pk : PK)
    (c : C) : ProbComp (Bool × List M) :=
  (fun z => (z.1, z.2.2)) <$> (do
    let st ← simulateQ (skFreeImpl g pk skFreeDec) (adv.preChallenge pk)
    let k ← liftM ($ᵗ K : ProbComp K)
    simulateQ (skFreeImpl g pk fun c' => if c' = c then pure none else skFreeDec c')
      (adv.postChallenge st c k)).run ((∅ : (C →ₒ K).QueryCache), ([] : List M))

/-! ## The PR-CPA distinguishers -/

/-- PR-CPA distinguisher that draws a uniform coin table `g` and outputs the bit of the
secret-key-free run of `adv` on the given public key and ciphertext. It ignores the message. -/
@[expose]
noncomputable def outDistinguisher [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    pke.PR_CPA_Adversary := fun pk _ c => do
  let g ← $ᵗ (M → R)
  Prod.fst <$> skFreeRun adv g pk c

/-- PR-CPA distinguisher that draws a uniform coin table `g` and runs `adv` secret-key-free on the
given public key and ciphertext. It outputs whether the given message was queried to the coin or
key oracle. -/
@[expose]
noncomputable def hitDistinguisher [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    pke.PR_CPA_Adversary := fun pk m c => do
  let g ← $ᵗ (M → R)
  (fun z => decide (m ∈ z.2)) <$> skFreeRun adv g pk c

end FujisakiOkamoto.UTransformSecurity

end
