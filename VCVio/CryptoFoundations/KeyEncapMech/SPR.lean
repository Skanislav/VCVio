/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.KeyEncapMech.ANO
public import VCVio.CryptoFoundations.SecExp.StateOracle

/-!
# Strong pseudorandomness of KEM encapsulations under chosen-ciphertext attack

Strong pseudorandomness (SPR-CCA) compares an honest encapsulation `(c, k)` under the challenge
public key with a ciphertext drawn by a key-independent simulator `sim`, paired with a uniform key.
An encapsulation is SPR-CCA when an adversary with a decapsulation oracle cannot tell the two
apart. As in the IND-CCA game, the decapsulation oracle refuses the challenge ciphertext after
the challenge. The SPR-CCA adversary is an IND-CCA adversary; `SPR_CCA_Advantage` is the Boolean
distance between the real experiment and the ideal experiment.

`IND_CCA_Advantage_eq_boolDist` shows that IND-CCA is the distance between the real experiment and
the hybrid that keeps the honest ciphertext but replaces the key. `ANO_CCA_Advantage_le_SPR_CCA`
bounds the anonymity advantage of `KEMScheme.ANO_CCA_Game` by the SPR-CCA advantages of the two
lifts `ANO_CCA_Adversary.toSPR_CCA`, one for each position of the challenge key. Each lift runs
the anonymity adversary with a second, self-generated key pair whose decapsulations it answers
itself. Both results are stated in a `ProbCompRuntime.withStateOracle` runtime, where lifted
sampling commutes with the stateful oracle.

## References

* P. Grubbs, V. Maram and K. G. Paterson, *Anonymous, Robust Post-quantum Public Key Encryption*,
  EUROCRYPT 2022. DOI 10.1007/978-3-031-07082-2_15.
* K. Xagawa, *Anonymity of NIST PQC Round 3 KEMs*, EUROCRYPT 2022, for strong pseudorandomness
  (SPR-CCA) and its use to prove anonymity.
-/

public section

namespace KEMScheme

open OracleSpec OracleComp ENNReal MeasureTheory

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
  {kem : KEMScheme (OracleComp spec) K PK SK C}

/-! ## The SPR-CCA experiments -/

/-- An SPR-CCA adversary is a two-phase IND-CCA adversary. It sees the public key and may
decapsulate. It then distinguishes a challenge encapsulation, with the decapsulation oracle still
live except on the challenge ciphertext. -/
abbrev SPR_CCA_Adversary (kem : KEMScheme (OracleComp spec) K PK SK C) :=
  kem.IND_CCA_Adversary

/-- Real SPR-CCA experiment: the challenge is an honest encapsulation under the public key. -/
@[expose]
noncomputable def SPR_CCA_RealExperiment [DecidableEq C] (adversary : kem.SPR_CCA_Adversary) :
    OracleComp spec Bool := do
  let (pk, sk) ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl sk) (adversary.preChallenge pk)
  let (cStar, kStar) ← kem.encaps pk
  simulateQ (kem.IND_CCA_postChallengeImpl sk cStar) (adversary.postChallenge st cStar kStar)

/-- Hybrid SPR-CCA experiment: the challenge ciphertext is honest, the challenge key uniform. -/
@[expose]
noncomputable def SPR_CCA_HybridExperiment [DecidableEq C] [SampleableType K]
    (runtime : ProbCompRuntime (OracleComp spec)) (adversary : kem.SPR_CCA_Adversary) :
    OracleComp spec Bool := do
  let (pk, sk) ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl sk) (adversary.preChallenge pk)
  let (cStar, _) ← kem.encaps pk
  let kStar ← runtime.liftProbComp ($ᵗ K)
  simulateQ (kem.IND_CCA_postChallengeImpl sk cStar) (adversary.postChallenge st cStar kStar)

/-- Ideal SPR-CCA experiment: the challenge ciphertext comes from the key-independent simulator
`sim` and the challenge key is uniform. -/
@[expose]
noncomputable def SPR_CCA_IdealExperiment [DecidableEq C] [SampleableType K]
    (runtime : ProbCompRuntime (OracleComp spec)) (sim : ProbComp C)
    (adversary : kem.SPR_CCA_Adversary) : OracleComp spec Bool := do
  let (pk, sk) ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl sk) (adversary.preChallenge pk)
  let cStar ← runtime.liftProbComp sim
  let kStar ← runtime.liftProbComp ($ᵗ K)
  simulateQ (kem.IND_CCA_postChallengeImpl sk cStar) (adversary.postChallenge st cStar kStar)

/-- SPR-CCA advantage: the Boolean distance between the real and the ideal experiment. -/
@[expose]
noncomputable def SPR_CCA_Advantage [DecidableEq C] [SampleableType K]
    (runtime : ProbCompRuntime (OracleComp spec)) (sim : ProbComp C)
    (adversary : kem.SPR_CCA_Adversary) : ℝ≥0∞ :=
  (runtime.evalDist (kem.SPR_CCA_RealExperiment adversary)).boolDist
    (runtime.evalDist (kem.SPR_CCA_IdealExperiment runtime sim adversary))

/-! ## From anonymity adversaries to SPR-CCA adversaries -/

/-- Decapsulation handler of `ANO_CCA_Adversary.toSPR_CCA`. Base queries and decapsulation
queries for the key in position `j` go to the SPR-CCA oracles. Queries for the other position are
answered by decapsulating under the self-generated secret key `sk'`, refusing the ciphertext
`cStar` when one is given. -/
@[expose]
def ANO_CCA_toSPRImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C) (j : Bool)
    (sk' : SK) (cStar : Option C) :
    QueryImpl kem.ANO_CCA_oracleSpec (OracleComp kem.IND_CCA_oracleSpec) :=
  QueryImpl.add
    (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (spec + (C →ₒ Option K))))
    ⟨fun bc : Bool × C =>
      if bc.1 = j then
        (liftM ((C →ₒ Option K).query bc.2) : OracleComp (spec + (C →ₒ Option K)) (Option K))
      else if cStar = some bc.2 then pure none
      else simulateQ
        (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (spec + (C →ₒ Option K))))
        (kem.decaps sk' bc.2)⟩

/-- The SPR-CCA adversary that runs an anonymity adversary with the challenge public key in
position `j` and a self-generated key pair `(pk', sk')` in the other position. Decapsulation
queries for position `j` use the SPR-CCA oracle; those for the other position decapsulate under
`sk'`, refusing the challenge ciphertext after the challenge. -/
@[expose]
def ANO_CCA_Adversary.toSPR_CCA [DecidableEq C] (adversary : kem.ANO_CCA_Adversary) (j : Bool) :
    kem.SPR_CCA_Adversary where
  State := adversary.State × SK
  preChallenge pk := do
    let (pk', sk') ← simulateQ (r := OracleComp kem.IND_CCA_oracleSpec)
      (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (spec + (C →ₒ Option K))))
      kem.keygen
    let st ← simulateQ (kem.ANO_CCA_toSPRImpl j sk' none)
      (adversary.preChallenge (if j then pk' else pk) (if j then pk else pk'))
    return (st, sk')
  postChallenge p cStar kStar :=
    simulateQ (kem.ANO_CCA_toSPRImpl j p.2 (some cStar)) (adversary.postChallenge p.1 cStar kStar)

-- The name mirrors `IND_CPA_Adversary.toIND_CCA`, whose underscore is likewise exempt.
attribute [nolint defsWithUnderscore] ANO_CCA_Adversary.toSPR_CCA

/-- Base computations lifted into the SPR-CCA oracle world run unchanged under the
pre-challenge handler. -/
private lemma simulateQ_IND_CCA_preChallengeImpl_liftBase (sk : SK) {α : Type}
    (oa : OracleComp spec α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk)
      (simulateQ (r := OracleComp kem.IND_CCA_oracleSpec) (HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp (spec + (C →ₒ Option K)))) oa) = oa := by
  refine (QueryImpl.simulateQ_add_simulateQ_toQueryImpl_left (spec₂' := C →ₒ Option K)
    ((QueryImpl.id' spec).liftTarget (OracleComp spec)) ⟨kem.decaps sk⟩ oa).trans ?_
  simp

/-- Before the challenge, the SPR-CCA oracle composed with `ANO_CCA_toSPRImpl` is the two-key
ANO-CCA oracle, with the challenge secret key in position `j`. -/
private lemma simulateQ_IND_CCA_preChallengeImpl_toSPRImpl [DecidableEq C] (j : Bool)
    (sk sk' : SK) {α : Type} (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk)
        (simulateQ (kem.ANO_CCA_toSPRImpl j sk' none) oa) =
      simulateQ (kem.ANO_CCA_preChallengeImpl (if j then sk' else sk) (if j then sk else sk'))
        oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | ⟨b, c⟩
  · simp only [QueryImpl.compose, ANO_CCA_toSPRImpl, ANO_CCA_preChallengeImpl,
      IND_CCA_preChallengeImpl, ANO_CCA_oracleSpec, IND_CCA_oracleSpec, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inl]
    simp [HasQuery.toQueryImpl, QueryImpl.simulateQ_add_liftM_query_left]
  · simp only [QueryImpl.compose, ANO_CCA_toSPRImpl, ANO_CCA_preChallengeImpl,
      IND_CCA_preChallengeImpl, ANO_CCA_oracleSpec, IND_CCA_oracleSpec, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inr]
    cases b <;> cases j <;> simp [QueryImpl.simulateQ_add_liftM_query_right,
      QueryImpl.simulateQ_add_simulateQ_toQueryImpl_left]

/-- After the challenge, the SPR-CCA oracle composed with `ANO_CCA_toSPRImpl` is the two-key
ANO-CCA oracle refusing the challenge ciphertext, with the challenge secret key in
position `j`. -/
private lemma simulateQ_IND_CCA_postChallengeImpl_toSPRImpl [DecidableEq C] (j : Bool)
    (sk sk' : SK) (c : C) {α : Type} (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk c)
        (simulateQ (kem.ANO_CCA_toSPRImpl j sk' (some c)) oa) =
      simulateQ (kem.ANO_CCA_postChallengeImpl (if j then sk' else sk) (if j then sk else sk') c)
        oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | ⟨b, c'⟩
  · simp only [QueryImpl.compose, ANO_CCA_toSPRImpl, ANO_CCA_postChallengeImpl,
      IND_CCA_postChallengeImpl, ANO_CCA_oracleSpec, IND_CCA_oracleSpec, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inl]
    simp [HasQuery.toQueryImpl, QueryImpl.simulateQ_add_liftM_query_left]
  · simp only [QueryImpl.compose, ANO_CCA_toSPRImpl, ANO_CCA_postChallengeImpl,
      IND_CCA_postChallengeImpl, ANO_CCA_oracleSpec, IND_CCA_oracleSpec, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inr]
    by_cases hc : c' = c <;> cases b <;> cases j <;>
      simp [hc, eq_comm (a := c), QueryImpl.simulateQ_add_liftM_query_right,
        QueryImpl.simulateQ_add_simulateQ_toQueryImpl_left] <;> rfl

/-! ## Reductions in a state-oracle runtime -/

section StateOracle

variable {ι' : Type} {hashSpec : OracleSpec ι'} {σ : Type}
  {kem : KEMScheme (OracleComp (unifSpec + hashSpec)) K PK SK C}

/-- With lifted key generation, the two key pairs of a state-oracle experiment can be drawn in
either order. -/
private lemma evalDist_keygen_bind_keygen_swap (hashImpl : QueryImpl hashSpec (StateT σ ProbComp))
    (s₀ : σ) (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (F : PK × SK → PK × SK → OracleComp (unifSpec + hashSpec) Bool) :
    (ProbCompRuntime.withStateOracle hashImpl s₀).evalDist
        (kem.keygen >>= fun p => kem.keygen >>= fun p' => F p p') =
      (ProbCompRuntime.withStateOracle hashImpl s₀).evalDist
        (kem.keygen >>= fun p' => kem.keygen >>= fun p => F p p') := by
  have h := ProbCompRuntime.withStateOracle_evalDist_liftProbComp_bind_swap hashImpl s₀
    (liftM kg) kg F
  rwa [ProbCompRuntime.withStateOracle_liftProbComp, ← hkg] at h

/-- In a state-oracle runtime the IND-CCA advantage is the Boolean distance between the real
SPR-CCA experiment and the hybrid with an honest ciphertext and a uniform key. -/
theorem IND_CCA_Advantage_eq_boolDist [DecidableEq C] [SampleableType K]
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s₀ : σ)
    (adversary : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Advantage (ProbCompRuntime.withStateOracle hashImpl s₀) adversary =
      ((ProbCompRuntime.withStateOracle hashImpl s₀).evalDist
          (kem.SPR_CCA_RealExperiment adversary)).boolDist
        ((ProbCompRuntime.withStateOracle hashImpl s₀).evalDist
          (kem.SPR_CCA_HybridExperiment (ProbCompRuntime.withStateOracle hashImpl s₀)
            adversary)) := by
  set rt := ProbCompRuntime.withStateOracle hashImpl s₀
  let x : OracleComp (unifSpec + hashSpec) ((PK × SK) × adversary.State) := do
    let p ← kem.keygen
    let st ← simulateQ (kem.IND_CCA_preChallengeImpl p.2) (adversary.preChallenge p.1)
    pure (p, st)
  let y : OracleComp (unifSpec + hashSpec) (((PK × SK) × adversary.State) × (C × K)) := do
    let a ← x
    let ck ← kem.encaps a.1.1
    pure (a, ck)
  have hgame : kem.IND_CCA_Game rt adversary = x >>= fun a => rt.liftProbComp ($ᵗ Bool) >>=
      fun b => (kem.encaps a.1.1 >>= fun ck => rt.liftProbComp ($ᵗ K) >>= fun kRand =>
        simulateQ (kem.IND_CCA_postChallengeImpl a.1.2 ck.1)
          (adversary.postChallenge a.2 ck.1 (if b then ck.2 else kRand))) >>=
      fun b' => pure (b == b') := by
    simp only [IND_CCA_Game, x, bind_assoc, pure_bind]
  have hreal : rt.evalDist (kem.SPR_CCA_RealExperiment adversary) =
      rt.evalDist (y >>= fun a => rt.liftProbComp ($ᵗ K) >>= fun _ =>
        simulateQ (kem.IND_CCA_postChallengeImpl a.1.1.2 a.2.1)
          (adversary.postChallenge a.1.2 a.2.1 a.2.2)) := by
    rw [ProbCompRuntime.withStateOracle_evalDist_liftProbComp_bind_discard]
    simp only [SPR_CCA_RealExperiment, y, x, bind_assoc, pure_bind]
    rfl
  rw [IND_CCA_Advantage, hgame, ProbCompRuntime.withStateOracle_boolBias_hiddenBit, hreal]
  congr 2
  · simp only [y, x, bind_assoc, pure_bind, ↓reduceIte]
  · simp only [SPR_CCA_HybridExperiment, x, bind_assoc, pure_bind, Bool.false_eq_true,
      ↓reduceIte]

/-- Anonymity from strong pseudorandomness, in a state-oracle runtime and for a key generation that
is lifted sampling. The ANO-CCA advantage is at most the sum of the SPR-CCA advantages of the two
lifts `ANO_CCA_Adversary.toSPR_CCA`, one per position of the challenge key. The bound holds
against any key-independent ciphertext simulator `sim`. -/
theorem ANO_CCA_Advantage_le_SPR_CCA [DecidableEq C] [SampleableType K]
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s₀ : σ)
    (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg) (sim : ProbComp C)
    (adversary : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Advantage (ProbCompRuntime.withStateOracle hashImpl s₀) adversary ≤
      kem.SPR_CCA_Advantage (ProbCompRuntime.withStateOracle hashImpl s₀) sim
          (adversary.toSPR_CCA false) +
        kem.SPR_CCA_Advantage (ProbCompRuntime.withStateOracle hashImpl s₀) sim
          (adversary.toSPR_CCA true) := by
  set rt := ProbCompRuntime.withStateOracle hashImpl s₀
  have hreal : ∀ j, kem.SPR_CCA_RealExperiment (adversary.toSPR_CCA j) = (do
      let p ← kem.keygen
      let p' ← kem.keygen
      let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if j then p'.2 else p.2)
        (if j then p.2 else p'.2)) (adversary.preChallenge (if j then p'.1 else p.1)
          (if j then p.1 else p'.1))
      let ck ← kem.encaps p.1
      simulateQ (kem.ANO_CCA_postChallengeImpl (if j then p'.2 else p.2)
        (if j then p.2 else p'.2) ck.1) (adversary.postChallenge st ck.1 ck.2)) := by
    intro j
    simp only [SPR_CCA_RealExperiment, ANO_CCA_Adversary.toSPR_CCA, simulateQ_bind,
      simulateQ_pure, simulateQ_IND_CCA_preChallengeImpl_liftBase,
      simulateQ_IND_CCA_preChallengeImpl_toSPRImpl,
      simulateQ_IND_CCA_postChallengeImpl_toSPRImpl, bind_assoc, pure_bind]
  have hideal : ∀ j, kem.SPR_CCA_IdealExperiment rt sim (adversary.toSPR_CCA j) = (do
      let p ← kem.keygen
      let p' ← kem.keygen
      let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if j then p'.2 else p.2)
        (if j then p.2 else p'.2)) (adversary.preChallenge (if j then p'.1 else p.1)
          (if j then p.1 else p'.1))
      let c ← rt.liftProbComp sim
      let k ← rt.liftProbComp ($ᵗ K)
      simulateQ (kem.ANO_CCA_postChallengeImpl (if j then p'.2 else p.2)
        (if j then p.2 else p'.2) c) (adversary.postChallenge st c k)) := by
    intro j
    simp only [SPR_CCA_IdealExperiment, ANO_CCA_Adversary.toSPR_CCA, simulateQ_bind,
      simulateQ_pure, simulateQ_IND_CCA_preChallengeImpl_liftBase,
      simulateQ_IND_CCA_preChallengeImpl_toSPRImpl,
      simulateQ_IND_CCA_postChallengeImpl_toSPRImpl, bind_assoc, pure_bind]
  have hgame : kem.ANO_CCA_Advantage rt adversary =
      (rt.evalDist (kem.ANO_CCA_Experiment adversary true)).boolDist
        (rt.evalDist (kem.ANO_CCA_Experiment adversary false)) := by
    let x : OracleComp (unifSpec + hashSpec) (((PK × SK) × (PK × SK)) × adversary.State) := do
      let p0 ← kem.keygen
      let p1 ← kem.keygen
      let st ← simulateQ (kem.ANO_CCA_preChallengeImpl p0.2 p1.2)
        (adversary.preChallenge p0.1 p1.1)
      pure ((p0, p1), st)
    have h := ProbCompRuntime.withStateOracle_boolBias_hiddenBit hashImpl s₀ x fun a b =>
      kem.encaps (if b then a.1.2.1 else a.1.1.1) >>= fun ck =>
        simulateQ (kem.ANO_CCA_postChallengeImpl a.1.1.2 a.1.2.2 ck.1)
          (adversary.postChallenge a.2 ck.1 ck.2)
    simp only [x, bind_assoc, pure_bind] at h
    simp only [ANO_CCA_Advantage, ANO_CCA_Game, ANO_CCA_Experiment]
    exact h
  have hR1 : rt.evalDist (kem.SPR_CCA_RealExperiment (adversary.toSPR_CCA true)) =
      rt.evalDist (kem.ANO_CCA_Experiment adversary true) := by
    rw [hreal, evalDist_keygen_bind_keygen_swap hashImpl s₀ kg hkg]
    simp only [ANO_CCA_Experiment, ↓reduceIte]
    rfl
  have hI : rt.evalDist (kem.SPR_CCA_IdealExperiment rt sim (adversary.toSPR_CCA true)) =
      rt.evalDist (kem.SPR_CCA_IdealExperiment rt sim (adversary.toSPR_CCA false)) := by
    rw [hideal, hideal, evalDist_keygen_bind_keygen_swap hashImpl s₀ kg hkg]
    simp only [↓reduceIte, Bool.false_eq_true]
    rfl
  have hR0 : kem.SPR_CCA_RealExperiment (adversary.toSPR_CCA false) =
      kem.ANO_CCA_Experiment adversary false := by
    rw [hreal]
    simp only [ANO_CCA_Experiment, ↓reduceIte, Bool.false_eq_true]
  rw [hgame, SPR_CCA_Advantage, SPR_CCA_Advantage, hR0, hR1, hI, add_comm,
    Measure.boolDist_comm (rt.evalDist (kem.ANO_CCA_Experiment adversary false))]
  exact Measure.boolDist_triangle _ _ _

end StateOracle

end KEMScheme
