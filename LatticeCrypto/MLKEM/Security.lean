/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLKEM.KEM
public import LatticeCrypto.MLKEM.SecurityExpansion
public import LatticeCrypto.MLKEM.Correctness.Delta
public import VCVio.CryptoFoundations.FujisakiOkamoto.SingleRO
public import VCVio.CryptoFoundations.FujisakiOkamoto.OWToIND

/-!
# IND-CCA security of ML-KEM in the random oracle model

ML-KEM (FIPS 203) is the implicit-rejection Fujisaki–Okamoto transform FO⊥̸_m of K-PKE: the
encryption coins and the shared key are `(K, r) = G(m ‖ H(ek))`, and a rejected ciphertext `c` is
answered with `J(z ‖ c)`. This file presents ML-KEM as `romKEM`, the single-random-oracle FO
transform `FujisakiOkamoto.singleRO` of `KPKE.asExplicitCoins`, and bounds its IND-CCA advantage.
In this scheme, `G` is a random oracle on `(H(ek), m)`, `H` is the concrete
`encapsulationKeyHash`, and `J` is the PRF `prfJ`.

## Relation to `MLKEM.asKEMScheme`

`romKEM` runs against an oracle for `G`; `MLKEM.asKEMScheme` calls the primitive `gEncaps`. The
bridge lemmas `simulateQ_romKEM_keygen`, `simulateQ_romKEM_encaps` and `simulateQ_romKEM_decaps`
answer `G` with a fixed table `g` (`romTableImpl g`). They show that key generation, encapsulation
and decapsulation of `romKEM` then become those of `asKEMScheme` at `primsWithG prims g`. This is
the primitive bundle whose `gEncaps` reads `g`. Decapsulation keys correspond along
`romDecapsKey`, which recomputes the stored hash `H(ek)`.

## The bound

`romKEM_IND_CCA_Advantage_le` composes, for an adversary with phase-split query budgets:

* `FujisakiOkamoto.singleRO_IND_CCA_Advantage_eq`, which moves to the two-RO game of the
  translated adversary `twoROAdversary adv` with twice the hash budget;
* `FujisakiOkamoto.IND_CCA_Advantage_le`, the composed FO bound in the `δ`-correctness of K-PKE;
* `AsymmEncAlg.ExplicitCoins.OW_CPA_Advantage_le_IND_CPA`, from OW-CPA to one-time IND-CPA with
  the guessing term `1 / |Message| = 2⁻²⁵⁶`;
* `KPKE.IND_CPA_OneTime_Advantage_le`, from one-time IND-CPA of the seed-expanded K-PKE to the
  seeded Module-LWE problems and the two seed-expansion problems.

`mlkem512_IND_CCA_Advantage_le`, `mlkem768_IND_CCA_Advantage_le` and
`mlkem1024_IND_CCA_Advantage_le` instantiate `δ = 2 · fips203FailureBound E` from
`KPKE.deltaCorrect_mlkem512`, `…768`, `…1024`. They depend on the **unproved** premise
`KPKE.CoefficientFailureBound`; `romKEM_IND_CCA_Advantage_le` takes `δ`-correctness as a
hypothesis and does not.

## Modelling gap

The bound is about `romKEM`, not about the standard with its concrete primitives:

* `G` is SHA3-512 in FIPS 203; here its use in encapsulation and decapsulation is a random
  oracle, while key generation still derives `(ρ, σ)` with the concrete function `prims.gKeygen`;
* `J` is SHAKE256 in FIPS 203; here it is assumed to be a PRF (`prfJ`);
* the seeded Module-LWE problems `mlkemMLWEKeysSeeded` and `mlkemMLWEEncSeeded`, and the
  seed-expansion problems `keygenExpansion` and `encExpansion`, are assumed hard. Nothing here
  relates them to the uniform-matrix Module-LWE problems or to properties of SHAKE;
* `romPrfReduction` draws the tables `Message → Coins` and `Message → SharedSecret` of the two
  hash oracles in full before it runs the adversary. Each table has `2²⁵⁶` entries, so the
  reduction is not an efficient program, and no lazily sampling reduction with the same advantage
  is stated here.

## Scope

* The results are in the classical random oracle model. An adversary with quantum
  (superposition) access to `G` is not covered.
* The scheme is FIPS 203 ML-KEM, not round-3 Kyber. Round-3 Kyber first replaces the message by
  `H′(μ)` and derives the key as `H(K̄, H′(c))`. The scheme `romKEM` does neither. Therefore the
  nested-random-oracle barrier that the anonymity paper describes for that variant (Section L,
  Fig. 19) does not arise here.
* IND-CCA does not imply anonymity, ciphertext collision-freeness or robustness. None of these
  is proved here. The scheme `romKEM` is not robust in the rejection sense: decapsulation of an
  invalid ciphertext returns `J(z ‖ c)` rather than a rejection symbol.

## References

- NIST FIPS 203, Section 3.2 (security properties)
- HHK17: A Modular Analysis of the Fujisaki-Okamoto Transformation (TCC 2017)
- CRYSTALS-KYBER (TCHES 2018), Section 3 (security analysis)
- K. Xagawa, *Anonymity of NIST PQC Round 3 KEMs* (EUROCRYPT 2022), Section L and Fig. 19, for the
  round-3 Kyber construction and its quantum-proof obstacles.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal AsymmEncAlg KEMScheme

namespace MLKEM

variable (params : Params) (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)

/-! ### The random-oracle ML-KEM -/

section ROM

/-- The PRF scheme modeling the implicit-rejection function `J(z ‖ c)` from FIPS 203.

The key space is `Seed32` (the fallback seed `z` stored in the decapsulation key), the domain
is the ciphertext type, and the range is `SharedSecret`. -/
def prfJ : PRFScheme Seed32 (KPKE.Ciphertext params encoding) SharedSecret where
  keygen := $ᵗ Seed32
  eval z c := prims.jReject z c.uEncoded c.vEncoded

/-- The primitive bundle `prims` with `G(m ‖ h)` read from the table `g` of the random oracle
of `romKEM`, which is indexed by `(h, m)` and returns `(r, K)`. -/
def primsWithG (g : PublicKeyHash × Message → Coins × SharedSecret) :
    Primitives params encoding :=
  { prims with gEncaps := fun m h => (g (h, m)).swap }

/-- `primsWithG` changes only `gEncaps`, which the table lemma reads. -/
private theorem primsWithG_gEncaps (g : PublicKeyHash × Message → Coins × SharedSecret) :
    (primsWithG params encoding prims g).gEncaps = fun m h => (g (h, m)).swap := rfl

/-- `primsWithG` changes only `gEncaps`, which key generation never reads. -/
private theorem keygenFromSeed_primsWithG (g : PublicKeyHash × Message → Coins × SharedSecret)
    (d : Seed32) :
    KPKE.keygenFromSeed ring encoding (primsWithG params encoding prims g) d =
      KPKE.keygenFromSeed ring encoding prims d := rfl

/-- `KPKE.encrypt` never reads `gEncaps`, so `primsWithG` does not change it. -/
private theorem encrypt_primsWithG (g : PublicKeyHash × Message → Coins × SharedSecret)
    (ek : KPKE.PublicKey params encoding) (msg : Message) (coins : Coins) :
    KPKE.encrypt ring encoding (primsWithG params encoding prims g) ek msg coins =
      KPKE.encrypt ring encoding prims ek msg coins := rfl

/-- The encapsulation-key hash never reads `gEncaps`, so `primsWithG` does not change it. -/
private theorem encapsulationKeyHash_primsWithG (g : PublicKeyHash × Message → Coins × SharedSecret)
    (ek : KPKE.PublicKey params encoding) :
    encapsulationKeyHash encoding (primsWithG params encoding prims g) ek =
      encapsulationKeyHash encoding prims ek := rfl

variable [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]

/-- **ML-KEM in the random oracle model.** The single-RO Fujisaki–Okamoto transform of K-PKE
with implicit rejection. The random oracle `G` maps `(H(ek), m)` to the coins and the shared key,
and `H` is `encapsulationKeyHash`. The PRF `prfJ` answers rejected ciphertexts. -/
noncomputable abbrev romKEM :=
  FujisakiOkamoto.singleRO (KPKE.asExplicitCoins params ring encoding prims)
    (encapsulationKeyHash encoding prims)
    (FujisakiOkamoto.implicitRejection (prfJ params encoding prims))

/-- The oracles of `romKEM` answered from the fixed table `g` for `G`; uniform queries are
forwarded to `ProbComp`. -/
noncomputable def romTableImpl (g : PublicKeyHash × Message → Coins × SharedSecret) :
    QueryImpl (FujisakiOkamoto.singleROOracleSpec PublicKeyHash Message Coins SharedSecret)
      ProbComp :=
  unifFwdAnswerImpl
    (QueryImpl.ofFn (spec := FujisakiOkamoto.singleROHashOracleSpec PublicKeyHash Message Coins
      SharedSecret) g)

/-- The ML-KEM decapsulation key of a `romKEM` secret key `((ek, dk_PKE), z)`. Its hash field is
recomputed as `H(ek)`, so the map is injective but not onto: decapsulation keys with an
inconsistent hash have no preimage. -/
def romDecapsKey
    (sk : (KPKE.PublicKey params encoding × KPKE.SecretKey params encoding) × Seed32) :
    DecapsulationKey params encoding where
  dkPKE := sk.1.2
  ekPKE := sk.1.1
  ekHash := encapsulationKeyHash encoding prims sk.1.1
  z := sk.2

/-- A computation lifted from `ProbComp` runs unchanged under `romTableImpl`. -/
private theorem simulateQ_romTable_probComp (g : PublicKeyHash × Message → Coins × SharedSecret)
    {α : Type} (oa : ProbComp α) :
    simulateQ (romTableImpl g)
      (liftM oa : OracleComp (FujisakiOkamoto.singleROOracleSpec PublicKeyHash Message Coins
        SharedSecret) α) = oa :=
  simulateQ_unifFwdAnswerImpl_liftM _ oa

/-- The hash query `G(x)` is answered by the table `g`. -/
private theorem simulateQ_romTable_query (g : PublicKeyHash × Message → Coins × SharedSecret)
    (x : PublicKeyHash × Message) :
    simulateQ (romTableImpl g)
      (HasQuery.query (spec := FujisakiOkamoto.singleROHashOracleSpec PublicKeyHash Message Coins
        SharedSecret) (m := OracleComp (FujisakiOkamoto.singleROOracleSpec PublicKeyHash Message
        Coins SharedSecret)) x) = pure (g x) := by
  rw [show (HasQuery.query (spec := FujisakiOkamoto.singleROHashOracleSpec PublicKeyHash Message
      Coins SharedSecret) (m := OracleComp (FujisakiOkamoto.singleROOracleSpec PublicKeyHash
      Message Coins SharedSecret)) x) = liftM ((FujisakiOkamoto.singleROOracleSpec PublicKeyHash
      Message Coins SharedSecret).query (.inr x)) from rfl]
  simp [romTableImpl, unifFwdAnswerImpl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
    QueryImpl.ofFn_apply]
  rfl

/-- Key generation of `romKEM` under the table `g` is ML-KEM key generation, with the secret key
mapped by `romDecapsKey`. -/
theorem simulateQ_romKEM_keygen (g : PublicKeyHash × Message → Coins × SharedSecret) :
    (fun ks => (ks.1, romDecapsKey params encoding prims ks.2)) <$>
        simulateQ (romTableImpl g) (romKEM params ring encoding prims).keygen =
      (asKEMScheme ring encoding (primsWithG params encoding prims g)).keygen := by
  simp only [romKEM, FujisakiOkamoto.singleRO, FujisakiOkamoto.scheme,
    FujisakiOkamoto.singleROVariant, KPKE.asExplicitCoins, FujisakiOkamoto.implicitRejection, prfJ,
    asKEMScheme, MLKEM.keygen, simulateQ_romTable_probComp, simulateQ_bind, simulateQ_pure,
    map_bind, bind_assoc, pure_bind, map_pure, keygenInternal, romDecapsKey,
    keygenFromSeed_primsWithG, encapsulationKeyHash_primsWithG]

/-- Encapsulation of `romKEM` under the table `g` is ML-KEM encapsulation at `primsWithG`. -/
theorem simulateQ_romKEM_encaps (g : PublicKeyHash × Message → Coins × SharedSecret)
    (ek : EncapsulationKey params encoding) :
    simulateQ (romTableImpl g) ((romKEM params ring encoding prims).encaps ek) =
      (asKEMScheme ring encoding (primsWithG params encoding prims g)).encaps ek := by
  simp only [romKEM, FujisakiOkamoto.singleRO, FujisakiOkamoto.scheme,
    FujisakiOkamoto.singleROVariant, KPKE.asExplicitCoins, FujisakiOkamoto.implicitRejection,
    asKEMScheme, simulateQ_romTable_probComp, simulateQ_romTable_query, simulateQ_bind,
    simulateQ_pure, encrypt_primsWithG, encapsulationKeyHash_primsWithG, primsWithG_gEncaps,
    encapsInternal, pure_bind, Prod.fst_swap, Prod.snd_swap]

/-- Decapsulation of `romKEM` under the table `g` is ML-KEM decapsulation at `primsWithG`, on the
decapsulation key `romDecapsKey sk`. -/
theorem simulateQ_romKEM_decaps (g : PublicKeyHash × Message → Coins × SharedSecret)
    (sk : (KPKE.PublicKey params encoding × KPKE.SecretKey params encoding) × Seed32)
    (c : Ciphertext params encoding) :
    simulateQ (romTableImpl g) ((romKEM params ring encoding prims).decaps sk c) =
      (asKEMScheme ring encoding (primsWithG params encoding prims g)).decaps
        (romDecapsKey params encoding prims sk) c := by
  simp only [romKEM, FujisakiOkamoto.singleRO, FujisakiOkamoto.scheme,
    FujisakiOkamoto.singleROVariant, KPKE.asExplicitCoins, FujisakiOkamoto.implicitRejection,
    prfJ, asKEMScheme, simulateQ_bind, simulateQ_romTable_query, bind_assoc,
    pure_bind, encrypt_primsWithG, primsWithG_gEncaps, decapsInternal, romDecapsKey,
    Prod.fst_swap, Prod.snd_swap]
  by_cases h : KPKE.encrypt ring encoding prims sk.1.1 (KPKE.decrypt ring encoding sk.1.2 c)
      (g (encapsulationKeyHash encoding prims sk.1.1, KPKE.decrypt ring encoding sk.1.2 c)).1 = c
  · simp only [h, ↓reduceIte, simulateQ_bind, simulateQ_romTable_query, simulateQ_pure, pure_bind]
  · simp only [eq_comm (a := c), h, ↓reduceIte, simulateQ_pure]
    rfl

end ROM

/-! ### Query budgets and named reductions -/

section Reductions

variable [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]

variable {params ring encoding prims}
variable (adv : (romKEM params ring encoding prims).IND_CCA_Adversary)

/-- The two-RO IND-CCA adversary `FujisakiOkamoto.singleToTwoRO` obtained from `adv`, against the
implicit-rejection U-transform of K-PKE. -/
noncomputable def twoROAdversary :
    IND_CCA_Adversary (FujisakiOkamoto.UTransformSecurity.uKEM
      (KPKE.asExplicitCoins params ring encoding prims) (prfJ params encoding prims)) :=
  FujisakiOkamoto.singleToTwoRO (KPKE.asExplicitCoins params ring encoding prims)
    (encapsulationKeyHash encoding prims)
    (FujisakiOkamoto.implicitRejection (prfJ params encoding prims)) adv

/-- **The PRF reduction against `J`.** `UTransformSecurity.prfReduction` of `twoROAdversary adv`. -/
noncomputable def romPrfReduction :
    PRFScheme.PRFAdversary (KPKE.Ciphertext params encoding) SharedSecret :=
  FujisakiOkamoto.UTransformSecurity.prfReduction (twoROAdversary adv)

/-- **The one-time IND-CPA reduction against K-PKE.** The OW-CPA reduction
`FujisakiOkamoto.indCcaOwCpaReduction` of `twoROAdversary adv` at the doubled hash budgets
`2 * qH₁` and `2 * qH₂`, turned into a one-time IND-CPA adversary by `owToIndCpaReduction`. -/
noncomputable def romIndCpaReduction (qH₁ qH₂ : ℕ) :
    AsymmEncAlg.IND_CPA_OneTime_Adversary (KPKE.concreteKPKE ring prims) :=
  (KPKE.asExplicitCoins params ring encoding prims).owToIndCpaReduction
    (FujisakiOkamoto.indCcaOwCpaReduction (KPKE.asExplicitCoins params ring encoding prims)
      (2 * qH₁) (2 * qH₂) (twoROAdversary adv))

/-- **The key generation Module-LWE reduction.** `sourcedKPKE.keysReduction` at the seeded
matrix source, applied to the relabelled `romIndCpaReduction`. -/
noncomputable def romKeysReduction (qH₁ qH₂ : ℕ) :
    LearningWithErrors.Adversary (mlkemMLWEKeysSeeded ring prims) :=
  sourcedKPKE.keysReduction params ring encoding (Pub := Seed32) prims.publicMatrix
    (KPKE.relabelAdversary ring prims (romIndCpaReduction adv qH₁ qH₂))

/-- **The encryption Module-LWE reduction.** `sourcedKPKE.encReduction` at the seeded matrix
source, applied to the relabelled `romIndCpaReduction`. -/
noncomputable def romEncReduction (qH₁ qH₂ : ℕ) :
    LearningWithErrors.Adversary (mlkemMLWEEncSeeded ring prims) :=
  sourcedKPKE.encReduction params ring encoding (Pub := Seed32) prims.publicMatrix
    (KPKE.relabelAdversary ring prims (romIndCpaReduction adv qH₁ qH₂))

/-- **The key generation expansion distinguisher.** `KPKE.keygenExpansionReduction` of
`romIndCpaReduction`. -/
noncomputable def romKeygenExpansionReduction (qH₁ qH₂ : ℕ) :
    Seed32 × RqVec params.k × RqVec params.k → ProbComp Bool :=
  KPKE.keygenExpansionReduction ring prims (romIndCpaReduction adv qH₁ qH₂)

/-- **The encryption expansion distinguisher.** `KPKE.encExpansionReduction` of
`romIndCpaReduction`. -/
noncomputable def romEncExpansionReduction (qH₁ qH₂ : ℕ) :
    RqVec params.k × RqVec params.k × Rq → ProbComp Bool :=
  KPKE.encExpansionReduction ring prims (romIndCpaReduction adv qH₁ qH₂)

end Reductions

/-! ### The IND-CCA bound -/

section IND_CCA

/-- The message space of ML-KEM has `2²⁵⁶` elements. -/
theorem card_message : (Fintype.card Message : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  norm_num

variable [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]
variable {params ring encoding prims}

/-- **IND-CCA security of ML-KEM in the random oracle model.** Suppose that K-PKE is `δ`-correct.
Suppose also that the adversary makes at most `qH₁` random-oracle and `qD₁` decapsulation queries
before the challenge, and at most `qH₂` and `qD₂` after it. Then its IND-CCA advantage against
`romKEM` is at most the composed FO bound at the doubled hash budgets `2 * qH₁`, `2 * qH₂`, with
one replacement. The bound has `2⁻²⁵⁶` plus the one-time IND-CPA bound of the seed-expanded K-PKE
in place of the OW-CPA advantage.

Every advantage on the right is that of a named reduction of `adv`:

* `romPrfReduction` against `prfJ`;
* `romKeysReduction` and `romEncReduction` against the seeded Module-LWE problems;
* `romKeygenExpansionReduction` and `romEncExpansionReduction` against the seed-expansion
  problems. -/
theorem romKEM_IND_CCA_Advantage_le {δ : ℝ≥0∞}
    (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ)
    (adv : (romKEM params ring encoding prims).IND_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      2 * (prfJ params encoding prims).prfAdvantage (romPrfReduction adv) +
      2 * (((2 * qH₁ + 2 * qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ) +
      2 * ((qD₁ : ℝ≥0∞) / 2 ^ 256) +
      2 * (((2 * (2 * qH₁ + 2 * qH₂) : ℕ) : ℝ≥0∞) * δ +
        ((2 * (2 * qH₁ + 2 * qH₂) + 1 : ℕ) : ℝ≥0∞) *
          ((2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
                (romKeysReduction adv qH₁ qH₂) +
              2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims)
                (romEncReduction adv qH₁ qH₂) +
              2 * (keygenExpansion prims).advantage (romKeygenExpansionReduction adv qH₁ qH₂) +
              2 * (encExpansion prims).advantage (romEncExpansionReduction adv qH₁ qH₂)) +
            1 / 2 ^ 256)) := by
  have hq := FujisakiOkamoto.singleToTwoRO_IND_CCA_MakesAtMostQueries
    (KPKE.asExplicitCoins params ring encoding prims) (encapsulationKeyHash encoding prims)
    (prf := prfJ params encoding prims) adv hQ
  have hFO := FujisakiOkamoto.IND_CCA_Advantage_le _ hδ (twoROAdversary adv) hq
  have hOW := (KPKE.asExplicitCoins params ring encoding prims).OW_CPA_Advantage_le_IND_CPA
    (FujisakiOkamoto.indCcaOwCpaReduction (KPKE.asExplicitCoins params ring encoding prims)
      (2 * qH₁) (2 * qH₂) (twoROAdversary adv))
  have hCPA := KPKE.IND_CPA_OneTime_Advantage_le ring prims (romIndCpaReduction adv qH₁ qH₂)
  rw [card_message] at hFO hOW
  rw [FujisakiOkamoto.singleRO_IND_CCA_Advantage_eq]
  refine hFO.trans ?_
  gcongr
  · exact le_rfl
  · exact hOW.trans (add_le_add_left hCPA _)

end IND_CCA

/-! ### The ML-KEM parameter sets

At each parameter set, with the concrete transforms and encoding, the `δ` of
`romKEM_IND_CCA_Advantage_le` is `2 · fips203FailureBound E` from `KPKE.deltaCorrect_mlkem512`,
`…768`, `…1024`. These corollaries depend on the **unproved** premise
`KPKE.CoefficientFailureBound`, taken as the hypothesis `hModel`. -/

section ParameterSets

open Concrete Correctness.FailureCertificate

/-- **IND-CCA security of ML-KEM-512 in the random oracle model**, `δ = 2 · 2^(-694/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-512 counts. -/
theorem mlkem512_IND_CCA_Advantage_le
    (prims : Primitives mlkem512 (concreteEncoding mlkem512))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 2 3 2 10 4)
      (failBitMass 17300 0 packed512) (failBitMass 17300 1 packed512))
    (adv : (romKEM mlkem512 concreteNTTRingOps (concreteEncoding mlkem512)
      prims).IND_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      2 * (prfJ _ _ prims).prfAdvantage (romPrfReduction adv) +
      2 * (((2 * qH₁ + 2 * qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 694)) +
      2 * ((qD₁ : ℝ≥0∞) / 2 ^ 256) +
      2 * (((2 * (2 * qH₁ + 2 * qH₂) : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 694) +
        ((2 * (2 * qH₁ + 2 * qH₂) + 1 : ℕ) : ℝ≥0∞) *
          ((2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded concreteNTTRingOps prims)
                (romKeysReduction adv qH₁ qH₂) +
              2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded concreteNTTRingOps prims)
                (romEncReduction adv qH₁ qH₂) +
              2 * (keygenExpansion prims).advantage (romKeygenExpansionReduction adv qH₁ qH₂) +
              2 * (encExpansion prims).advantage (romEncExpansionReduction adv qH₁ qH₂)) +
            1 / 2 ^ 256)) :=
  romKEM_IND_CCA_Advantage_le (KPKE.deltaCorrect_mlkem512 prims hModel) adv hQ

/-- **IND-CCA security of ML-KEM-768 in the random oracle model**, `δ = 2 · 2^(-824/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-768 counts. -/
theorem mlkem768_IND_CCA_Advantage_le
    (prims : Primitives mlkem768 (concreteEncoding mlkem768))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 3 2 2 10 4)
      (failBitMass 21300 0 packed768) (failBitMass 21300 1 packed768))
    (adv : (romKEM mlkem768 concreteNTTRingOps (concreteEncoding mlkem768)
      prims).IND_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      2 * (prfJ _ _ prims).prfAdvantage (romPrfReduction adv) +
      2 * (((2 * qH₁ + 2 * qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 824)) +
      2 * ((qD₁ : ℝ≥0∞) / 2 ^ 256) +
      2 * (((2 * (2 * qH₁ + 2 * qH₂) : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 824) +
        ((2 * (2 * qH₁ + 2 * qH₂) + 1 : ℕ) : ℝ≥0∞) *
          ((2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded concreteNTTRingOps prims)
                (romKeysReduction adv qH₁ qH₂) +
              2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded concreteNTTRingOps prims)
                (romEncReduction adv qH₁ qH₂) +
              2 * (keygenExpansion prims).advantage (romKeygenExpansionReduction adv qH₁ qH₂) +
              2 * (encExpansion prims).advantage (romEncExpansionReduction adv qH₁ qH₂)) +
            1 / 2 ^ 256)) :=
  romKEM_IND_CCA_Advantage_le (KPKE.deltaCorrect_mlkem768 prims hModel) adv hQ

/-- **IND-CCA security of ML-KEM-1024 in the random oracle model**, `δ = 2 · 2^(-874/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-1024 counts. -/
theorem mlkem1024_IND_CCA_Advantage_le
    (prims : Primitives mlkem1024 (concreteEncoding mlkem1024))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 4 2 2 11 5)
      (failBitMass 28400 0 packed1024) (failBitMass 28400 1 packed1024))
    (adv : (romKEM mlkem1024 concreteNTTRingOps (concreteEncoding mlkem1024)
      prims).IND_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      2 * (prfJ _ _ prims).prfAdvantage (romPrfReduction adv) +
      2 * (((2 * qH₁ + 2 * qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 874)) +
      2 * ((qD₁ : ℝ≥0∞) / 2 ^ 256) +
      2 * (((2 * (2 * qH₁ + 2 * qH₂) : ℕ) : ℝ≥0∞) * (2 * fips203FailureBound 874) +
        ((2 * (2 * qH₁ + 2 * qH₂) + 1 : ℕ) : ℝ≥0∞) *
          ((2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded concreteNTTRingOps prims)
                (romKeysReduction adv qH₁ qH₂) +
              2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded concreteNTTRingOps prims)
                (romEncReduction adv qH₁ qH₂) +
              2 * (keygenExpansion prims).advantage (romKeygenExpansionReduction adv qH₁ qH₂) +
              2 * (encExpansion prims).advantage (romEncExpansionReduction adv qH₁ qH₂)) +
            1 / 2 ^ 256)) :=
  romKEM_IND_CCA_Advantage_le (KPKE.deltaCorrect_mlkem1024 prims hModel) adv hQ

end ParameterSets

end MLKEM
