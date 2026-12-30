/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.SecurityANO

/-!
# Tests for the ANO-CCA bound of the random-oracle model of ML-KEM

These tests check that the ANO-CCA statements of `LatticeCrypto.MLKEM.SecurityANO` are usable
through an ordinary import. A module that sees only the public scope

- proves the query budget `FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries` of an adversary it
  defines and applies `MLKEM.romKEM_ANO_CCA_Advantage_le` to it;
- reads the bounds `MLKEM.romSprBound` and `MLKEM.romIndCcaBound` as sums of the advantages of
  named reductions;
- unfolds each of those reductions: the phases `hybridPhase` and `idealPhase` with their handler
  `refuseImpl`, and the six PR-CPA reductions of K-PKE with their two challenges.
-/

public section

open OracleComp OracleSpec ENNReal KEMScheme

namespace MLKEM.SecurityANOTest

section Bound

variable (params : Params) (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)
  [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]

/-- The ANO-CCA adversary against `romKEM` that makes no query and guesses `true`. -/
def silentAdversary : (romKEM params ring encoding prims).ANO_CCA_Adversary where
  State := Unit
  preChallenge _ _ := pure ()
  postChallenge _ _ _ := pure true

/-! ## The query budget

The budget of `silentAdversary` is zero in both phases. This test fails if the budget predicate
does not unfold for an importer. -/

/-- `silentAdversary` makes no hash query and no decapsulation query. -/
theorem silentAdversary_makesAtMostQueries :
    FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries
      (silentAdversary params ring encoding prims) 0 0 0 0 :=
  ⟨fun _ _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    fun _ _ _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩⟩

/-! ## The bound at zero budgets

`romKEM_ANO_CCA_Advantage_le` applied to `silentAdversary`: the two SPR-CCA bounds are at zero
budgets. This test fails if the theorem gains a hypothesis that an importer cannot discharge. -/

example {δ : ℝ≥0∞} (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ) :
    ANO_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash))
        (silentAdversary params ring encoding prims) ≤
      romSprBound ((silentAdversary params ring encoding prims).toSPR_CCA false) 0 0 0 0 δ +
        romSprBound ((silentAdversary params ring encoding prims).toSPR_CCA true) 0 0 0 0 δ := by
  simpa using romKEM_ANO_CCA_Advantage_le hδ (silentAdversary params ring encoding prims)
    (silentAdversary_makesAtMostQueries params ring encoding prims)

variable {params ring encoding prims}
  (adv : (romKEM params ring encoding prims).IND_CCA_Adversary) (qH₁ qD₁ qH₂ qD₂ : ℕ) (δ : ℝ≥0∞)

/-! ## The bounds as sums of named advantages

The example writes out `romSprBound` as the sum of these terms:

- three PRF advantages;
- the seeded Module-LWE and expansion advantages of the IND-CCA bound;
- the `δ` terms;
- the guessing terms over `2²⁵⁶`;
- the six advantages of `KPKE.prCpaBound` for each of `hitDistinguisher` and `outDistinguisher`.

This test fails if a bound definition is opaque to an importer, or if a term or a constant of the
bound changes. -/

open FujisakiOkamoto.UTransformSecurity in
example :
    romSprBound adv qH₁ qD₁ qH₂ qD₂ δ =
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
              1 / 2 ^ 256)) +
        (prfJ params encoding prims).prfAdvantage
          (prfPhaseReduction (hybridPhase (twoROAdversary adv))) +
        (prfJ params encoding prims).prfAdvantage
          (prfPhaseReduction (idealPhase (KPKE.uniformCiphertext encoding) (twoROAdversary adv))) +
        ((2 * (2 * qH₁ + 2 * qH₂ + qD₁ + qD₂) + 3 : ℕ) : ℝ≥0∞) * δ +
        ((2 * qH₁ + 2 * qH₂ : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        ((keygenExpansion prims).advantage
            (KPKE.prKeygenExpansionReduction ring prims (hitDistinguisher (twoROAdversary adv))) +
          (encExpansion prims).advantage
            (KPKE.prEncExpansionReduction ring prims (hitDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
            (KPKE.prKeysReduction ring prims (hitDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims)
            (KPKE.prEncReduction ring prims (hitDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
            (KPKE.prKeysRestoreReduction ring prims (hitDistinguisher (twoROAdversary adv))) +
          (keygenExpansion prims).advantage
            (KPKE.prKeygenRestoreReduction ring prims (hitDistinguisher (twoROAdversary adv)))) +
        ((keygenExpansion prims).advantage
            (KPKE.prKeygenExpansionReduction ring prims (outDistinguisher (twoROAdversary adv))) +
          (encExpansion prims).advantage
            (KPKE.prEncExpansionReduction ring prims (outDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
            (KPKE.prKeysReduction ring prims (outDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims)
            (KPKE.prEncReduction ring prims (outDistinguisher (twoROAdversary adv))) +
          LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
            (KPKE.prKeysRestoreReduction ring prims (outDistinguisher (twoROAdversary adv))) +
          (keygenExpansion prims).advantage
            (KPKE.prKeygenRestoreReduction ring prims
              (outDistinguisher (twoROAdversary adv)))) := by
  unfold romSprBound romIndCcaBound KPKE.prCpaBound
  rfl

-- `romIndCcaBound` is the bound of the IND-CCA theorem. Fails if `romIndCcaBound` is opaque.
example (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ)
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      romIndCcaBound adv qH₁ qD₁ qH₂ qD₂ δ :=
  romKEM_IND_CCA_Advantage_le hδ adv hQ

-- The SPR-CCA bound contains the IND-CCA bound. Fails if `romSprBound` is opaque.
example : romIndCcaBound adv qH₁ qD₁ qH₂ qD₂ δ ≤ romSprBound adv qH₁ qD₁ qH₂ qD₂ δ := by
  unfold romSprBound
  simp only [add_assoc]
  exact le_self_add

end Bound

/-! ## The phases of the SPR-CCA bound

The PRF advantages of `romSprBound` are those of `prfPhaseReduction` on `hybridPhase` and
`idealPhase`, whose post-challenge oracle is `refuseImpl`. Each equation holds by unfolding the
definition on its left. These tests fail if that definition is opaque to an importer. -/

section Phases

open FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

example (cStar : C) (t : (uSpec M R K).Domain) :
    refuseImpl (pke := pke) (prf := prf) cStar (.inl t) =
      (IND_CCA_oracleSpec (uKEM pke prf)).query (.inl t) := rfl

example (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) :
    hybridPhase adv pk = (do
      let st ← adv.preChallenge pk
      let msg ← (liftM ($ᵗ M : ProbComp M) : OracleComp (uSpec M R K + (C →ₒ Option K)) M)
      let r ← (liftM ((IND_CCA_oracleSpec (uKEM pke prf)).query (.inl (.inr (.inl msg)))) :
        OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) R)
      let k ← (liftM ($ᵗ K : ProbComp K) : OracleComp (uSpec M R K + (C →ₒ Option K)) K)
      simulateQ (refuseImpl (pke.encrypt pk msg r))
        (adv.postChallenge st (pke.encrypt pk msg r) k)) := rfl

example (sim : ProbComp C) (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) :
    idealPhase sim adv pk = (do
      let st ← adv.preChallenge pk
      let c ← (liftM sim : OracleComp (uSpec M R K + (C →ₒ Option K)) C)
      let k ← (liftM ($ᵗ K : ProbComp K) : OracleComp (uSpec M R K + (C →ₒ Option K)) K)
      simulateQ (refuseImpl c) (adv.postChallenge st c k)) := rfl

end Phases

/-! ## The PR-CPA reductions of K-PKE

The six reductions of `KPKE.prCpaBound` and the two challenges they run. Each equation holds by
unfolding the definition on its left. These tests fail if that definition is opaque to an
importer. -/

section Reductions

variable {params : Params} (ring : NTTRingOps) {encoding : Encoding params}
  (prims : Primitives params encoding)
  (D : KPKE.PublicKey params encoding → Message → KPKE.Ciphertext params encoding →
    ProbComp Bool)

example (x : Seed32 × RqVec params.k × RqVec params.k)
    (y : RqVec params.k × RqVec params.k × Rq) :
    KPKE.prChallenge ring prims D x y = (do
      let keys := KPKE.keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2
      let m ← $ᵗ Message
      D ⟨keys.1, x.1⟩ m
        (KPKE.encryptCore ring encoding (prims.publicMatrix x.1)
          (encoding.byteDecode12Vec keys.1) y.1 y.2.1 y.2.2 m)) := rfl

example (x : Seed32 × RqVec params.k × RqVec params.k) :
    KPKE.prSimChallenge ring prims D x = (do
      let keys := KPKE.keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2
      let m ← $ᵗ Message
      let c ← KPKE.uniformCiphertext encoding
      D ⟨keys.1, x.1⟩ m c) := rfl

example (x : Seed32 × RqVec params.k × RqVec params.k) :
    KPKE.prKeygenExpansionReduction ring prims D x =
      (encExpansion prims).real >>= KPKE.prChallenge ring prims D x := rfl

example (y : RqVec params.k × RqVec params.k × Rq) :
    KPKE.prEncExpansionReduction ring prims D y =
      (keygenExpansion prims).ideal >>= fun x => KPKE.prChallenge ring prims D x y := rfl

example (sample : Seed32 × TqVec params.k) :
    KPKE.prKeysReduction ring prims D sample = (do
      let r ← idealKPKE.encryptNoise params
      let m ← $ᵗ Message
      D ⟨encoding.byteEncode12Vec sample.2, sample.1⟩ m
        (KPKE.encryptCore ring encoding (prims.publicMatrix sample.1) sample.2
          r.1 r.2.1 r.2.2 m)) := rfl

example (sample : (Seed32 × TqVec params.k) × (RqVec params.k × Rq)) :
    KPKE.prEncReduction ring prims D sample = (do
      let m ← $ᵗ Message
      D ⟨encoding.byteEncode12Vec sample.1.2, sample.1.1⟩ m
        (KPKE.ciphertextOfUV encoding sample.2.1 sample.2.2 m)) := rfl

example (sample : Seed32 × TqVec params.k) :
    KPKE.prKeysRestoreReduction ring prims D sample = (do
      let m ← $ᵗ Message
      let c ← KPKE.uniformCiphertext encoding
      D ⟨encoding.byteEncode12Vec sample.2, sample.1⟩ m c) := rfl

example : KPKE.prKeygenRestoreReduction ring prims D = KPKE.prSimChallenge ring prims D := rfl

end Reductions

end MLKEM.SecurityANOTest
