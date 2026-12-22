/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.KeyEncapMech.SPR
public import VCVioTest.CryptoFoundations.KEMAno

/-!
# Non-vacuity check for strong pseudorandomness

The toy KEM `KEMAnoTest.tagKem` on `Bool` uses the public key as its ciphertext, so a ciphertext
is never pseudorandom. The SPR-CCA adversary `tagSprAdv` keeps the public key and checks whether
the challenge ciphertext equals it, without querying the decapsulation oracle. Against an honest
encapsulation it always answers `true`. Against the uniform simulator `$ᵗ Bool` it answers `true`
with probability `1 / 2`. Its SPR-CCA advantage, the Boolean distance of the two experiments, is
therefore exactly `1 / 2`, so `KEMScheme.SPR_CCA_Advantage` separates this scheme from a
pseudorandom one.
-/

public section

open OracleSpec OracleComp ENNReal MeasureTheory

namespace KEMSprTest

open KEMAnoTest

/-- Keeps the public key and compares the challenge ciphertext with it; the challenge key and
the decapsulation oracle are ignored. -/
def tagSprAdv : tagKem.SPR_CCA_Adversary where
  State := Bool
  preChallenge pk := pure pk
  postChallenge pk c _ := pure (c == pk)

/-- The real experiment draws a key and compares the honest ciphertext, the public key itself,
with that key. -/
lemma tagSpr_real :
    tagKem.SPR_CCA_RealExperiment tagSprAdv =
      ($ᵗ Bool : ProbComp Bool) >>= fun k => pure (k == k) := by
  simp only [KEMScheme.SPR_CCA_RealExperiment, tagKem, bind_assoc, pure_bind]
  rfl

/-- The ideal experiment compares a uniform ciphertext with an independent uniform public key;
the uniform challenge key is unused. -/
lemma tagSpr_ideal :
    tagKem.SPR_CCA_IdealExperiment ProbCompRuntime.probComp ($ᵗ Bool) tagSprAdv =
      (do
        let pk : Bool ← $ᵗ Bool
        let c : Bool ← $ᵗ Bool
        let _ ← ($ᵗ Bool : ProbComp Bool)
        pure (c == pk) : ProbComp Bool) := by
  simp only [KEMScheme.SPR_CCA_IdealExperiment, tagKem, ProbCompRuntime.probComp_liftProbComp,
    bind_assoc, pure_bind]
  rfl

/-- The real experiment returns `true` with probability `1`. -/
lemma tagSpr_real_true :
    𝒟[tagKem.SPR_CCA_RealExperiment tagSprAdv] {true} = 1 := by
  simp only [tagSpr_real, beq_self_eq_true, OracleComp.evalDist_bind_const]
  simp

/-- The ideal experiment returns `true` with probability `1 / 2`. -/
lemma tagSpr_ideal_true :
    𝒟[tagKem.SPR_CCA_IdealExperiment ProbCompRuntime.probComp ($ᵗ Bool) tagSprAdv] {true} =
      1 / 2 := by
  rw [tagSpr_ideal]
  simp only [evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    lintegral_fintype, Fintype.sum_bool]
  simp only [evalDist_pure, Measure.dirac_apply' _ (measurableSet_singleton true),
    SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
  simp only [BEq.rfl, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, Nat.cast_ofNat,
    one_mul, beq_true, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem, zero_mul,
    add_zero, beq_false, Bool.not_true, zero_add, one_div]
  rw [ENNReal.inv_two_add_inv_two, one_mul, ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_mul]

/-- The tag adversary has SPR-CCA advantage exactly `1 / 2` against the uniform simulator. -/
theorem tagSprAdvantage :
    tagKem.SPR_CCA_Advantage ProbCompRuntime.probComp ($ᵗ Bool) tagSprAdv = 1 / 2 := by
  rw [KEMScheme.SPR_CCA_Advantage, ProbCompRuntime.probComp_evalDist,
    ProbCompRuntime.probComp_evalDist, Measure.boolDist, tagSpr_real_true, tagSpr_ideal_true]
  simp [ENNReal.absDiff, ENNReal.one_sub_inv_two, tsub_eq_zero_iff_le, ENNReal.inv_le_one]

end KEMSprTest
