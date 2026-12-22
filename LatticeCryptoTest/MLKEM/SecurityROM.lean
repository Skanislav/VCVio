/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Security

/-!
# Tests for the IND-CCA bound of the random-oracle model of ML-KEM

These tests check that `MLKEM.romKEM_IND_CCA_Advantage_le` is usable through an ordinary import
of `LatticeCrypto.MLKEM.Security`: a module that sees only the public scope can prove the query
budget `FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries` of an adversary it defines, and
apply the bound to it.
-/

public section

open OracleComp OracleSpec ENNReal KEMScheme

namespace MLKEM.SecurityROMTest

variable (params : Params) (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)
  [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]

/-- The IND-CCA adversary against `romKEM` that makes no query and guesses `true`. -/
def silentAdversary : (romKEM params ring encoding prims).IND_CCA_Adversary where
  State := Unit
  preChallenge _ := pure ()
  postChallenge _ _ _ := pure true

/-! ## The query budget

The budget of `silentAdversary` is zero in both phases. The proof splits the budget predicate
into its four `IsQueryBoundP` components. This test fails if the predicate does not unfold for an
importer, since no adversary could then be given to `romKEM_IND_CCA_Advantage_le`. -/

/-- `silentAdversary` makes no hash query and no decapsulation query. -/
theorem silentAdversary_makesAtMostQueries :
    FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries
      (silentAdversary params ring encoding prims) 0 0 0 0 :=
  ⟨fun _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    fun _ _ _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩⟩

/-! ## The bound at zero budgets

With no query, the bound of `romKEM_IND_CCA_Advantage_le` keeps the PRF advantage, one
decryption-failure term, the four advantages of the one-time IND-CPA bound and the guessing term
`2⁻²⁵⁶`. This test fails if the theorem gains a hypothesis that an importer cannot discharge, or
if its constants change. -/

example {δ : ℝ≥0∞} (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ) :
    IND_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash))
        (silentAdversary params ring encoding prims) ≤
      2 * (prfJ params encoding prims).prfAdvantage
          (romPrfReduction (silentAdversary params ring encoding prims)) +
        2 * δ +
        2 * (2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
              (romKeysReduction (silentAdversary params ring encoding prims) 0 0) +
            2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims)
              (romEncReduction (silentAdversary params ring encoding prims) 0 0) +
            2 * (keygenExpansion prims).advantage
              (romKeygenExpansionReduction (silentAdversary params ring encoding prims) 0 0) +
            2 * (encExpansion prims).advantage
              (romEncExpansionReduction (silentAdversary params ring encoding prims) 0 0) +
          1 / 2 ^ 256) := by
  simpa using romKEM_IND_CCA_Advantage_le hδ (silentAdversary params ring encoding prims)
    (silentAdversary_makesAtMostQueries params ring encoding prims)

end MLKEM.SecurityROMTest
