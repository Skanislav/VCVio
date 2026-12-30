/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import LatticeCrypto.MLKEM.Security
public import LatticeCrypto.MLKEM.SecurityPRCPA
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SPRSecurity

/-!
# ANO-CCA security of ML-KEM in the random oracle model

This file bounds the anonymity advantage of `romKEM`, the random-oracle model of ML-KEM, in the
key-revealing anonymity game `KEMScheme.ANO_CCA_Game`. In this game the adversary sees both public
keys and has a decapsulation oracle under each key. It guesses which key a challenge encapsulation
was made under.

## The bound

* `romKEM_SPR_CCA_Advantage_le` bounds the SPR-CCA advantage (`KEMScheme.SPR_CCA_Advantage`) of
  `romKEM` against the ciphertext simulator `KPKE.uniformCiphertext` by `romSprBound`. The proof
  moves to the two-RO world with `FujisakiOkamoto.singleRO_SPR_CCA_Advantage_eq`. It then applies
  `FujisakiOkamoto.UTransformSecurity.SPR_CCA_Advantage_le` to `twoROAdversary adv` at the
  doubled hash budgets. It bounds the IND-CCA term by `romKEM_IND_CCA_Advantage_le` (collected in
  `romIndCcaBound`) and the two PR-CPA terms by `KPKE.PR_CPA_Advantage_le`.
* `romKEM_ANO_CCA_Advantage_le` bounds the ANO-CCA advantage by the SPR-CCA bounds of the two
  lifts `KEMScheme.ANO_CCA_Adversary.toSPR_CCA`, through
  `KEMScheme.ANO_CCA_Advantage_le_SPR_CCA`. A lift answers the decapsulation queries under its
  self-generated key itself, which costs two hash queries each
  (`FujisakiOkamoto.toSPR_CCA_singleRO_makesAtMostQueries`).
* `mlkem512_ANO_CCA_Advantage_le`, `mlkem768_ANO_CCA_Advantage_le` and
  `mlkem1024_ANO_CCA_Advantage_le` instantiate `δ = 2 · fips203FailureBound E` from
  `KPKE.deltaCorrect_mlkem512`, `…768`, `…1024`. They depend on the **unproved** premise
  `KPKE.CoefficientFailureBound`; `romKEM_ANO_CCA_Advantage_le` takes `δ`-correctness as a
  hypothesis and does not.

## Assumptions and scope

* The results are in the classical random oracle model. An adversary with quantum
  (superposition) access to `G` is not covered.
* `G` is a random oracle, and `J` is assumed to be a PRF (`prfJ`). The seeded Module-LWE problems
  `mlkemMLWEKeysSeeded` and `mlkemMLWEEncSeeded` and the seed-expansion problems
  `keygenExpansion` and `encExpansion` are assumed hard. Every advantage in the bound is that of
  a named reduction of the adversary.
* The PRF reductions and the PR-CPA distinguishers in `romSprBound` draw a hash table indexed by
  `Message` in full before they run the adversary. Each table has `2²⁵⁶` entries, so these
  reductions are not efficient programs, and no lazily sampling reduction with the same advantage
  is stated here.
* The game is the key-revealing `KEMScheme.ANO_CCA_Game`; robustness and collision-freeness of
  ciphertexts are not claimed.

## References

* P. Grubbs, V. Maram and K. G. Paterson, *Anonymous, Robust Post-quantum Public Key Encryption*,
  EUROCRYPT 2022. DOI 10.1007/978-3-031-07082-2_15.
* K. Xagawa, *Anonymity of NIST PQC Round 3 KEMs*, EUROCRYPT 2022, for strong pseudorandomness
  (SPR-CCA) and the anonymity of ML-KEM's predecessor.
* NIST FIPS 203.
-/

public section

open OracleComp OracleSpec ENNReal KEMScheme

namespace MLKEM

variable {params : Params} {ring : NTTRingOps} {encoding : Encoding params}
  {prims : Primitives params encoding}
  [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]

/-! ### The bounds -/

/-- The IND-CCA bound of `romKEM_IND_CCA_Advantage_le` for the adversary `adv` with phase-split
budgets `qH₁`, `qD₁`, `qH₂`, `qD₂` and a `δ`-correct K-PKE. -/
@[expose]
noncomputable def romIndCcaBound (adv : (romKEM params ring encoding prims).IND_CCA_Adversary)
    (qH₁ qD₁ qH₂ qD₂ : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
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
          1 / 2 ^ 256))

/-- The SPR-CCA bound of `romKEM_SPR_CCA_Advantage_le` against the simulator
`KPKE.uniformCiphertext`. It is the sum of these terms:

* the IND-CCA bound `romIndCcaBound`;
* the PRF advantages of `prfPhaseReduction` on the hybrid and ideal phases of
  `twoROAdversary adv`;
* a `δ` term and a guessing term at the doubled hash budgets;
* the PR-CPA bounds `KPKE.prCpaBound` of the distinguishers `hitDistinguisher` and
  `outDistinguisher` of `twoROAdversary adv`. -/
@[expose]
noncomputable def romSprBound (adv : (romKEM params ring encoding prims).IND_CCA_Adversary)
    (qH₁ qD₁ qH₂ qD₂ : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  romIndCcaBound adv qH₁ qD₁ qH₂ qD₂ δ +
    (prfJ params encoding prims).prfAdvantage
      (FujisakiOkamoto.UTransformSecurity.prfPhaseReduction
        (FujisakiOkamoto.UTransformSecurity.hybridPhase (twoROAdversary adv))) +
    (prfJ params encoding prims).prfAdvantage
      (FujisakiOkamoto.UTransformSecurity.prfPhaseReduction
        (FujisakiOkamoto.UTransformSecurity.idealPhase (KPKE.uniformCiphertext encoding)
          (twoROAdversary adv))) +
    ((2 * (2 * qH₁ + 2 * qH₂ + qD₁ + qD₂) + 3 : ℕ) : ℝ≥0∞) * δ +
    ((2 * qH₁ + 2 * qH₂ : ℕ) : ℝ≥0∞) / 2 ^ 256 +
    KPKE.prCpaBound ring prims
      (FujisakiOkamoto.UTransformSecurity.hitDistinguisher (twoROAdversary adv)) +
    KPKE.prCpaBound ring prims
      (FujisakiOkamoto.UTransformSecurity.outDistinguisher (twoROAdversary adv))

/-! ### SPR-CCA and ANO-CCA of `romKEM` -/

/-- **SPR-CCA security of ML-KEM in the random oracle model.** Suppose that K-PKE is `δ`-correct.
Suppose also that the adversary makes at most `qH₁` random-oracle and `qD₁` decapsulation queries
before the challenge, and at most `qH₂` and `qD₂` after it. Then its advantage in telling an
honest `romKEM` encapsulation from a `KPKE.uniformCiphertext` paired with a uniform key is at most
`romSprBound`. -/
theorem romKEM_SPR_CCA_Advantage_le {δ : ℝ≥0∞}
    (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ)
    (adv : (romKEM params ring encoding prims).IND_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    SPR_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash))
        (KPKE.uniformCiphertext encoding) adv ≤
      romSprBound adv qH₁ qD₁ qH₂ qD₂ δ := by
  have hq := FujisakiOkamoto.singleToTwoRO_IND_CCA_MakesAtMostQueries
    (KPKE.asExplicitCoins params ring encoding prims) (encapsulationKeyHash encoding prims)
    (prf := prfJ params encoding prims) adv hQ
  have hSPR := FujisakiOkamoto.UTransformSecurity.SPR_CCA_Advantage_le hδ
    (KPKE.uniformCiphertext encoding) (twoROAdversary adv) hq
  have hIND := romKEM_IND_CCA_Advantage_le hδ adv hQ
  rw [FujisakiOkamoto.singleRO_IND_CCA_Advantage_eq] at hIND
  rw [card_message] at hSPR
  rw [FujisakiOkamoto.singleRO_SPR_CCA_Advantage_eq]
  refine hSPR.trans ?_
  unfold romSprBound
  gcongr
  · exact hIND
  · exact KPKE.PR_CPA_Advantage_le ring prims _
  · exact KPKE.PR_CPA_Advantage_le ring prims _

/-- **ANO-CCA security of ML-KEM in the random oracle model.** Suppose that K-PKE is `δ`-correct.
Suppose also that the anonymity adversary makes at most `qH₁` random-oracle and `qD₁`
decapsulation queries (under either key) before the challenge, and at most `qH₂` and `qD₂` after
it. Then its advantage in the key-revealing game `KEMScheme.ANO_CCA_Game` against `romKEM` is at
most the sum of the SPR-CCA bounds `romSprBound` of its two lifts
`KEMScheme.ANO_CCA_Adversary.toSPR_CCA`. The hash budgets of these bounds are raised by the two
hash queries of each self-answered decapsulation. -/
theorem romKEM_ANO_CCA_Advantage_le {δ : ℝ≥0∞}
    (hδ : (KPKE.asExplicitCoins params ring encoding prims).deltaCorrect δ)
    (adv : (romKEM params ring encoding prims).ANO_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    ANO_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      romSprBound (adv.toSPR_CCA false) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂ δ +
        romSprBound (adv.toSPR_CCA true) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂ δ := by
  have hkg : (romKEM params ring encoding prims).keygen = liftM (do
      let (pk, sk) ← (KPKE.asExplicitCoins params ring encoding prims).keygen
      let fb ← (FujisakiOkamoto.implicitRejection (prfJ params encoding prims)).keygen
      return (pk, ((pk, sk), fb))) := by
    simp [romKEM, FujisakiOkamoto.singleRO, FujisakiOkamoto.scheme]
  refine (ANO_CCA_Advantage_le_SPR_CCA FujisakiOkamoto.singleROOracleImpl ∅ _ hkg
    (KPKE.uniformCiphertext encoding) adv).trans (add_le_add ?_ ?_) <;>
    exact romKEM_SPR_CCA_Advantage_le hδ _
      (FujisakiOkamoto.toSPR_CCA_singleRO_makesAtMostQueries adv _ hQ)

/-! ### The ML-KEM parameter sets

At each parameter set, with the concrete transforms and encoding, the `δ` of
`romKEM_ANO_CCA_Advantage_le` is `2 · fips203FailureBound E` from `KPKE.deltaCorrect_mlkem512`,
`…768`, `…1024`. These corollaries depend on the **unproved** premise
`KPKE.CoefficientFailureBound`, taken as the hypothesis `hModel`. -/

section ParameterSets

open Concrete Correctness.FailureCertificate

/-- **ANO-CCA security of ML-KEM-512 in the random oracle model**, `δ = 2 · 2^(-694/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-512 counts. -/
theorem mlkem512_ANO_CCA_Advantage_le
    (prims : Primitives mlkem512 (concreteEncoding mlkem512))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 2 3 2 10 4)
      (failBitMass 17300 0 packed512) (failBitMass 17300 1 packed512))
    (adv : (romKEM mlkem512 concreteNTTRingOps (concreteEncoding mlkem512)
      prims).ANO_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    ANO_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      romSprBound (adv.toSPR_CCA false) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 694) +
        romSprBound (adv.toSPR_CCA true) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 694) :=
  romKEM_ANO_CCA_Advantage_le (KPKE.deltaCorrect_mlkem512 prims hModel) adv hQ

/-- **ANO-CCA security of ML-KEM-768 in the random oracle model**, `δ = 2 · 2^(-824/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-768 counts. -/
theorem mlkem768_ANO_CCA_Advantage_le
    (prims : Primitives mlkem768 (concreteEncoding mlkem768))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 3 2 2 10 4)
      (failBitMass 21300 0 packed768) (failBitMass 21300 1 packed768))
    (adv : (romKEM mlkem768 concreteNTTRingOps (concreteEncoding mlkem768)
      prims).ANO_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    ANO_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      romSprBound (adv.toSPR_CCA false) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 824) +
        romSprBound (adv.toSPR_CCA true) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 824) :=
  romKEM_ANO_CCA_Advantage_le (KPKE.deltaCorrect_mlkem768 prims hModel) adv hQ

/-- **ANO-CCA security of ML-KEM-1024 in the random oracle model**, `δ = 2 · 2^(-874/5)`,
conditional on the unproved premise `KPKE.CoefficientFailureBound` at the ML-KEM-1024 counts. -/
theorem mlkem1024_ANO_CCA_Advantage_le
    (prims : Primitives mlkem1024 (concreteEncoding mlkem1024))
    (hModel : KPKE.CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 4 2 2 11 5)
      (failBitMass 28400 0 packed1024) (failBitMass 28400 1 packed1024))
    (adv : (romKEM mlkem1024 concreteNTTRingOps (concreteEncoding mlkem1024)
      prims).ANO_CCA_Adversary) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hQ : FujisakiOkamoto.singleRO_ANO_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    ANO_CCA_Advantage (FujisakiOkamoto.singleRORuntime (PKHash := PublicKeyHash)) adv ≤
      romSprBound (adv.toSPR_CCA false) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 874) +
        romSprBound (adv.toSPR_CCA true) (qH₁ + 2 * qD₁) qD₁ (qH₂ + 2 * qD₂) qD₂
          (2 * fips203FailureBound 874) :=
  romKEM_ANO_CCA_Advantage_le (KPKE.deltaCorrect_mlkem1024 prims hModel) adv hQ

end ParameterSets

end MLKEM
