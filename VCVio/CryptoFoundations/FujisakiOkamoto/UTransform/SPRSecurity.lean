/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SecretKeyFree
public import VCVio.CryptoFoundations.KeyEncapMech.SPR

/-!
# SPR-CCA security of the implicit-rejection U-transform

`uKEM pke prf` is the U-transform with implicit rejection keyed by the PRF `prf`. This file bounds
its SPR-CCA advantage (`KEMScheme.SPR_CCA_Advantage`) in the random-oracle world of
`UTransform.runtime`, against any key-independent ciphertext simulator `sim`.

`SPR_CCA_Advantage_le` bounds it by the sum of:

* the IND-CCA advantage of the same adversary;
* the PRF advantages of `prfPhaseReduction` on the two phases `hybridPhase adv` and
  `idealPhase sim adv`;
* `(2 * (qH₁ + qH₂ + qD₁ + qD₂) + 3) * δ` for a `δ`-correct `pke`, and `(qH₁ + qH₂) / |M|`;
* the PR-CPA advantages (`AsymmEncAlg.ExplicitCoins.PR_CPA_Advantage`) of `hitDistinguisher adv`
  and `outDistinguisher adv` against `sim`.

The proof is a chain of Boolean distances:

1. the real and the hybrid SPR-CCA experiments differ by the IND-CCA advantage
   (`KEMScheme.IND_CCA_Advantage_eq_boolDist`);
2. against eager hash tables, the hybrid and ideal experiments are the real runs of the phases
   `hybridPhase adv` and `idealPhase sim adv`, in which the post-challenge oracle is `refuseImpl`;
3. each real run of a phase is close to its secret-key-free run (`phase_boolDist_le`);
4. the secret-key-free run of the ideal phase is the ideal PR-CPA experiment of
   `outDistinguisher adv`;
5. the secret-key-free run of the hybrid phase is the real PR-CPA experiment of
   `outDistinguisher adv` with the coin table reprogrammed at the challenge message. The two
   differ only when the challenge message is queried to the coin or key oracle. That event is the
   real PR-CPA experiment of `hitDistinguisher adv`;
6. in the ideal PR-CPA experiment of `hitDistinguisher adv` the message is independent of the run,
   which logs at most `qH₁ + qH₂` messages.

The reductions `prfPhaseReduction`, `hitDistinguisher` and `outDistinguisher` draw a hash table
indexed by `M` in full before they run the adversary, so they are efficient programs only when
`M` is small.

## References

* P. Grubbs, V. Maram and K. G. Paterson, *Anonymous, Robust Post-quantum Public Key Encryption*,
  EUROCRYPT 2022. DOI 10.1007/978-3-031-07082-2_15.
* K. Xagawa, *Anonymity of NIST PQC Round 3 KEMs*, EUROCRYPT 2022, for strong pseudorandomness
  (SPR-CCA) of Fujisaki–Okamoto KEMs.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ## The two phases -/

/-- The oracles of `uKEM pke prf` forwarded to themselves, except that a decapsulation query on
`cStar` returns `none` without a query. -/
@[expose]
noncomputable def refuseImpl (cStar : C) :
    QueryImpl (IND_CCA_oracleSpec (uKEM pke prf))
      (OracleComp (IND_CCA_oracleSpec (uKEM pke prf))) :=
  ⟨fun t => match t with
    | .inl t => (IND_CCA_oracleSpec (uKEM pke prf)).query (.inl t)
    | .inr c => if c = cStar then pure none else
        (IND_CCA_oracleSpec (uKEM pke prf)).query (.inr c)⟩

/-- `refuseImpl cStar` forwards a query to the hash world. -/
lemma refuseImpl_apply_inl (cStar : C) (t : (uSpec M R K).Domain) :
    refuseImpl (pke := pke) (prf := prf) cStar (.inl t) =
      (IND_CCA_oracleSpec (uKEM pke prf)).query (.inl t) := by
  simp only [refuseImpl]

/-- `refuseImpl cStar` answers a decapsulation query on `cStar` by `none` and forwards the
others. -/
lemma refuseImpl_apply_inr (cStar c : C) :
    refuseImpl (pke := pke) (prf := prf) cStar (.inr c) =
      (if c = cStar then pure none else
        liftM ((IND_CCA_oracleSpec (uKEM pke prf)).query (.inr c)) :
        OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) (Option K)) := by
  simp only [refuseImpl]
  rfl

/-- A `ProbComp` computation lifted into the IND-CCA oracle world of `uKEM pke prf`. -/
@[expose]
noncomputable def liftCCA {α : Type} (x : ProbComp α) :
    OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α :=
  (liftM x : OracleComp (uSpec M R K + (C →ₒ Option K)) α)

/-- The hybrid SPR-CCA experiment of `adv` as one phase. It runs the pre-challenge phase, then
builds an honest ciphertext `encrypt pk msg (G msg)` of a uniform message with a coin query and
draws a uniform key. It ends with the post-challenge phase, whose decapsulation refuses the
ciphertext. -/
@[expose]
noncomputable def hybridPhase (adv : IND_CCA_Adversary (uKEM pke prf)) : Phase pke prf Bool :=
  fun pk => do
    let st ← adv.preChallenge pk
    let msg ← liftCCA ($ᵗ M : ProbComp M)
    let r ← (liftM ((IND_CCA_oracleSpec (uKEM pke prf)).query (.inl (.inr (.inl msg)))) :
      OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) R)
    let k ← liftCCA ($ᵗ K : ProbComp K)
    simulateQ (refuseImpl (pke.encrypt pk msg r)) (adv.postChallenge st (pke.encrypt pk msg r) k)

/-- The ideal SPR-CCA experiment of `adv` as one phase: the pre-challenge phase, then a simulated
ciphertext from `sim`, a uniform key, and the post-challenge phase with decapsulation refusing the
ciphertext. -/
@[expose]
noncomputable def idealPhase (sim : ProbComp C) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Phase pke prf Bool :=
  fun pk => do
    let st ← adv.preChallenge pk
    let c ← liftCCA sim
    let k ← liftCCA ($ᵗ K : ProbComp K)
    simulateQ (refuseImpl c) (adv.postChallenge st c k)

/-! ## Query budgets of the phases -/

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
private lemma isQueryBoundP_liftM_probComp {α : Type}
    (p : (uSpec M R K + (C →ₒ Option K)).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n))) (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (uSpec M R K + (C →ₒ Option K)) α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure]; exact isQueryBoundP_pure _ a 0
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := uSpec M R K + (C →ₒ Option K)) p
        (.inl (.inl n)) 0).2 fun h => absurd h (hp n)) ih

private lemma isQueryBoundP_simulateQ_refuseImpl {α : Type}
    (p : (IND_CCA_oracleSpec (uKEM pke prf)).Domain → Prop) [DecidablePred p] (cStar : C)
    {oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α} {n : ℕ}
    (h : IsQueryBoundP oa p n) :
    IsQueryBoundP (simulateQ (refuseImpl cStar) oa) p n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with t | c
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · simp only [refuseImpl]
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with t | c
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h ht
    · simp only [refuseImpl]
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h ht

/-- The hybrid phase makes the queries of both phases of `adv` and one more coin query. -/
lemma hybridPhase_makesAtMostQueries {adv : IND_CCA_Adversary (uKEM pke prf)}
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    (hybridPhase adv).MakesAtMostQueries (qH₁ + qH₂ + 1) (qD₁ + qD₂) := by
  intro pk
  constructor
  · refine isQueryBoundP_bind_le ((hq.1 pk).1) (fun st _ => ?_) (by omega : qH₁ + (qH₂ + 1) ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun msg _ => ?_) (by omega : 0 + (qH₂ + 1) ≤ _)
    refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      (fun r _ => ?_) (by omega : 1 + qH₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun k _ => ?_) (by omega : 0 + qH₂ ≤ _)
    exact isQueryBoundP_simulateQ_refuseImpl _ _ ((hq.2 st _ k).1)
  · refine isQueryBoundP_bind_le ((hq.1 pk).2) (fun st _ => ?_) (by omega : qD₁ + qD₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun msg _ => ?_) (by omega : 0 + qD₂ ≤ _)
    refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h)
      (fun r _ => ?_) (by omega : 0 + qD₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun k _ => ?_) (by omega : 0 + qD₂ ≤ _)
    exact isQueryBoundP_simulateQ_refuseImpl _ _ ((hq.2 st _ k).2)

/-- The ideal phase makes the queries of both phases of `adv`. -/
lemma idealPhase_makesAtMostQueries {sim : ProbComp C} {adv : IND_CCA_Adversary (uKEM pke prf)}
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    (idealPhase sim adv).MakesAtMostQueries (qH₁ + qH₂) (qD₁ + qD₂) := by
  intro pk
  constructor
  · refine isQueryBoundP_bind_le ((hq.1 pk).1) (fun st _ => ?_) (by omega : qH₁ + qH₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun c _ => ?_) (by omega : 0 + qH₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun k _ => ?_) (by omega : 0 + qH₂ ≤ _)
    exact isQueryBoundP_simulateQ_refuseImpl _ _ ((hq.2 st c k).1)
  · refine isQueryBoundP_bind_le ((hq.1 pk).2) (fun st _ => ?_) (by omega : qD₁ + qD₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun c _ => ?_) (by omega : 0 + qD₂ ≤ _)
    refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
      (fun k _ => ?_) (by omega : 0 + qD₂ ≤ _)
    exact isQueryBoundP_simulateQ_refuseImpl _ _ ((hq.2 st c k).2)

/-! ## Handlers through the phases -/

/-- A lifted `ProbComp` computation is answered by `ccaHandler` as the same lifted computation. -/
private lemma simulateQ_ccaHandler_liftM {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadLiftT ProbComp m] [LawfulMonadLiftT ProbComp m]
    (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) {α : Type} (x : ProbComp α) :
    simulateQ (ccaHandler (pke := pke) (prf := prf) coin hk dec) (liftCCA x) = liftM x := by
  change @simulateQ _ (uSpec M R K + (C →ₒ Option K)) m _
    (ccaHandler (pke := pke) (prf := prf) coin hk dec) α
    (liftComp (liftM x : OracleComp (uSpec M R K) α) (uSpec M R K + (C →ₒ Option K))) = _
  dsimp only [ccaHandler]
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftComp_left, QueryImpl.add_eq_hAdd,
    QueryImpl.simulateQ_add_liftM_left]
  rw [show (⟨fun n => (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n))⟩ :
      QueryImpl unifSpec m) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget m from rfl,
    simulateQ_liftTarget]
  simp

/-- `ccaHandler` after `refuseImpl cStar` is `ccaHandler` with decapsulation refusing `cStar`. -/
private lemma simulateQ_ccaHandler_refuseImpl {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadLiftT ProbComp m] (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) (cStar : C)
    {α : Type} (oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α) :
    simulateQ (ccaHandler (pke := pke) (prf := prf) coin hk dec)
        (simulateQ (refuseImpl cStar) oa) =
      simulateQ (ccaHandler (pke := pke) (prf := prf) coin hk
        fun c => if c = cStar then pure none else dec c) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with t | c
  · exact simulateQ_spec_query _ _
  · simp only [refuseImpl]
    split_ifs with hc
    · exact (ite_eq_left_iff.2 fun h => absurd hc h).symm
    · rw [simulateQ_spec_query]
      exact (ite_eq_right_iff.2 fun h => absurd h hc).symm

/-- A coin query is answered by `ccaHandler` with its coin handler. -/
private lemma simulateQ_ccaHandler_coin {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadLiftT ProbComp m] (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) (msg : M) :
    simulateQ (ccaHandler (pke := pke) (prf := prf) coin hk dec)
      (liftM ((IND_CCA_oracleSpec (uKEM pke prf)).query (.inl (.inr (.inl msg)))) :
        OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) R) = coin msg :=
  simulateQ_spec_query _ _

/-! ## The hybrid and ideal experiments as phases -/

omit [SampleableType M] in
private lemma evalDist_runtime_eq_table [Fintype M] (oa : OracleComp (uSpec M R K) Bool) :
    (UTransform.runtime (M := M) (R := R) (KD := M) (K := K)).evalDist oa =
      𝒟[do
        let g ← $ᵗ (M → R)
        let h ← $ᵗ (M → K)
        simulateQ (tableImpl g h) oa] := by
  unfold UTransform.runtime
  rw [ProbCompRuntime.withStateOracle_evalDist, evalDist_pair_run',
    evalDist_romImpl_run'_eq_table]

/-- Against fixed tables, the hybrid SPR-CCA experiment is the run of the hybrid phase: the key of
the honest encapsulation is never used. -/
private lemma simulateQ_tableImpl_hybrid (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R)
    (h : M → K) :
    simulateQ (tableImpl g h)
        (SPR_CCA_HybridExperiment UTransform.runtime adv) =
      simulateQ (tableImpl g h) (phaseRealExperiment (hybridPhase adv)) := by
  rw [simulateQ_tableImpl_phaseRealExperiment]
  simp [SPR_CCA_HybridExperiment, hybridPhase, simulateQ_bind, runtime_liftProbComp,
    simulateQ_tableImpl_liftM, simulateQ_tableImpl_keygen, simulateQ_tableImpl_encaps,
    simulateQ_tableImpl_pre, simulateQ_tableImpl_post, encChal, bind_assoc,
    simulateQ_ccaHandler_liftM, simulateQ_ccaHandler_coin, simulateQ_ccaHandler_refuseImpl]

/-- Against fixed tables, the ideal SPR-CCA experiment is the run of the ideal phase. -/
private lemma simulateQ_tableImpl_ideal (sim : ProbComp C)
    (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (h : M → K) :
    simulateQ (tableImpl g h)
        (SPR_CCA_IdealExperiment UTransform.runtime sim adv) =
      simulateQ (tableImpl g h) (phaseRealExperiment (idealPhase sim adv)) := by
  rw [simulateQ_tableImpl_phaseRealExperiment]
  simp [SPR_CCA_IdealExperiment, idealPhase, simulateQ_bind, runtime_liftProbComp,
    simulateQ_tableImpl_liftM, simulateQ_tableImpl_keygen, simulateQ_tableImpl_pre,
    simulateQ_tableImpl_post, bind_assoc, simulateQ_ccaHandler_liftM,
    simulateQ_ccaHandler_refuseImpl]

/-! ## Erasing the log of the secret-key-free run -/

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
private lemma liftM_run_stateT {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ ProbComp α).run s = x >>= fun a => pure (a, s) := rfl

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
private lemma projComm_g2Log (x : M) :
    ProjComm (Prod.fst : OwState M C K → (C →ₒ K).QueryCache) (g2Log x) (pure ()) :=
  fun s => by simp [g2Log]

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
private lemma projComm_g2Lazy (y : StateT (C →ₒ K).QueryCache ProbComp K) :
    ProjComm (Prod.fst : OwState M C K → (C →ₒ K).QueryCache) (g2Lazy y) y :=
  fun s => by
    change Prod.map id Prod.fst <$> ((fun r => (r.1, (r.2, s.2))) <$> y.run s.1) = y.run s.1
    rw [Functor.map_map]
    exact id_map (y.run s.1)

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
private lemma projComm_skFreeDec (c : C) :
    ProjComm (Prod.fst : OwState M C K → (C →ₒ K).QueryCache) (skFreeDec c) (fDec c) :=
  (projComm_g2Lazy _).map some

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
private lemma projComm_refuseDec (cStar c : C) :
    ProjComm (Prod.fst : OwState M C K → (C →ₒ K).QueryCache)
      (if c = cStar then pure none else skFreeDec c) (if c = cStar then pure none else fDec c) :=
  ProjComm.ite _ (fun _ => ProjComm.pure _) fun _ => projComm_skFreeDec c

/-- With its log erased, the secret-key-free handler is the handler of `phaseSimRun`. -/
private lemma projComm_skFreeImpl (g : M → R) (pk : PK)
    {dec₁ : C → StateT (OwState M C K) ProbComp (Option K)}
    {dec₂ : C → StateT (C →ₒ K).QueryCache ProbComp (Option K)}
    (hdec : ∀ c, ProjComm Prod.fst (dec₁ c) (dec₂ c)) {α : Type}
    (oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α) :
    ProjComm Prod.fst (simulateQ (skFreeImpl g pk dec₁) oa)
      (simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g)
        dec₂) oa) :=
  ProjComm.simulateQ (projComm_ccaHandler
    (fun x => (projComm_g2Log x).seqRight_unit (ProjComm.pure _))
    (fun x => (projComm_g2Log x).seqRight_unit (projComm_g2Lazy _)) hdec) oa

/-- The two phases of `adv` on the ciphertext `c`, with a uniform key between them and
decapsulation refusing `c` in the second phase. -/
private noncomputable def skBody (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) (c : C) :
    OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) Bool := do
  let st ← adv.preChallenge pk
  let k ← liftCCA ($ᵗ K : ProbComp K)
  simulateQ (refuseImpl c) (adv.postChallenge st c k)

/-- The secret-key-free run is one simulation of `skBody`. -/
private lemma skFreeRun_eq (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (pk : PK)
    (c : C) :
    skFreeRun adv g pk c = (fun z => (z.1, z.2.2)) <$>
      (simulateQ (skFreeImpl g pk skFreeDec) (skBody adv pk c)).run
        ((∅ : (C →ₒ K).QueryCache), ([] : List M)) := by
  simp only [skFreeRun, skBody, skFreeImpl, simulateQ_bind, simulateQ_ccaHandler_liftM,
    simulateQ_ccaHandler_refuseImpl]

/-- Consider a phase that runs the first phase of `adv`, draws `x` from `xs` and a uniform key, and
runs the second phase on the ciphertext `f x`, refusing it. Under the handler of `phaseSimRun`,
such a phase has the law of drawing `x` and running `adv` secret-key-free on `f x`. -/
private lemma evalDist_simRun_eq (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (pk : PK)
    {X : Type} (xs : ProbComp X) (f : X → C) :
    𝒟[(simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g)
          fDec) (adv.preChallenge pk) >>= fun st =>
        (liftM xs : StateT (C →ₒ K).QueryCache ProbComp X) >>= fun x =>
        (liftM ($ᵗ K : ProbComp K) : StateT (C →ₒ K).QueryCache ProbComp K) >>= fun k =>
        simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g)
          fun c' => if c' = f x then pure none else fDec c')
          (adv.postChallenge st (f x) k)).run' ∅] =
      𝒟[xs >>= fun x => Prod.fst <$> skFreeRun adv g pk (f x)] := by
  have hP := ((projComm_skFreeImpl g pk projComm_skFreeDec (adv.preChallenge pk)).bind
    fun st => (ProjComm.liftM xs).bind fun x => (ProjComm.liftM ($ᵗ K : ProbComp K)).bind
      fun k => projComm_skFreeImpl g pk (projComm_refuseDec (f x))
        (adv.postChallenge st (f x) k)) ((∅ : (C →ₒ K).QueryCache), ([] : List M))
  rw [StateT.run'_eq, ← hP]
  simp only [skFreeRun, Functor.map_map, StateT.run_bind, liftM_run_stateT, bind_assoc, pure_bind,
    map_bind]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-! ## The log of the secret-key-free run -/

/-- The message a query logs in the secret-key-free run: the queried message of a coin or key
query, and nothing for other queries. -/
private def hashMsg {M C : Type} : (ℕ ⊕ (M ⊕ M)) ⊕ C → List M
  | .inl (.inr (.inl x)) => [x]
  | .inl (.inr (.inr x)) => [x]
  | _ => []

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
private lemma skFreeDec_log (c : C) (s : OwState M C K) :
    ∀ z ∈ support ((skFreeDec c).run s), z.2.2 = s.2 := by
  intro z hz
  change z ∈ support ((Option.some <$> g2Lazy (M := M) ((C →ₒ K).randomOracle c) :
    StateT (OwState M C K) ProbComp (Option K)).run s) at hz
  simp only [StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  change w ∈ support ((fun r => (r.1, (r.2, s.2))) <$> ((C →ₒ K).randomOracle c).run s.1) at hw
  rw [support_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  rfl

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
private lemma refuseDec_log (cStar c : C) (s : OwState M C K) :
    ∀ z ∈ support ((if c = cStar then pure none else skFreeDec c :
      StateT (OwState M C K) ProbComp (Option K)).run s), z.2.2 = s.2 := by
  split_ifs
  · intro z hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · exact skFreeDec_log c s

/-- A query of the secret-key-free run appends its message to the log, if it has one. -/
private lemma skFreeImpl_log (g : M → R) (pk : PK)
    {dec : C → StateT (OwState M C K) ProbComp (Option K)}
    (hdec : ∀ c s, ∀ z ∈ support ((dec c).run s), z.2.2 = s.2)
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) (s : OwState M C K)
    (z : (IND_CCA_oracleSpec (uKEM pke prf)).Range t × OwState M C K)
    (hz : z ∈ support ((skFreeImpl g pk dec t).run s)) :
    z.2.2 = s.2 ++ hashMsg t := by
  rcases t with (n | x | x) | c
  · have key : ∀ w ∈ support ((liftM (liftM (unifSpec.query n) : ProbComp _) :
        StateT (OwState M C K) ProbComp (unifSpec.Range n)).run s), w.2 = s := by
      intro w hw
      rw [liftM_run_stateT] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨a, -, rfl⟩ := hw
      rfl
    exact (congrArg Prod.snd (key z hz)).trans (by simp [hashMsg])
  · have h : (g2Log x *> pure (g x) : StateT (OwState M C K) ProbComp R).run s =
        pure (g x, (s.1, s.2 ++ [x])) := rfl
    change z ∈ support ((g2Log x *> pure (g x) : StateT (OwState M C K) ProbComp R).run s) at hz
    rw [h, support_pure] at hz
    obtain rfl : z = (g x, (s.1, s.2 ++ [x])) := hz
    rfl
  · have h : (g2Log x *> g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk x (g x))) :
        StateT (OwState M C K) ProbComp K).run s =
        (fun r => (r.1, (r.2, s.2 ++ [x]))) <$>
          ((C →ₒ K).randomOracle (pke.encrypt pk x (g x))).run s.1 := rfl
    change z ∈ support ((g2Log x *> g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk x (g x))) :
        StateT (OwState M C K) ProbComp K).run s) at hz
    rw [h, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl
  · change z ∈ support ((dec c).run s) at hz
    rw [hdec c s z hz]
    simp [hashMsg]

/-- The body of the secret-key-free run makes the hash queries of both phases of `adv`. -/
private lemma skBody_isQueryBoundP {adv : IND_CCA_Adversary (uKEM pke prf)}
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) (pk : PK)
    (c : C) : (skBody adv pk c).IsQueryBoundP (· matches .inl (.inr _)) (qH₁ + qH₂) := by
  refine isQueryBoundP_bind_le ((hq.1 pk).1) (fun st _ => ?_) (by omega : qH₁ + qH₂ ≤ _)
  refine isQueryBoundP_bind_le (isQueryBoundP_liftM_probComp _ (fun _ h => by simp at h) _)
    (fun k _ => ?_) (by omega : 0 + qH₂ ≤ _)
  exact isQueryBoundP_simulateQ_refuseImpl _ _ ((hq.2 st c k).1)

/-- The secret-key-free run logs at most one message per hash query of `adv`. -/
private lemma skFreeRun_log_length {adv : IND_CCA_Adversary (uKEM pke prf)}
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) (g : M → R)
    (pk : PK) (c : C) : ∀ z ∈ support (skFreeRun adv g pk c), z.2.length ≤ qH₁ + qH₂ := by
  intro z hz
  rw [skFreeRun_eq, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h := (skBody_isQueryBoundP hq pk c).cost_le_of_mem_support_run_simulateQ
    (impl := skFreeImpl g pk skFreeDec) (fun s => s.2.length)
    (fun t _ s z hz => by
      rw [skFreeImpl_log g pk skFreeDec_log t s z hz, List.length_append]
      rcases t with (n | x | x) | c <;> simp [hashMsg])
    (fun t ht s z hz => by
      rw [skFreeImpl_log g pk skFreeDec_log t s z hz, List.length_append]
      rcases t with (n | x | x) | c <;> simp_all [hashMsg])
    _ w hw
  simpa using h

/-! ## Reprogramming the coin of the challenge message -/

/-- Before the message `msg` is queried, the secret-key-free runs for the coin tables `g` and
`Function.update g msg r` agree. They are coupled so that either `msg` is logged in the first run
or the two bits are equal. -/
private lemma relTriple_skFreeRun_update (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R)
    (msg : M) (r : R) (pk : PK) (c : C) :
    RelTriple (skFreeRun adv g pk c) (skFreeRun adv (Function.update g msg r) pk c)
      (fun a b => msg ∈ a.2 ∨ a.1 = b.1) := by
  rw [skFreeRun_eq, skFreeRun_eq]
  refine relTriple_map (relTriple_post_mono (relTriple_simulateQ_run_until_bad
    (skFreeImpl g pk skFreeDec) (skFreeImpl (Function.update g msg r) pk skFreeDec)
    (fun s₁ s₂ => s₁ = s₂) (fun s => msg ∈ s.2) (skBody adv pk c) ?_ ?_ _ _ (Or.inr rfl)) ?_)
  · rintro t s₁ s₂ rfl hb
    have hsame : ∀ oa : ProbComp ((IND_CCA_oracleSpec (uKEM pke prf)).Range t × OwState M C K),
        RelTriple oa oa (fun p₁ p₂ => msg ∈ p₁.2.2 ∨ (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2)) :=
      fun oa => relTriple_post_mono (relTriple_refl oa) fun a b h =>
        Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hbad : ∀ oa ob : ProbComp ((IND_CCA_oracleSpec (uKEM pke prf)).Range t ×
        OwState M C K), (∀ z ∈ support oa, msg ∈ z.2.2) →
        RelTriple oa ob (fun p₁ p₂ => msg ∈ p₁.2.2 ∨ (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2)) :=
      fun oa ob h => relTriple_post_mono (relTriple_prod (Q := fun _ => True) h
        fun _ _ => trivial) fun _ _ hab => Or.inl hab.1
    rcases t with (n | x | x) | c'
    · exact hsame _
    · by_cases hx : x = msg
      · subst hx
        exact hbad _ _ fun z hz => by
          rw [skFreeImpl_log g pk skFreeDec_log _ s₁ z hz]
          simp [hashMsg]
      · change RelTriple ((g2Log x *> pure (g x) : StateT (OwState M C K) ProbComp R).run s₁)
          ((g2Log x *> pure (Function.update g msg r x) :
            StateT (OwState M C K) ProbComp R).run s₁) _
        rw [Function.update_of_ne hx]
        exact hsame _
    · by_cases hx : x = msg
      · subst hx
        exact hbad _ _ fun z hz => by
          rw [skFreeImpl_log g pk skFreeDec_log _ s₁ z hz]
          simp [hashMsg]
      · change RelTriple ((g2Log x *> g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk x (g x))) :
            StateT (OwState M C K) ProbComp K).run s₁)
          ((g2Log x *> g2Lazy ((C →ₒ K).randomOracle
            (pke.encrypt pk x (Function.update g msg r x))) :
            StateT (OwState M C K) ProbComp K).run s₁) _
        rw [Function.update_of_ne hx]
        exact hsame _
    · exact hsame _
  · intro t s hb z hz
    rw [skFreeImpl_log g pk skFreeDec_log t s z hz]
    exact List.mem_append_left _ hb
  · rintro a b (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h

omit [DecidableEq C] [SampleableType M] [SampleableType K] in
/-- Reading a uniform coin table at `msg` has the law of reprogramming it at `msg` with a fresh
uniform coin. -/
private lemma evalDist_resample [Fintype M] (msg : M) (F : (M → R) → R → ProbComp Bool) :
    𝒟[($ᵗ (M → R) : ProbComp (M → R)) >>= fun g => F g (g msg)] =
      𝒟[($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        ($ᵗ R : ProbComp R) >>= fun r => F (Function.update g msg r) r] := by
  let φ : (M → R) × R → (M → R) × R := fun p => (Function.update p.1 msg p.2, p.1 msg)
  have hφ : Function.Involutive φ := fun p => by simp [φ]
  have hU := (SampleableType.map_uniformSample_evalDistEq_of_bijective hφ.bijective).bind_left
    fun p => F (Function.update p.1 msg p.2) p.2
  rw [bind_map_left] at hU
  have hL : 𝒟[($ᵗ (M → R) : ProbComp (M → R)) >>= fun g => F g (g msg)] =
      𝒟[($ᵗ ((M → R) × R) : ProbComp ((M → R) × R)) >>= fun p =>
        F (Function.update (φ p).1 msg (φ p).2) (φ p).2] := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind, φ, Function.update_idem, Function.update_eq_self]
    exact evalDist_bind_congr_of_support _ _ _ fun g _ => (OracleComp.evalDist_bind_const _ _).symm
  rw [hL, hU.evalDist_eq, SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]

/-! ## The secret-key-free runs as PR-CPA experiments -/

/-- The secret-key-free run of the ideal phase is the ideal PR-CPA experiment of
`outDistinguisher adv`. -/
private lemma evalDist_phaseSimRun_idealPhase [Fintype M] (sim : ProbComp C)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[phaseSimRun (idealPhase sim adv)] =
      𝒟[pke.PR_CPA_IdealExperiment sim (outDistinguisher adv)] := by
  have hG : ∀ (g : M → R) (pk : PK),
      𝒟[(simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g)
        fDec) (idealPhase sim adv pk)).run' ∅] =
        𝒟[sim >>= fun c => Prod.fst <$> skFreeRun adv g pk c] := by
    intro g pk
    refine Eq.trans (congrArg (fun p => 𝒟[p]) ?_) (evalDist_simRun_eq adv g pk sim fun c => c)
    simp only [idealPhase, simulateQ_bind, simulateQ_ccaHandler_liftM,
      simulateQ_ccaHandler_refuseImpl]
  unfold phaseSimRun AsymmEncAlg.ExplicitCoins.PR_CPA_IdealExperiment outDistinguisher
  refine (evalDist_bind_congr_of_support _ _
    (fun g => pke.keygen >>= fun ks => sim >>= fun c => Prod.fst <$> skFreeRun adv g ks.1 c)
    fun g _ => evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_).trans ?_
  · obtain ⟨pk, sk⟩ := ks
    exact hG g pk
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_
  obtain ⟨pk, sk⟩ := ks
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  exact (OracleComp.evalDist_bind_const _ _).symm

/-- The coupled runs of the PR-CPA real experiment: the challenge message, and the secret-key-free
run with the honest ciphertext under fresh coins. -/
private noncomputable def hitLeft [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (M × (Bool × List M)) := do
  let ks ← pke.keygen
  let m ← $ᵗ M
  let g ← $ᵗ (M → R)
  let r ← $ᵗ R
  let z ← skFreeRun adv g ks.1 (pke.encrypt ks.1 m r)
  pure (m, z)

/-- The secret-key-free run with the coin table reprogrammed at the challenge message. -/
private noncomputable def hitRight [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × List M) := do
  let ks ← pke.keygen
  let m ← $ᵗ M
  let g ← $ᵗ (M → R)
  let r ← $ᵗ R
  skFreeRun adv (Function.update g m r) ks.1 (pke.encrypt ks.1 m r)

private lemma evalDist_hitLeft_out [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[(fun a => a.2.1) <$> hitLeft adv] =
      𝒟[pke.PR_CPA_RealExperiment (outDistinguisher adv)] := by
  unfold hitLeft AsymmEncAlg.ExplicitCoins.PR_CPA_RealExperiment outDistinguisher
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  refine evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_
  obtain ⟨pk, sk⟩ := ks
  refine evalDist_bind_congr_of_support _ _ _ fun m _ => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

private lemma evalDist_hitLeft_hit [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[(fun a => decide (a.1 ∈ a.2.2)) <$> hitLeft adv] =
      𝒟[pke.PR_CPA_RealExperiment (hitDistinguisher adv)] := by
  unfold hitLeft AsymmEncAlg.ExplicitCoins.PR_CPA_RealExperiment hitDistinguisher
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  refine evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_
  obtain ⟨pk, sk⟩ := ks
  refine evalDist_bind_congr_of_support _ _ _ fun m _ => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The secret-key-free run of the hybrid phase is the run with the coin table reprogrammed at the
challenge message. -/
private lemma evalDist_phaseSimRun_hybridPhase [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[phaseSimRun (hybridPhase adv)] = 𝒟[Prod.fst <$> hitRight adv] := by
  have hG : ∀ (g : M → R) (pk : PK),
      𝒟[(simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g)
        fDec) (hybridPhase adv pk)).run' ∅] =
        𝒟[($ᵗ M : ProbComp M) >>= fun msg =>
          Prod.fst <$> skFreeRun adv g pk (pke.encrypt pk msg (g msg))] := by
    intro g pk
    refine Eq.trans (congrArg (fun p => 𝒟[p]) ?_)
      (evalDist_simRun_eq adv g pk ($ᵗ M) fun msg => pke.encrypt pk msg (g msg))
    simp only [hybridPhase, simulateQ_bind, simulateQ_ccaHandler_liftM,
      simulateQ_ccaHandler_coin, simulateQ_ccaHandler_refuseImpl, pure_bind]
  unfold phaseSimRun hitRight
  simp only [map_bind]
  refine (evalDist_bind_congr_of_support _ _
    (fun g => pke.keygen >>= fun ks => ($ᵗ M : ProbComp M) >>= fun msg =>
      Prod.fst <$> skFreeRun adv g ks.1 (pke.encrypt ks.1 msg (g msg)))
    fun g _ => evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_).trans ?_
  · obtain ⟨pk, sk⟩ := ks
    exact hG g pk
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ks _ => ?_
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun msg _ => ?_
  exact evalDist_resample msg fun g r => Prod.fst <$> skFreeRun adv g ks.1 (pke.encrypt ks.1 msg r)

/-- The secret-key-free run of the hybrid phase and the real PR-CPA experiment of
`outDistinguisher adv` differ only when the challenge message is queried, which is the real
PR-CPA experiment of `hitDistinguisher adv`. -/
private lemma boolDist_phaseSimRun_hybridPhase_le [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    (𝒟[pke.PR_CPA_RealExperiment (outDistinguisher adv)]).boolDist
        𝒟[phaseSimRun (hybridPhase adv)] ≤
      𝒟[pke.PR_CPA_RealExperiment (hitDistinguisher adv)] {true} := by
  have hC : RelTriple (hitLeft adv) (hitRight adv)
      (fun a b => decide (a.1 ∈ a.2.2) = true ∨ a.2.1 = b.1) := by
    unfold hitLeft hitRight
    refine relTriple_bind (relTriple_refl _) fun ks ks' hks => ?_
    cases hks
    refine relTriple_bind (relTriple_refl _) fun m m' hm => ?_
    cases hm
    refine relTriple_bind (relTriple_refl _) fun g g' hg => ?_
    cases hg
    refine relTriple_bind (relTriple_refl _) fun r r' hr => ?_
    cases hr
    rw [bind_pure_comp, ← id_map (skFreeRun adv (Function.update g m r) _ _)]
    exact relTriple_map (relTriple_post_mono
      (relTriple_skFreeRun_update adv g m r ks.1 (pke.encrypt ks.1 m r)) fun a b h => by
        simpa using h)
  have hT := measureETVDist_map_le_prEvent_of_relTriple (hitLeft adv) (hitRight adv)
    (fun a => a.2.1) Prod.fst (fun a => decide (a.1 ∈ a.2.2) = true) hC
  rw [← evalDist_hitLeft_out, evalDist_phaseSimRun_hybridPhase, ← evalDist_hitLeft_hit,
    ← prEvent_eq_evalDist_singleton, prEvent_map]
  refine le_trans ?_ hT
  unfold Measure.boolDist measureETVDist
  exact Measure.absDiff_apply_le_statEDist _ _ (measurableSet_singleton true)

/-- In the ideal PR-CPA experiment of `hitDistinguisher adv`, the uniform message is independent
of the run, which logs at most `qH₁ + qH₂` messages. -/
private lemma evalDist_hit_ideal_le [Fintype M] (sim : ProbComp C)
    {adv : IND_CCA_Adversary (uKEM pke prf)} {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    𝒟[pke.PR_CPA_IdealExperiment sim (hitDistinguisher adv)] {true} ≤
      ((qH₁ + qH₂ : ℕ) : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) := by
  rw [← prEvent_eq_evalDist_singleton]
  unfold AsymmEncAlg.ExplicitCoins.PR_CPA_IdealExperiment hitDistinguisher
  refine prEvent_bind_le_of_forall_le _ _ _ fun ks => ?_
  obtain ⟨pk, sk⟩ := ks
  dsimp only
  have hswap : (($ᵗ M : ProbComp M) >>= fun m => sim >>= fun c =>
      ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        (fun z => decide (m ∈ z.2)) <$> skFreeRun adv g pk c) =ᵈ
      (sim >>= fun c => ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        skFreeRun adv g pk c >>= fun z => ($ᵗ M : ProbComp M) >>= fun m =>
          pure (decide (m ∈ z.2))) := by
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun c => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun g => ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun g => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  rw [bind_pure_comp, prEvent_map]
  simp only [decide_eq_true_eq]
  exact (SampleableType.prEvent_uniformSample_mem_le z.2).trans
    (ENNReal.div_le_div_right (by exact_mod_cast skFreeRun_log_length hq g pk c z hz) _)

/-! ## The SPR-CCA bound -/

/-- **SPR-CCA bound for the implicit-rejection U-transform in the random oracle model.** Let the
adversary have phase-split query budgets `(qH₁, qD₁, qH₂, qD₂)` and let `pke` be `δ`-correct. Then
the SPR-CCA advantage of `uKEM pke prf` against the simulator `sim` is at most the sum of:

* the IND-CCA advantage of the same adversary;
* the PRF advantages of `prfPhaseReduction` on `hybridPhase adv` and on `idealPhase sim adv`;
* `(2 * (qH₁ + qH₂ + qD₁ + qD₂) + 3) * δ` and `(qH₁ + qH₂) / |M|`;
* the PR-CPA advantages of `hitDistinguisher adv` and `outDistinguisher adv` against `sim`. -/
theorem SPR_CCA_Advantage_le [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ) (sim : ProbComp C)
    (adv : IND_CCA_Adversary (uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    SPR_CCA_Advantage UTransform.runtime sim adv ≤
      IND_CCA_Advantage UTransform.runtime adv +
      prf.prfAdvantage (prfPhaseReduction (hybridPhase adv)) +
      prf.prfAdvantage (prfPhaseReduction (idealPhase sim adv)) +
      ((2 * (qH₁ + qH₂ + qD₁ + qD₂) + 3 : ℕ) : ℝ≥0∞) * δ +
      ((qH₁ + qH₂ : ℕ) : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
      pke.PR_CPA_Advantage sim (hitDistinguisher adv) +
      pke.PR_CPA_Advantage sim (outDistinguisher adv) := by
  have h1 : IND_CCA_Advantage UTransform.runtime adv =
      (UTransform.runtime.evalDist (SPR_CCA_RealExperiment adv)).boolDist
        (UTransform.runtime.evalDist (SPR_CCA_HybridExperiment UTransform.runtime adv)) :=
    IND_CCA_Advantage_eq_boolDist UTransform.queryImpl (∅, ∅) adv
  have h2H : UTransform.runtime.evalDist (SPR_CCA_HybridExperiment UTransform.runtime adv) =
      UTransform.runtime.evalDist (phaseRealExperiment (hybridPhase adv)) := by
    rw [evalDist_runtime_eq_table, evalDist_runtime_eq_table]
    simp only [simulateQ_tableImpl_hybrid]
  have h2I : UTransform.runtime.evalDist (SPR_CCA_IdealExperiment UTransform.runtime sim adv) =
      UTransform.runtime.evalDist (phaseRealExperiment (idealPhase sim adv)) := by
    rw [evalDist_runtime_eq_table, evalDist_runtime_eq_table]
    simp only [simulateQ_tableImpl_ideal]
  have h3H := phase_boolDist_le hδ (hybridPhase adv) (hybridPhase_makesAtMostQueries hq)
  have h3I := phase_boolDist_le hδ (idealPhase sim adv) (idealPhase_makesAtMostQueries hq)
  have h5 := boolDist_phaseSimRun_hybridPhase_le adv
  have h6 : 𝒟[pke.PR_CPA_RealExperiment (hitDistinguisher adv)] {true} ≤
      ((qH₁ + qH₂ : ℕ) : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
        pke.PR_CPA_Advantage sim (hitDistinguisher adv) :=
    (Measure.apply_true_le_add_boolDist _ _).trans
      (add_le_add (evalDist_hit_ideal_le sim hq) le_rfl)
  have hδ' : ((qH₁ + qH₂ + 1 + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ +
      ((qH₁ + qH₂ + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ =
      ((2 * (qH₁ + qH₂ + qD₁ + qD₂) + 3 : ℕ) : ℝ≥0∞) * δ := by
    rw [← add_mul, ← Nat.cast_add]
    congr 2
    omega
  rw [evalDist_phaseSimRun_idealPhase sim adv] at h3I
  unfold SPR_CCA_Advantage
  rw [h2I]
  set PR := UTransform.runtime.evalDist (SPR_CCA_RealExperiment adv)
  set PH := UTransform.runtime.evalDist (SPR_CCA_HybridExperiment UTransform.runtime adv)
  set PI := UTransform.runtime.evalDist (phaseRealExperiment (idealPhase sim adv))
  set SH := 𝒟[phaseSimRun (hybridPhase adv)]
  set OR := 𝒟[pke.PR_CPA_RealExperiment (outDistinguisher adv)]
  set OI := 𝒟[pke.PR_CPA_IdealExperiment sim (outDistinguisher adv)]
  have hOI : OI.boolDist PI ≤ prf.prfAdvantage (prfPhaseReduction (idealPhase sim adv)) +
      ((qH₁ + qH₂ + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ := by
    rw [Measure.boolDist_comm]
    exact h3I
  have hHS : PH.boolDist SH ≤ prf.prfAdvantage (prfPhaseReduction (hybridPhase adv)) +
      ((qH₁ + qH₂ + 1 + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ := by
    rw [h2H]
    exact h3H
  have hSO : SH.boolDist OR ≤ ((qH₁ + qH₂ : ℕ) : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
      pke.PR_CPA_Advantage sim (hitDistinguisher adv) := by
    rw [Measure.boolDist_comm]
    exact h5.trans h6
  calc PR.boolDist PI
      ≤ PR.boolDist PH + (PH.boolDist SH + (SH.boolDist OR + (OR.boolDist OI + OI.boolDist PI))) :=
        (Measure.boolDist_triangle _ PH _).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle _ SH _).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle _ OR _).trans (add_le_add le_rfl
              (Measure.boolDist_triangle _ OI _))))))
    _ ≤ IND_CCA_Advantage UTransform.runtime adv +
          ((prf.prfAdvantage (prfPhaseReduction (hybridPhase adv)) +
            ((qH₁ + qH₂ + 1 + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ) +
          ((((qH₁ + qH₂ : ℕ) : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
            pke.PR_CPA_Advantage sim (hitDistinguisher adv)) +
          (pke.PR_CPA_Advantage sim (outDistinguisher adv) +
            (prf.prfAdvantage (prfPhaseReduction (idealPhase sim adv)) +
              ((qH₁ + qH₂ + (qD₁ + qD₂) + 1 : ℕ) : ℝ≥0∞) * δ)))) := by
        rw [h1]
        exact add_le_add le_rfl (add_le_add hHS (add_le_add hSO (add_le_add le_rfl hOI)))
    _ = _ := by
        rw [← hδ']
        ring

end FujisakiOkamoto.UTransformSecurity

end
