/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.SimSemantics.StateT.BundledSemantics

/-!
# Lifted sampling in a state-oracle runtime

In the runtime `ProbCompRuntime.withStateOracle hashImpl s`, a `ProbComp` computation lifted into
the uniform summand neither reads nor writes the oracle state. It is therefore independent of
everything around it: it can be moved in front of any oracle computation, and it can be dropped
when its result is unused. A hidden bit drawn this way turns the Boolean bias of a guessing game
into the Boolean distance of its two branches.

## Main statements

* `ProbCompRuntime.withStateOracle_evalDist_liftProbComp_bind_swap`: a lifted sample commutes
  with a preceding oracle computation.
* `ProbCompRuntime.withStateOracle_evalDist_liftProbComp_bind_discard`: a lifted sample whose
  result is unused can be dropped.
* `ProbCompRuntime.withStateOracle_boolBias_hiddenBit`: a hidden-bit guessing game has the
  Boolean bias of the distance between its two branches.
-/

public section

open OracleComp OracleSpec MeasureTheory

namespace ProbCompRuntime

variable {ι : Type} {hashSpec : OracleSpec ι} {σ : Type}

/-- A `ProbComp` computation run through a state-oracle handler samples and keeps the state. -/
lemma withStateOracle_liftM_run {α : Type} (impl : QueryImpl hashSpec (StateT σ ProbComp))
    (pc : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM pc : OracleComp (unifSpec + hashSpec) α)).run s = (·, s) <$> pc := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget]
  simp

/-- The state-oracle runtime lifts `ProbComp` computations by the monad lift. -/
lemma withStateOracle_liftProbComp {β : Type} (hashImpl : QueryImpl hashSpec (StateT σ ProbComp))
    (s : σ) (y : ProbComp β) :
    (withStateOracle hashImpl s).liftProbComp y = (liftM y : OracleComp (unifSpec + hashSpec) β) :=
  rfl

/-- In a state-oracle runtime, a lifted `ProbComp` sample `y` can be moved in front of an oracle
computation `x` that precedes it: `y` does not touch the oracle state. -/
lemma withStateOracle_evalDist_liftProbComp_bind_swap {α β γ : Type} [MeasurableSpace γ]
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    (x : OracleComp (unifSpec + hashSpec) α) (y : ProbComp β)
    (f : α → β → OracleComp (unifSpec + hashSpec) γ) :
    (withStateOracle hashImpl s).evalDist
        (x >>= fun a => (withStateOracle hashImpl s).liftProbComp y >>= fun b => f a b) =
      (withStateOracle hashImpl s).evalDist
        ((withStateOracle hashImpl s).liftProbComp y >>= fun b => x >>= fun a => f a b) := by
  rw [withStateOracle_liftProbComp, withStateOracle_evalDist, withStateOracle_evalDist]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, withStateOracle_liftM_run, map_bind,
    bind_map_left]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- In a state-oracle runtime, a lifted `ProbComp` sample whose result is unused can be
dropped. -/
lemma withStateOracle_evalDist_liftProbComp_bind_discard {α β γ : Type} [MeasurableSpace γ]
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    (x : OracleComp (unifSpec + hashSpec) α) (y : ProbComp β)
    (f : α → OracleComp (unifSpec + hashSpec) γ) :
    (withStateOracle hashImpl s).evalDist
        (x >>= fun a => (withStateOracle hashImpl s).liftProbComp y >>= fun _ => f a) =
      (withStateOracle hashImpl s).evalDist (x >>= f) := by
  rw [withStateOracle_evalDist_liftProbComp_bind_swap hashImpl s x y fun a _ => f a,
    withStateOracle_liftProbComp, withStateOracle_evalDist, withStateOracle_evalDist]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, withStateOracle_liftM_run,
    bind_map_left]
  rw [map_bind]
  exact OracleComp.evalDist_bind_const y _

/-- A hidden-bit guessing game in a state-oracle runtime. After a common prefix `x`, a lifted
uniform bit `b` selects the branch `f a b`, and the game returns whether the branch's output
matches `b`. Its Boolean bias is the Boolean distance between the two branches. -/
lemma withStateOracle_boolBias_hiddenBit {α : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    (x : OracleComp (unifSpec + hashSpec) α)
    (f : α → Bool → OracleComp (unifSpec + hashSpec) Bool) :
    ((withStateOracle hashImpl s).evalDist
        (x >>= fun a => (withStateOracle hashImpl s).liftProbComp ($ᵗ Bool) >>= fun b =>
          f a b >>= fun b' => pure (b == b'))).boolBias =
      ((withStateOracle hashImpl s).evalDist (x >>= fun a => f a true)).boolDist
        ((withStateOracle hashImpl s).evalDist (x >>= fun a => f a false)) := by
  rw [withStateOracle_evalDist_liftProbComp_bind_swap, withStateOracle_liftProbComp,
    withStateOracle_evalDist, withStateOracle_evalDist, withStateOracle_evalDist,
    ← evalDist_boolBias_bind_uniformBool]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, withStateOracle_liftM_run,
    bind_map_left, map_bind]
  refine congrArg (fun p : ProbComp Bool => (𝒟[p]).boolBias) (bind_congr fun b => ?_)
  cases b <;> simp

end ProbCompRuntime
