/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.SignalOverlap
import Mathlib.Tactic.NormNum

/-! # Exact two-period common-report certificates -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.BeliefState NNReal

namespace MathEconLibTest.DynamicProgramming.SignalOverlap

/-- Single hidden state; two possible actions earn plus or minus one. The original report is
always false. -/
def actual : Model Unit Bool Bool where
  menu := Finset.univ
  available := Finset.univ_nonempty
  reward := fun _ a ↦ if a then 1 else -1
  row := fun _ _ ↦ FinDist.pure ()
  signal := fun _ _ ↦ FinDist.pure false

/-- The replacement report is always true. The supports are disjoint. -/
def altered : Bool → Unit → FinDist Bool := fun _ _ ↦ FinDist.pure true

/-- Initially choose false, then choose true exactly when some report was true. -/
def respond : List (Bool × Bool) → FinDist Bool :=
  fun h ↦ FinDist.pure (h.any fun e ↦ e.2)

theorem respond_feasible : actual.Feasible respond := by
  intro h a ha
  exact False.elim (ha (Finset.mem_univ a))

theorem reward_bound : ∀ x, ∀ a ∈ actual.menu, |actual.reward x a| ≤ (1 : ℝ) := by
  intro x a _
  cases a <;> norm_num [actual]

/-- The support-free local bound is attained at two periods. Only the second reward can
change, since the signal is drawn after the first reward. -/
theorem exact_two_period_gap :
    actual.policyValue 1 respond 2 [] () = -2 ∧
    (actual.withSignal altered).policyValue 1 respond 2 [] () = 0 ∧
    actual.overlapBudget 1 altered respond 1 2 [] () = 2 := by
  norm_num [Model.policyValue, Model.overlapBudget, Model.withSignal, actual, altered, respond,
    horizonWeight, FinDist.tv, Fintype.sum_bool]

/-- The actual general certificate applies to this scope, without a KL support condition. -/
theorem sharp_certificate :
    |actual.policyValue 1 respond 2 [] () -
      (actual.withSignal altered).policyValue 1 respond 2 [] ()| =
      actual.overlapBudget 1 altered respond 1 2 [] () := by
  rw [exact_two_period_gap.1, exact_two_period_gap.2.1, exact_two_period_gap.2.2]
  norm_num

end MathEconLibTest.DynamicProgramming.SignalOverlap
