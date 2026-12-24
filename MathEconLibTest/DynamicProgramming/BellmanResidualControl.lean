/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public residual-coordinate signatures and an exact policy-switch diagnostic

The inaccurate trial table prefers waiting, but the recentered optimum accepts immediately.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanResidualControl

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    (D.recenter β v).optimalValue β hβ = fun s ↦ D.optimalValue β hβ s - v s :=
  D.recenter_optimalValue β hβ v

example (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (D.replaceReward r).canonicalResidualReward β hβ = D.canonicalResidualReward β hβ ↔
      ∃ v : S → ℝ, r = (D.recenter β v).reward :=
  D.canonicalResidualReward_eq_iff β hβ r

/-- Unemployed (false) may wait (false) or accept (true) a one-time payoff of one;
the employed state is absorbing with zero further return. -/
private def search : FiniteMarkovDecisionProblem Bool Bool where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨false, Finset.mem_univ _⟩
  reward := fun s a ↦ if !s && a then 1 else 0
  transitionProb := fun s a t ↦ if t = (s || a) then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private noncomputable def half : ℝ≥0 := 1 / 2
private theorem half_lt_one : half < 1 := by norm_num [half]
private def trial (s : Bool) : ℝ := if s then 0 else 4
private def correction (s : Bool) : ℝ := if s then 0 else -3

/-- The first action has the better *immediate residual*, but the second is optimal. -/
example :
    (search.recenter half trial).reward false false = -2 ∧
      (search.recenter half trial).reward false true = -3 := by
  norm_num [search, half, trial, FiniteMarkovDecisionProblem.recenter,
    FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation]

private theorem error_exact (s : Bool) :
    search.optimalValue half half_lt_one s - trial s = correction s := by
  apply le_antisymm
  · apply search.recenter_error_le_of_action_upper half half_lt_one trial correction
    intro t a _
    cases t <;> cases a <;> norm_num [search, half, trial, correction,
      FiniteMarkovDecisionProblem.recenter, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]
  · apply search.recenter_error_ge_of_action_lower half half_lt_one trial correction
    intro t
    refine ⟨true, Finset.mem_univ _, ?_⟩
    cases t <;> norm_num [search, half, trial, correction,
      FiniteMarkovDecisionProblem.recenter, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

example : search.optimalValue half half_lt_one false = 1 := by
  have h := error_exact false
  norm_num [trial, correction] at h
  linarith

example : search.optimalValue half half_lt_one true = 0 := by
  simpa [trial, correction] using error_exact true

#print axioms FiniteMarkovDecisionProblem.recenter_objective
#print axioms FiniteMarkovDecisionProblem.recenter_bellman
#print axioms FiniteMarkovDecisionProblem.recenter_actionGap
#print axioms FiniteMarkovDecisionProblem.recenter_reward_eq_residual_sub_gap
#print axioms FiniteMarkovDecisionProblem.recenter_optimalValue
#print axioms FiniteMarkovDecisionProblem.recenter_policyValue
#print axioms FiniteMarkovDecisionProblem.recenter_policyOptimal_iff
#print axioms FiniteMarkovDecisionProblem.recenter_error_le_of_action_upper
#print axioms FiniteMarkovDecisionProblem.recenter_error_ge_of_action_lower
#print axioms FiniteMarkovDecisionProblem.recenter_compose_reward
#print axioms FiniteMarkovDecisionProblem.canonicalResidualReward_nonpos
#print axioms FiniteMarkovDecisionProblem.canonicalResidualReward_zero_iff
#print axioms FiniteMarkovDecisionProblem.canonicalResidualReward_exists_zero
#print axioms FiniteMarkovDecisionProblem.canonicalResidual_optimalValue
#print axioms FiniteMarkovDecisionProblem.canonicalResidualReward_recenter
#print axioms FiniteMarkovDecisionProblem.canonicalResidualReward_eq_iff
#print axioms error_exact

end MathEconLibTest.BellmanResidualControl
