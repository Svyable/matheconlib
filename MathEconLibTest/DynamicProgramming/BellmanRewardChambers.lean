/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public API pins and a two-state reservation-wage switch, including
the failed policy at a wage beyond its exact chamber. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanRewardChambers

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (g : S → A → ℝ) (θ : ℝ) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ =
      fun s => D.policyValue π β hβ s +
        θ * (D.replaceReward g).policyValue π β hβ s :=
  D.policyValue_affineReward g θ π β hβ

example (g : S → A → ℝ) (θ : ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ = (D.affineReward g θ).optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        0 ≤ D.policyGap π β hβ s a + θ * (D.replaceReward g).policyGap π β hβ s a :=
  D.affineReward_policy_optimal_iff g θ hπ β hβ

/-- False state: unemployed. True state: employed. False action: wait.
True action: accept. Waiting in unemployment pays one; employment and
acceptance pay the wage, and employment is absorbing. -/
private def jobSearch : FiniteMarkovDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun s a => if s || a then 0 else 1
  transitionProb := fun s a t => if t = (s || a) then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private def wageDirection (s a : Bool) : ℝ := if s || a then 1 else 0
private def waitPolicy (s : Bool) : Bool := s
private noncomputable def half : ℝ≥0 := 1/2
private theorem half_lt_one : half < 1 := by norm_num [half]

private theorem wait_feasible : jobSearch.IsFeasiblePolicy waitPolicy := by
  intro s
  simp [jobSearch]

private theorem wait_base_value :
    jobSearch.policyValue waitPolicy half half_lt_one = fun s => if s then 0 else 2 := by
  symm
  apply jobSearch.eq_policyValue waitPolicy half half_lt_one
  funext s
  cases s <;> norm_num [jobSearch, waitPolicy, half,
    FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation]

private theorem wait_wage_value :
    (jobSearch.replaceReward wageDirection).policyValue waitPolicy half half_lt_one =
      fun s => if s then 2 else 0 := by
  symm
  apply (jobSearch.replaceReward wageDirection).eq_policyValue waitPolicy half half_lt_one
  funext s
  cases s <;> norm_num [jobSearch, waitPolicy, half, wageDirection,
    FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.policyOperator,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

/-- The wait policy is optimal exactly up to the reservation wage one;
there is equality at the tie and failure strictly above it. This applies
the general chamber theorem rather than solving Bellman again. -/
private theorem wait_optimal_iff (wage : ℝ) :
    (jobSearch.affineReward wageDirection wage).policyValue waitPolicy half half_lt_one =
      (jobSearch.affineReward wageDirection wage).optimalValue half half_lt_one ↔ wage ≤ 1 := by
  rw [jobSearch.affineReward_policy_optimal_iff wageDirection wage wait_feasible half half_lt_one]
  unfold FiniteMarkovDecisionProblem.policyGap
  rw [wait_base_value, wait_wage_value]
  constructor
  · intro h
    have hh := h false true (Finset.mem_univ _)
    norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation] at hh
    linarith
  · intro h s a _
    cases s <;> cases a <;> norm_num [jobSearch, half, wageDirection,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation]; linarith

example :
    (jobSearch.affineReward wageDirection 1).policyValue waitPolicy half half_lt_one =
      (jobSearch.affineReward wageDirection 1).optimalValue half half_lt_one :=
  (wait_optimal_iff 1).mpr le_rfl

example :
    (jobSearch.affineReward wageDirection 2).policyValue waitPolicy half half_lt_one ≠
      (jobSearch.affineReward wageDirection 2).optimalValue half half_lt_one := by
  intro h
  have := (wait_optimal_iff 2).mp h
  norm_num at this

#print axioms FiniteMarkovDecisionProblem.expectedContinuation_affine
#print axioms FiniteMarkovDecisionProblem.affineReward_objective
#print axioms FiniteMarkovDecisionProblem.policyValue_eq_optimalValue_iff_oneStep
#print axioms FiniteMarkovDecisionProblem.policyValue_affineReward
#print axioms FiniteMarkovDecisionProblem.affineReward_policy_optimal_iff
#print axioms FiniteMarkovDecisionProblem.affineReward_nonneg_switch_iff
#print axioms FiniteMarkovDecisionProblem.affineReward_policy_segment
#print axioms FiniteMarkovDecisionProblem.affineReward_optimalValue_convex
#print axioms wait_optimal_iff

end MathEconLibTest.BellmanRewardChambers
