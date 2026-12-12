/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanOperator
import Mathlib.Tactic.NormNum

/-!
# Stochastic equipment replacement: a Bellman fixed point and optimal policy

A good machine operated today earns two, then breaks with probability one half;
replacement earns zero and leaves it good.  A bad machine operated today earns
zero and remains bad; replacement costs one and leaves it good.  The discount
is one half.  Unlike the deterministic equipment example, operating a good
machine is genuinely risky, so the continuation term is an expectation.

The exact solution is `14 / 5` in the good state and `2 / 5` in the bad state.
The greedy policy operates a good machine and replaces a bad one, and by
`policyValue_greedyPolicy_optimalValue` that policy attains the optimal value.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.StochasticEquipmentReplacement

/-- State `true` is good; action `true` replaces the machine. -/
noncomputable def stochasticEquipment : FiniteMarkovDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun s a => match s, a with
    | true, false => 2
    | true, true => 0
    | false, false => 0
    | false, true => -1
  transitionProb := fun s a s' =>
    if a then (if s' then 1 else 0)
    else if s then (if s' then 1 / 2 else 1 / 2)
    else (if s' then 0 else 1)
  transitionProb_nonneg := by
    intro s a s'
    cases s <;> cases a <;> cases s' <;> norm_num
  transitionProb_sum := by
    intro s a
    cases s <;> cases a <;> norm_num [Fintype.sum_bool]

/-- The candidate optimal value: `14 / 5` when good, `2 / 5` when bad. -/
noncomputable def candidate : Bool → ℝ := fun s => if s then 14 / 5 else 2 / 5

theorem candidate_fixed :
    stochasticEquipment.bellman (1 / 2) candidate = candidate := by
  funext s
  cases s
  · calc
      stochasticEquipment.bellman (1 / 2) candidate false =
          stochasticEquipment.objective (1 / 2) candidate false true := by
        apply stochasticEquipment.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;>
            norm_num [FiniteMarkovDecisionProblem.objective,
              FiniteMarkovDecisionProblem.expectedContinuation,
              stochasticEquipment, candidate, Fintype.sum_bool]
      _ = candidate false := by
        norm_num [FiniteMarkovDecisionProblem.objective,
          FiniteMarkovDecisionProblem.expectedContinuation,
          stochasticEquipment, candidate, Fintype.sum_bool]
  · calc
      stochasticEquipment.bellman (1 / 2) candidate true =
          stochasticEquipment.objective (1 / 2) candidate true false := by
        apply stochasticEquipment.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;>
            norm_num [FiniteMarkovDecisionProblem.objective,
              FiniteMarkovDecisionProblem.expectedContinuation,
              stochasticEquipment, candidate, Fintype.sum_bool]
      _ = candidate true := by
        norm_num [FiniteMarkovDecisionProblem.objective,
          FiniteMarkovDecisionProblem.expectedContinuation,
          stochasticEquipment, candidate, Fintype.sum_bool]

theorem optimalValue_eq_candidate :
    stochasticEquipment.optimalValue (1 / 2) (by norm_num) = candidate :=
  (stochasticEquipment.eq_optimalValue (1 / 2) (by norm_num) candidate_fixed).symm

/-- The greedy policy at the candidate value replaces a bad machine: operating
it would give `1 / 5`, strictly below the Bellman value `2 / 5`, so no
tie-breaking choice can select it. -/
theorem greedyPolicy_bad :
    stochasticEquipment.greedyPolicy (1 / 2) candidate false = true := by
  rcases Bool.eq_false_or_eq_true
      (stochasticEquipment.greedyPolicy (1 / 2) candidate false) with h | h
  · exact h
  · exfalso
    have hval := congrFun
        (stochasticEquipment.policyOperator_greedyPolicy (1 / 2) candidate) false
    rw [candidate_fixed] at hval
    simp only [FiniteMarkovDecisionProblem.policyOperator, h] at hval
    norm_num [FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation,
      stochasticEquipment, candidate, Fintype.sum_bool] at hval

/-- The greedy policy at the candidate value operates a good machine. -/
theorem greedyPolicy_good :
    stochasticEquipment.greedyPolicy (1 / 2) candidate true = false := by
  rcases Bool.eq_false_or_eq_true
      (stochasticEquipment.greedyPolicy (1 / 2) candidate true) with h | h
  · exfalso
    have hval := congrFun
        (stochasticEquipment.policyOperator_greedyPolicy (1 / 2) candidate) true
    rw [candidate_fixed] at hval
    simp only [FiniteMarkovDecisionProblem.policyOperator, h] at hval
    norm_num [FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation,
      stochasticEquipment, candidate, Fintype.sum_bool] at hval
  · exact h

/-- Value iteration from zero converges to the candidate at the geometric rate
`(1 / 2) ^ n` times the initial sup-norm error. -/
theorem norm_iterate_zero_sub_candidate_le (n : ℕ) :
    ‖(stochasticEquipment.bellman (1 / 2))^[n] 0 - candidate‖ ≤
      (1 / 2 : ℝ) ^ n * ‖candidate‖ := by
  have h := stochasticEquipment.norm_iterate_sub_optimalValue_le_pow
    (1 / 2) (by norm_num) (0 : Bool → ℝ) n
  rw [optimalValue_eq_candidate] at h
  simpa using h

end MathEconLib.DynamicProgramming.StochasticEquipmentReplacement
