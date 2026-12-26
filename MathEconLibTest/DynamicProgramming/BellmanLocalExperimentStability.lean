/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# A sharp local-experiment regret certificate

There are two working states and one absorbing exit state. The baseline exits.
Either alternative action sends a working state to the other working state and
pays +1 or −1. A single override cannot collect the reward twice, but a stationary
policy choosing an alternative at every working state collects it forever.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanLocalExperimentStability

private def destination (s a : Fin 3) : Fin 3 :=
  if s = 2 ∨ a = 0 then 2 else if s = 0 then 1 else 0

private def rewards (s a : Fin 3) : ℝ :=
  if s = 2 ∨ a = 0 then 0 else if a = 1 then 1 else -1

private def base : FiniteMarkovDecisionProblem (Fin 3) (Fin 3) where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨0, Finset.mem_univ _⟩
  reward := fun _ _ ↦ 0
  transitionProb := fun s a t ↦ if t = destination s a then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private noncomputable def half : ℝ≥0 := 1 / 2
private theorem half_lt_one : half < 1 := by norm_num [half]
private def exitPolicy (_ : Fin 3) : Fin 3 := 0
private def negativePolicy (_ : Fin 3) : Fin 3 := 2
private def positiveValue (s : Fin 3) : ℝ := if s = 2 then 0 else 2
private def negativeValue (s : Fin 3) : ℝ := if s = 2 then 0 else -2
private def localValue (s a t : Fin 3) : ℝ := if t = s then rewards s a else 0

private theorem base_policy_zero (π : Fin 3 → Fin 3) :
    base.policyValue π half half_lt_one = 0 := by
  symm
  apply base.eq_policyValue π half half_lt_one
  funext t
  simp [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation, base]

private theorem base_optimal_zero :
    base.optimalValue half half_lt_one = 0 := by
  symm
  apply base.eq_optimalValue half half_lt_one
  funext t
  change base.bellman half 0 t = 0
  calc
    _ = base.objective half 0 t 0 := by
      apply base.bellman_eq_of_isMax half 0 t (Finset.mem_univ _)
      intro a _
      simp [FiniteMarkovDecisionProblem.objective,
        FiniteMarkovDecisionProblem.expectedContinuation, base]
    _ = _ := by
      simp [FiniteMarkovDecisionProblem.objective,
        FiniteMarkovDecisionProblem.expectedContinuation, base]

private theorem changed_exit_zero :
    (base.replaceReward rewards).policyValue exitPolicy half half_lt_one = 0 := by
  symm
  apply (base.replaceReward rewards).eq_policyValue exitPolicy half half_lt_one
  funext t
  simp [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.replaceReward,
    base, rewards, exitPolicy]

private theorem local_value_exact (s a : Fin 3) :
    (base.replaceReward rewards).policyValue (FiniteMarkovDecisionProblem.singleStatePolicy exitPolicy s a)
      half half_lt_one = localValue s a := by
  symm
  apply (base.replaceReward rewards).eq_policyValue _ half half_lt_one
  funext t
  fin_cases s <;> fin_cases a <;> fin_cases t <;>
    norm_num [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.singleStatePolicy, base, rewards, exitPolicy, localValue,
      destination, half, Fin.sum_univ_three]

private theorem changed_optimal_exact :
    (base.replaceReward rewards).optimalValue half half_lt_one = positiveValue := by
  symm
  apply (base.replaceReward rewards).eq_optimalValue half half_lt_one
  funext t
  have eq : (base.replaceReward rewards).objective half positiveValue t 1 = positiveValue t := by
    fin_cases t <;> norm_num [FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.replaceReward,
      base, rewards, positiveValue, destination, half, Fin.sum_univ_three]
  rw [← eq]
  apply (base.replaceReward rewards).bellman_eq_of_isMax half positiveValue t
    (Finset.mem_univ 1)
  intro a _
  rw [eq]
  fin_cases t <;> fin_cases a <;>
    norm_num [FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.replaceReward,
      base, rewards, positiveValue, destination, half, Fin.sum_univ_three]

private theorem changed_negative_exact :
    (base.replaceReward rewards).policyValue negativePolicy half half_lt_one = negativeValue := by
  symm
  apply (base.replaceReward rewards).eq_policyValue negativePolicy half half_lt_one
  funext t
  fin_cases t <;> norm_num [FiniteMarkovDecisionProblem.policyOperator,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation,
    FiniteMarkovDecisionProblem.replaceReward, base, rewards, negativeValue, negativePolicy,
    destination, half, Fin.sum_univ_three]

/-- Every single-state scalar experiment changes by at most one. -/
private theorem unit_measurement_tolerance (s a : Fin 3) :
    |(base.replaceReward rewards).singleStateImprovement half half_lt_one exitPolicy s a -
      base.singleStateImprovement half half_lt_one exitPolicy s a| ≤ 1 := by
  unfold FiniteMarkovDecisionProblem.singleStateImprovement
  rw [local_value_exact, changed_exit_zero, base_policy_zero, base_policy_zero]
  fin_cases s <;> fin_cases a <;> norm_num [localValue, rewards]

/-- The general regret tariff is attained at β=1/2 and ε=1. -/
private theorem sharp_regret_four :
    |((base.replaceReward rewards).optimalValue half half_lt_one 0 -
      (base.replaceReward rewards).policyValue negativePolicy half half_lt_one 0) -
      (base.optimalValue half half_lt_one 0 -
        base.policyValue negativePolicy half half_lt_one 0)| = 2 * 1 / (1 - (half : ℝ)) := by
  rw [changed_optimal_exact, changed_negative_exact, base_optimal_zero, base_policy_zero]
  norm_num [positiveValue, negativeValue, half]

example :
    |((base.replaceReward rewards).optimalValue half half_lt_one 0 -
      (base.replaceReward rewards).policyValue negativePolicy half half_lt_one 0) -
      (base.optimalValue half half_lt_one 0 -
        base.policyValue negativePolicy half half_lt_one 0)| ≤ 2 * 1 / (1 - (half : ℝ)) :=
  base.policyRegret_abs_sub_le_of_localExperiments half half_lt_one rewards exitPolicy 1
    (fun s a _ ↦ unit_measurement_tolerance s a) negativePolicy
    (fun _ ↦ Finset.mem_univ _) 0

#print axioms FiniteMarkovDecisionProblem.centeredReward_abs_sub_le_of_localExperiments
#print axioms FiniteMarkovDecisionProblem.relativePolicyValue_abs_sub_le_of_localExperiments
#print axioms FiniteMarkovDecisionProblem.policyRegret_abs_sub_le_of_localExperiments
#print axioms unit_measurement_tolerance
#print axioms sharp_regret_four

end MathEconLibTest.BellmanLocalExperimentStability
