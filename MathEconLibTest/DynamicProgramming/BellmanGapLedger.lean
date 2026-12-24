/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# State prices and a reachable versus unreachable mistake

In a two-state absorbing example, waiting loses two at the profitable state but zero
at the other state. The global action gap is positive; the local price is zero.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanGapLedger

variable {S A : Type*} [Fintype S] [DecidableEq S] (D : FiniteMarkovDecisionProblem S A)

example (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.optimalValue β hβ s - D.policyValue π β hβ s =
      ∑ t, D.canonicalActionGap β hβ t (π t) * D.policyStatePrice π β hβ s t :=
  D.optimalValue_sub_policyValue_eq_gapLedger π β hβ s

example (π : S → A) (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.optimalValue β hβ s = D.policyValue π β hβ s ↔
      ∀ t, 0 < D.policyStatePrice π β hβ s t → D.canonicalActionGap β hβ t (π t) = 0 :=
  D.optimalValue_eq_policyValue_at_iff π hπ β hβ s

private def absorbing : FiniteMarkovDecisionProblem Bool Bool where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨false, Finset.mem_univ _⟩
  reward := fun s a ↦ if s && a then 1 else 0
  transitionProb := fun s _ t ↦ if t = s then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private noncomputable def half : ℝ≥0 := 1 / 2
private theorem half_lt_one : half < 1 := by norm_num [half]
private def wait (_ : Bool) : Bool := false
private def optimum (s : Bool) : ℝ := if s then 2 else 0

private theorem optimum_exact : absorbing.optimalValue half half_lt_one = optimum := by
  symm
  apply absorbing.eq_optimalValue half half_lt_one
  funext s
  have hmax : ∀ a ∈ absorbing.feasible s,
    absorbing.objective half optimum s a ≤ absorbing.objective half optimum s true := by
    intro a _
    cases s <;> cases a <;> norm_num [absorbing, half, optimum,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]
  rw [absorbing.bellman_eq_of_isMax half optimum s (Finset.mem_univ true) hmax]
  cases s <;> norm_num [absorbing, half, optimum,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

private theorem waitValue_zero : absorbing.policyValue wait half half_lt_one = 0 := by
  symm
  apply absorbing.eq_policyValue wait half half_lt_one
  funext s
  cases s <;> norm_num [absorbing, half, wait, FiniteMarkovDecisionProblem.policyOperator,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

private theorem prices_exact (s t : Bool) :
    absorbing.policyStatePrice wait half half_lt_one s t = if s = t then 2 else 0 := by
  have h : (fun u : Bool ↦ if u = t then (2 : ℝ) else 0) =
      (absorbing.replaceReward (fun u _ ↦ if u = t then 1 else 0)).policyValue
        wait half half_lt_one := by
    apply (absorbing.replaceReward (fun u _ ↦ if u = t then 1 else 0)).eq_policyValue
      wait half half_lt_one
    funext u
    cases u <;> cases t <;> norm_num [absorbing, half, wait,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.policyOperator,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]
  exact (congrFun h s).symm

/-- A real mistake can carry no regret from an unrelated starting state. -/
private theorem unreachable_mistake :
    absorbing.canonicalActionGap half half_lt_one true (wait true) = 1 ∧
      absorbing.policyStatePrice wait half half_lt_one false true = 0 ∧
      absorbing.optimalValue half half_lt_one false -
        absorbing.policyValue wait half half_lt_one false = 0 ∧
      absorbing.optimalValue half half_lt_one true -
        absorbing.policyValue wait half half_lt_one true = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FiniteMarkovDecisionProblem.canonicalActionGap
      FiniteMarkovDecisionProblem.canonicalResidualReward
    rw [optimum_exact]
    norm_num [absorbing, half, wait, optimum, FiniteMarkovDecisionProblem.recenter,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation]
  · norm_num [prices_exact]
  · rw [optimum_exact, waitValue_zero]; norm_num [optimum]
  · rw [optimum_exact, waitValue_zero]; norm_num [optimum]

#print axioms FiniteMarkovDecisionProblem.policyStatePrice_fixed
#print axioms FiniteMarkovDecisionProblem.policyStatePrice_nonneg
#print axioms FiniteMarkovDecisionProblem.one_le_policyStatePrice_self
#print axioms FiniteMarkovDecisionProblem.policyValue_stateReward_eq_sum
#print axioms FiniteMarkovDecisionProblem.sum_policyStatePrice
#print axioms FiniteMarkovDecisionProblem.canonicalActionGap_nonneg
#print axioms FiniteMarkovDecisionProblem.optimalValue_sub_policyValue_eq_gapLedger
#print axioms FiniteMarkovDecisionProblem.optimalValue_eq_policyValue_at_iff
#print axioms prices_exact
#print axioms unreachable_mistake

end MathEconLibTest.BellmanGapLedger
