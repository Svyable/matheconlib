/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Infeasible reward changes are invisible to feasible regrets

A two-action one-state example with a singleton feasible menu. Changing only the
off-menu reward changes the full table signature but not the feasible quotient.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanFeasibleSignature

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (∀ π : S → A, D.IsFeasiblePolicy π →
      ∀ s, (D.replaceReward r).optimalValue β hβ s -
        (D.replaceReward r).policyValue π β hβ s =
          D.optimalValue β hβ s - D.policyValue π β hβ s) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ D.feasible s → r s a = (D.recenter β v).reward s a :=
  D.policyRegret_eq_iff_feasiblePotential β hβ r

private def menu : FiniteMarkovDecisionProblem Unit Bool where
  feasible := fun _ ↦ {false}
  feasible_nonempty := fun _ ↦ ⟨false, by simp⟩
  reward := fun _ _ ↦ 0
  transitionProb := fun _ _ _ ↦ 1
  transitionProb_nonneg := by intros; norm_num
  transitionProb_sum := by intros; simp

private def changed (_ : Unit) (a : Bool) : ℝ := if a then 1 else 0

private theorem zero_lt_one : (0 : ℝ≥0) < 1 := by norm_num

private theorem feasible_same (s : Unit) (a : Bool) (ha : a ∈ menu.feasible s) :
    changed s a = menu.reward s a := by
  have ha' : a = false := Finset.mem_singleton.mp ha
  subst a
  rfl

private theorem invisible_offMenu :
    (∀ π : Unit → Bool, menu.IsFeasiblePolicy π → ∀ s,
      (menu.replaceReward changed).optimalValue 0 zero_lt_one s -
        (menu.replaceReward changed).policyValue π 0 zero_lt_one s =
          menu.optimalValue 0 zero_lt_one s - menu.policyValue π 0 zero_lt_one s) ∧
    (menu.replaceReward changed).canonicalResidualReward 0 zero_lt_one ≠
      menu.canonicalResidualReward 0 zero_lt_one := by
  constructor
  · intro π hπ s
    rw [menu.optimalValue_replaceReward_eq_of_feasible changed feasible_same,
      menu.policyValue_replaceReward_eq_of_feasible changed feasible_same π hπ]
  · intro h
    obtain ⟨v, hv⟩ := (menu.canonicalResidualReward_eq_iff 0 zero_lt_one changed).mp h
    have h0 := congrFun (congrFun hv ()) false
    have h1 := congrFun (congrFun hv ()) true
    norm_num [changed, menu, FiniteMarkovDecisionProblem.recenter,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective] at h0 h1
    linarith only [h0, h1]

#print axioms FiniteMarkovDecisionProblem.bellman_replaceReward_eq_of_feasible
#print axioms FiniteMarkovDecisionProblem.optimalValue_replaceReward_eq_of_feasible
#print axioms FiniteMarkovDecisionProblem.policyValue_replaceReward_eq_of_feasible
#print axioms FiniteMarkovDecisionProblem.feasibleSignature_eq_iff
#print axioms FiniteMarkovDecisionProblem.feasibleSignature_eq_iff_policyRegret
#print axioms FiniteMarkovDecisionProblem.policyRegret_eq_iff_feasiblePotential
#print axioms invisible_offMenu

end MathEconLibTest.BellmanFeasibleSignature
