/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Exact local policy experiments

A nonoptimal baseline is valid. An omitted feasible action can hide a reward change.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanLocalExperiments

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ)
    (π : S → A) (hπ : D.IsFeasiblePolicy π) :
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).singleStateImprovement β hβ π s a =
        D.singleStateImprovement β hβ π s a) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ D.feasible s → r s a = (D.recenter β v).reward s a :=
  D.singleStateImprovement_eq_iff_potential β hβ r π hπ

private def oneState (r : Bool → ℝ) : FiniteMarkovDecisionProblem Unit Bool where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨false, Finset.mem_univ _⟩
  reward := fun _ a ↦ r a
  transitionProb := fun _ _ _ ↦ 1
  transitionProb_nonneg := by intros; norm_num
  transitionProb_sum := by intros; simp

private noncomputable def half : ℝ≥0 := 1 / 2
private theorem half_lt_one : half < 1 := by norm_num [half]
private def stay : Unit → Bool := fun _ ↦ false
private def pay (a : Bool) : ℝ := if a then 2 else 1

private theorem oneState_value (r : Bool → ℝ) (π : Unit → Bool) :
    (oneState r).policyValue π half half_lt_one () = 2 * r (π ()) := by
  have h := congrFun ((oneState r).policyOperator_policyValue π half half_lt_one) ()
  norm_num [oneState, half, FiniteMarkovDecisionProblem.policyOperator,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation] at h
  change r (π ()) + (1 / 2 : ℝ) * (oneState r).policyValue π half half_lt_one () =
    (oneState r).policyValue π half half_lt_one () at h
  linarith only [h]

/-- A baseline worth two is not optimal, but the one-state override measures
the exact improvement of two. Its local immediate reward difference is one. -/
private theorem nonoptimal_baseline :
    (oneState pay).singleStateImprovement half half_lt_one stay () true = 2 ∧
    (oneState pay).policyValue stay half half_lt_one () <
      (oneState pay).optimalValue half half_lt_one () := by
  constructor
  · unfold FiniteMarkovDecisionProblem.singleStateImprovement
    rw [oneState_value, oneState_value, FiniteMarkovDecisionProblem.singleStatePolicy_self]
    norm_num [pay, stay]
  · have h := (oneState pay).policyValue_le_optimalValue
      (π := fun _ ↦ true) (by intro s; exact Finset.mem_univ true) half half_lt_one ()
    rw [oneState_value] at h ⊢
    norm_num [pay, stay] at h ⊢
    linarith only [h]

private def oldReward (_ : Bool) : ℝ := 0
private def newReward (a : Bool) : ℝ := if a then 1 else 0

/-- Observing only the unchanged baseline action cannot establish identification. -/
private theorem omitted_action :
    (oneState newReward).singleStateImprovement half half_lt_one stay () false =
      (oneState oldReward).singleStateImprovement half half_lt_one stay () false ∧
    (oneState newReward).singleStateImprovement half half_lt_one stay () true ≠
      (oneState oldReward).singleStateImprovement half half_lt_one stay () true := by
  constructor
  · unfold FiniteMarkovDecisionProblem.singleStateImprovement
    rw [oneState_value, oneState_value, oneState_value, oneState_value,
      FiniteMarkovDecisionProblem.singleStatePolicy_self]
    norm_num [oldReward, newReward, stay]
  · unfold FiniteMarkovDecisionProblem.singleStateImprovement
    rw [oneState_value, oneState_value, oneState_value, oneState_value,
      FiniteMarkovDecisionProblem.singleStatePolicy_self]
    norm_num [oldReward, newReward, stay]

#print axioms FiniteMarkovDecisionProblem.singleStatePolicy_feasible
#print axioms FiniteMarkovDecisionProblem.singleStateResponse_replaceReward
#print axioms FiniteMarkovDecisionProblem.one_le_singleStateResponse
#print axioms FiniteMarkovDecisionProblem.singleStateImprovement_eq_mul_response
#print axioms FiniteMarkovDecisionProblem.singleStateImprovement_eq_iff_signature
#print axioms FiniteMarkovDecisionProblem.singleStateImprovement_eq_iff_potential
#print axioms nonoptimal_baseline
#print axioms omitted_action

end MathEconLibTest.BellmanLocalExperiments
