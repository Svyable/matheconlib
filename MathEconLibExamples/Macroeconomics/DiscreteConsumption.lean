/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discounted consumption and a finite savings stock

A household has at most two indivisible units of a nonrenewable stock. Waiting
earns no utility; consuming one or two units yields the supplied nonnegative
utility. At each date spending cannot exceed current wealth. The native
deterministic Bellman fixed point values this finite menu, including all ties.

The exact difference between consuming all now and splitting over two periods
is the discount-sensitive utility comparison. The consume-all trial table also
has an exact signed residual, to which the existing Bellman residual bounds
apply. This is a discrete consumption example, not a continuous-time Ramsey
model or a general infinite-horizon policy verification theorem.
-/

@[expose] public noncomputable section

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibExamples.DiscreteConsumption

/-- Feasible consumption is bounded by the current integer stock. -/
def menu (w : Fin 3) : Finset (Fin 3) :=
  if w = 0 then {0} else if w = 1 then {0, 1} else Finset.univ

/-- Immediate utilities for consuming zero, one, or two units. -/
def utility (u₁ u₂ : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then 0 else if a = 1 then u₁ else u₂

/-- Remaining stock at a feasible action. Other transitions are irrelevant. -/
def next (w a : Fin 3) : Fin 3 :=
  if a = 0 then w else if a = 1 ∧ w = 2 then 1 else 0

/-- Native finite deterministic consumption problem. -/
def model (u₁ u₂ : ℝ) : FiniteDecisionProblem (Fin 3) (Fin 3) where
  feasible := menu
  feasible_nonempty := fun w ↦ ⟨0, by fin_cases w <;> decide⟩
  reward := fun _ ↦ utility u₁ u₂
  transition := next

theorem feasible_iff (w a : Fin 3) : a ∈ menu w ↔ a.val ≤ w.val := by
  fin_cases w <;> fin_cases a <;> decide

theorem stock_conservation (w a : Fin 3) (ha : a ∈ menu w) :
    (next w a).val + a.val = w.val := by
  revert ha
  fin_cases w <;> fin_cases a <;> decide

variable (u₁ u₂ : ℝ)

theorem bellman_zero (β : ℝ≥0) (v : Fin 3 → ℝ) :
    (model u₁ u₂).bellman β v 0 = (β : ℝ) * v 0 := by
  obtain ⟨a, ha, he⟩ := (model u₁ u₂).exists_bellman_eq β v 0
  have ha' : a = 0 := by simpa [model, menu] using ha
  subst a
  simpa [model, FiniteDecisionProblem.objective, utility, next] using he

theorem bellman_one (β : ℝ≥0) (v : Fin 3 → ℝ) :
    (model u₁ u₂).bellman β v 1 = max ((β : ℝ) * v 1) (u₁ + (β : ℝ) * v 0) := by
  apply le_antisymm
  · obtain ⟨a, ha, h⟩ := (model u₁ u₂).exists_bellman_eq β v 1
    have ha' : a = 0 ∨ a = 1 := by simpa [model, menu] using ha
    rw [h]
    rcases ha' with rfl | rfl
    · simp [model, FiniteDecisionProblem.objective, utility, next]
    · simp [model, FiniteDecisionProblem.objective, utility, next]
  · apply max_le
    · have h := (model u₁ u₂).objective_le_bellman β v 1 (a := 0)
        (by change (0 : Fin 3) ∈ menu 1; decide)
      simpa [model, FiniteDecisionProblem.objective, utility, next] using h
    · have h := (model u₁ u₂).objective_le_bellman β v 1 (a := 1)
        (by change (1 : Fin 3) ∈ menu 1; decide)
      simpa [model, FiniteDecisionProblem.objective, utility, next] using h

theorem bellman_two (β : ℝ≥0) (v : Fin 3 → ℝ) :
    (model u₁ u₂).bellman β v 2 =
      max ((β : ℝ) * v 2)
        (max (u₁ + (β : ℝ) * v 1) (u₂ + (β : ℝ) * v 0)) := by
  apply le_antisymm
  · obtain ⟨a, _, h⟩ := (model u₁ u₂).exists_bellman_eq β v 2
    rw [h]
    fin_cases a
    · simp [model, FiniteDecisionProblem.objective, utility, next]
    · simp [model, FiniteDecisionProblem.objective, utility, next]
    · simp [model, FiniteDecisionProblem.objective, utility, next]
  · apply max_le
    · have h := (model u₁ u₂).objective_le_bellman β v 2 (a := 0)
        (by change (0 : Fin 3) ∈ menu 2; decide)
      simpa [model, FiniteDecisionProblem.objective, utility, next] using h
    · apply max_le
      · have h := (model u₁ u₂).objective_le_bellman β v 2 (a := 1)
          (by change (1 : Fin 3) ∈ menu 2; decide)
        simpa [model, FiniteDecisionProblem.objective, utility, next] using h
      · have h := (model u₁ u₂).objective_le_bellman β v 2 (a := 2)
          (by change (2 : Fin 3) ∈ menu 2; decide)
        simpa [model, FiniteDecisionProblem.objective, utility, next] using h

/-- Candidate continuation values at the three possible stocks. -/
def candidate (β : ℝ≥0) (w : Fin 3) : ℝ :=
  if w = 0 then 0 else if w = 1 then u₁ else max (u₁ + (β : ℝ) * u₁) u₂

/-- The native Bellman fixed point has a closed form. Waiting creates no
value above the candidate, including when rewards or the discount are zero. -/
theorem value_eq_candidate (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (model u₁ u₂).valueFunction β hβ = candidate u₁ u₂ β := by
  apply Eq.symm
  apply (model u₁ u₂).eq_valueFunction β hβ
  have hb : (β : ℝ) ≤ 1 := hβ.le
  have hmono (z : ℝ) (hz : 0 ≤ z) : (β : ℝ) * z ≤ z := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hz]
  funext w
  fin_cases w
  · change (model u₁ u₂).bellman β (candidate u₁ u₂ β) 0 = candidate u₁ u₂ β 0
    rw [bellman_zero]
    norm_num [candidate]
  · change (model u₁ u₂).bellman β (candidate u₁ u₂ β) 1 = candidate u₁ u₂ β 1
    rw [bellman_one]
    norm_num [candidate]
    exact max_eq_right (hmono u₁ h₁)
  · change (model u₁ u₂).bellman β (candidate u₁ u₂ β) 2 = candidate u₁ u₂ β 2
    rw [bellman_two]
    norm_num [candidate]
    exact max_eq_right (hmono _ (h₂.trans (le_max_right _ _)))

/-- Closed form at stock two in the usual discount notation. -/
theorem value_two (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (model u₁ u₂).valueFunction β hβ 2 = max u₂ ((1 + (β : ℝ)) * u₁) := by
  rw [value_eq_candidate u₁ u₂ β hβ h₁ h₂]
  norm_num [candidate]
  rw [max_comm]
  congr 1
  ring

/-- Exact opportunity loss from consuming the entire stock immediately,
evaluated against optimal continuation. -/
theorem consume_all_gap (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (model u₁ u₂).valueFunction β hβ 2 -
      (model u₁ u₂).objective β ((model u₁ u₂).valueFunction β hβ) 2 2 =
      max 0 ((1 + (β : ℝ)) * u₁ - u₂) := by
  rw [value_eq_candidate u₁ u₂ β hβ h₁ h₂]
  norm_num [candidate, FiniteDecisionProblem.objective, model, utility, next]
  have h : (1 + (β : ℝ)) * u₁ = u₁ + (β : ℝ) * u₁ := by ring
  rw [h]
  rcases le_total (u₁ + (β : ℝ) * u₁) u₂ with he | he
  · rw [max_eq_right he, max_eq_left (sub_nonpos.mpr he), sub_self]
  · rw [max_eq_left he, max_eq_right (sub_nonneg.mpr he)]

/-- Exact opportunity loss from splitting consumption into one unit now
and the optimal continuation at stock one. -/
theorem split_gap (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (model u₁ u₂).valueFunction β hβ 2 -
      (model u₁ u₂).objective β ((model u₁ u₂).valueFunction β hβ) 2 1 =
      max 0 (u₂ - (1 + (β : ℝ)) * u₁) := by
  rw [value_eq_candidate u₁ u₂ β hβ h₁ h₂]
  norm_num [candidate, FiniteDecisionProblem.objective, model, utility, next]
  have h : (1 + (β : ℝ)) * u₁ = u₁ + (β : ℝ) * u₁ := by ring
  rw [h]
  rcases le_total (u₁ + (β : ℝ) * u₁) u₂ with he | he
  · rw [max_eq_right he, max_eq_right (sub_nonneg.mpr he)]
  · rw [max_eq_left he, max_eq_left (sub_nonpos.mpr he), sub_self]

/-- Immediate full consumption is optimal exactly above the indicated
utility cutoff, with both actions optimal at equality. -/
theorem consume_all_optimal_iff (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) :
    (model u₁ u₂).valueFunction β hβ 2 =
      (model u₁ u₂).objective β ((model u₁ u₂).valueFunction β hβ) 2 2 ↔
      (1 + (β : ℝ)) * u₁ ≤ u₂ := by
  rw [← sub_eq_zero, consume_all_gap u₁ u₂ β hβ h₁ h₂]
  constructor
  · intro h
    have hh := le_max_right 0 ((1 + (β : ℝ)) * u₁ - u₂)
    rw [h] at hh
    linarith
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

/-- The consume-all trial table ignores future value. -/
def trial (w : Fin 3) : ℝ := utility u₁ u₂ w

/-- Exact signed residual of the consume-all trial: only stock two can carry
a nonzero residual, and that residual is the negative forgone savings value. -/
theorem trial_residual (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (w : Fin 3) :
    trial u₁ u₂ w - (model u₁ u₂).bellman β (trial u₁ u₂) w =
      if w = 2 then -max 0 ((1 + (β : ℝ)) * u₁ - u₂) else 0 := by
  have hb : (β : ℝ) ≤ 1 := hβ.le
  have hmono (z : ℝ) (hz : 0 ≤ z) : (β : ℝ) * z ≤ z := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hz]
  fin_cases w
  · change trial u₁ u₂ 0 - (model u₁ u₂).bellman β (trial u₁ u₂) 0 =
      (if (0 : Fin 3) = 2 then -max 0 ((1 + (β : ℝ)) * u₁ - u₂) else 0)
    rw [bellman_zero]
    norm_num [trial, utility]
  · change trial u₁ u₂ 1 - (model u₁ u₂).bellman β (trial u₁ u₂) 1 =
      (if (1 : Fin 3) = 2 then -max 0 ((1 + (β : ℝ)) * u₁ - u₂) else 0)
    rw [bellman_one]
    norm_num [trial, utility]
    rw [max_eq_right (hmono u₁ h₁), sub_self]
  · change trial u₁ u₂ 2 - (model u₁ u₂).bellman β (trial u₁ u₂) 2 =
      (if (2 : Fin 3) = 2 then -max 0 ((1 + (β : ℝ)) * u₁ - u₂) else 0)
    rw [bellman_two]
    norm_num [trial, utility]
    have he : (β : ℝ) * u₂ ≤ max (u₁ + (β : ℝ) * u₁) u₂ :=
      (hmono u₂ h₂).trans (le_max_right _ _)
    rw [max_eq_right he]
    have h : (1 + (β : ℝ)) * u₁ = u₁ + (β : ℝ) * u₁ := by ring
    rw [h]
    rcases le_total (u₁ + (β : ℝ) * u₁) u₂ with hle | hle
    · rw [max_eq_right hle, max_eq_left (sub_nonpos.mpr hle), sub_self, neg_zero]
    · rw [max_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
      ring

/-- The exact residual spread of the consume-all trial supplies the native
discounted relative-error certificate. -/
theorem trial_relative_error (β : ℝ≥0) (hβ : β < 1) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂)
    (w z : Fin 3) :
    (trial u₁ u₂ w - (model u₁ u₂).valueFunction β hβ w) -
      (trial u₁ u₂ z - (model u₁ u₂).valueFunction β hβ z) ≤
        max 0 ((1 + (β : ℝ)) * u₁ - u₂) / (1 - (β : ℝ)) := by
  apply (model u₁ u₂).relative_error_le_of_residual β hβ (trial u₁ u₂)
  intro x y
  rw [trial_residual u₁ u₂ β hβ h₁ h₂ x, trial_residual u₁ u₂ β hβ h₁ h₂ y]
  have hg := le_max_left 0 ((1 + (β : ℝ)) * u₁ - u₂)
  split_ifs <;> linarith

/-- A general approximate continuation table can certify consuming all.
At the same successor, no residual allowance is needed; otherwise both
alternative actions use the native action-gap certificate. -/
theorem certify_consume_all (β : ℝ≥0) (hβ : β < 1) (v : Fin 3 → ℝ) (δ : ℝ)
    (hr : ∀ x y, (v x - (model u₁ u₂).bellman β v x) - (v y - (model u₁ u₂).bellman β v y) ≤ δ)
    (hw : (β : ℝ) * (δ / (1 - (β : ℝ))) ≤
      u₂ + (β : ℝ) * v 0 - (β : ℝ) * v 2)
    (hs : (β : ℝ) * (δ / (1 - (β : ℝ))) ≤
      u₂ + (β : ℝ) * v 0 - (u₁ + (β : ℝ) * v 1)) :
    (model u₁ u₂).valueFunction β hβ 2 =
      (model u₁ u₂).objective β ((model u₁ u₂).valueFunction β hβ) 2 2 := by
  apply (model u₁ u₂).valueFunction_eq_objective_of_gap β hβ v hr 2 (a := 2)
    (by change (2 : Fin 3) ∈ menu 2; decide)
  intro b _
  fin_cases b
  · right
    simpa [model, FiniteDecisionProblem.objective, utility, next] using hw
  · right
    simpa [model, FiniteDecisionProblem.objective, utility, next] using hs
  · left
    exact ⟨rfl, le_rfl⟩

/-- A household with single-unit utility four and bundle utility five gains
one unit by splitting at discount one half. -/
theorem split_strict_example :
    (model 4 5).valueFunction (1/2) (by norm_num) 2 = 6 ∧
      (model 4 5).valueFunction (1/2) (by norm_num) 2 -
      (model 4 5).objective (1/2) ((model 4 5).valueFunction (1/2) (by norm_num)) 2 2 = 1 := by
  constructor
  · rw [value_two 4 5 (1/2) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [consume_all_gap 4 5 (1/2) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end MathEconLibExamples.DiscreteConsumption
