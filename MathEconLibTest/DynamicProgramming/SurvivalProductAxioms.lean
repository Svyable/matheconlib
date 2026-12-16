/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.SurvivalProduct

/-!
# Axiom checks and controls for the survival-product bound

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.DynamicProgramming.SurvivalProduct

#print axioms tsum_survival_eq
#print axioms abs_sub_le_tsum_survival
#print axioms abs_sub_le_min_of_rowTV_le
#print axioms abs_sub_le_min_of_scoreRegret_le
#print axioms cap_lt_closedForm_of_one_lt

/-- Positive control: `γ = η = 1 / 2` gives series value
`(1 / 2) / ((1 / 2) * (3 / 4)) = 4 / 3`. -/
example : ∑' t : ℕ, (1 / 2 : ℝ) ^ t * (1 - (1 - 1 / 2) ^ (t + 1)) = 4 / 3 := by
  rw [tsum_survival_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Falsifier control: at `η = 2`, `γ = 1 / 2` the uncapped closed form `8 / 3`
strictly exceeds the cap `2`, so dropping the `min` loses sharpness. -/
example : (1 : ℝ) / (1 - 1 / 2) < 2 / ((1 - 1 / 2) * (1 - 1 / 2 + 1 / 2 * 2)) :=
  cap_lt_closedForm_of_one_lt (by norm_num) (by norm_num) (by norm_num)

/-- Boundary controls: `η = 0` gives `0`, `γ = 0` gives `η`, `η = 1` saturates
at the value range. -/
example : ∑' t : ℕ, (1 / 2 : ℝ) ^ t * (1 - (1 - (0 : ℝ)) ^ (t + 1)) = 0 :=
  tsum_survival_zero (by norm_num) (by norm_num)

example : ∑' t : ℕ, (0 : ℝ) ^ t * (1 - (1 - 1 / 3) ^ (t + 1)) = 1 / 3 :=
  tsum_survival_gamma_zero (by norm_num) (by norm_num)

example : ∑' t : ℕ, (1 / 2 : ℝ) ^ t * (1 - (1 - (1 : ℝ)) ^ (t + 1)) = 2 := by
  rw [tsum_survival_one (by norm_num) (by norm_num)]
  norm_num
