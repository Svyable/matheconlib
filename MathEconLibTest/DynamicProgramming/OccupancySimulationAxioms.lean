/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.OccupancySimulation

/-!
# Axiom checks and falsifier control for the occupancy simulation bound

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.DynamicProgramming.OccupancySimulation

#print axioms expect_le_of_recursion
#print axioms abs_sub_le_rowTV_add
#print axioms abs_expect_sub_le_of_visitation_domination
#print axioms abs_expect_sub_le_of_stationary
#print axioms pi_average_insufficient

/-- Falsifier control: no constant multiple of the π-averaged row error
bounds the μ-averaged loss in the `pi_average_insufficient` example, since
the π-average is `0` and the loss is `2`. -/
example : ¬ ∃ κ : ℝ, (2 : ℝ) ≤ κ * 0 / (1 - 1 / 2) ^ 2 := by
  rintro ⟨κ, hκ⟩
  norm_num at hκ
