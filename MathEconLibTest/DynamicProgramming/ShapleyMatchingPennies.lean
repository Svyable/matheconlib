/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples

/-! Public-interface pins for the two-state Shapley matching-pennies bridge. -/

@[expose] public section

open MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies

example (v : Fin 2 → ℝ) : game.shapley discount v 0 = (v 0 + v 1) / 4 :=
  shapley_apply_zero v

example (v : Fin 2 → ℝ) : game.shapley discount v 1 = 1 + v 1 / 2 :=
  shapley_apply_one v

example : game.gameValue discount discount_lt_one = ![2 / 3, 2] :=
  gameValue_eq

example :
    ‖approximateValue - game.gameValue discount discount_lt_one‖ ≤ 1 / 10 :=
  norm_approximateValue_sub_gameValue_le

example (n : ℕ) :
    ‖(game.shapley discount)^[n] 0 - game.gameValue discount discount_lt_one‖ ≤
      2 * (1 / 2 : ℝ) ^ n :=
  norm_iterate_zero_sub_gameValue_le n
