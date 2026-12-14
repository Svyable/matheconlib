/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.SingleParameter.ApproximateIC
import Mathlib.Tactic.NormNum

/-!
# Sharp two-report examples

The first example rewards incorrect endpoint forecasts. The second gives the object
to the low type at price one half, while the high type opts out.
-/

-- This test module only contains local examples.
set_option linter.privateModule false

open MathEconLib

namespace ApproximateICTest

-- At probabilities zero and one, swapping the two endpoint rewards costs one at each end.
example : ((1 : ℝ) - 0) - (0 - 1) = 2 * 1 / (1 - 0) := by
  apply le_antisymm
  · exact Choice.scoreSpread_sub_le_of_binary_regret (s := 0) (t := 1) (ε := 1)
      (a₀ := 0) (a₁ := 1) (b₀ := 1) (b₁ := 0) (by norm_num) (by norm_num) (by norm_num)
  · norm_num

private noncomputable def reversed : SingleParameterProblem Bool where
  lowestType := 0
  highestType := 1
  allocation a := if a then 1 else 0
  allocation_range a := by cases a <;> simp
  payment a := if a then 1 / 2 else 0
  strategy s := decide (s = 0)

-- The two cross-deviations imply a budget of at least one half.
example {ε : ℝ} (hs : reversed.payoff 0 (reversed.strategy 1) ≤ reversed.U 0 + ε)
    (ht : reversed.payoff 1 (reversed.strategy 0) ≤ reversed.U 1 + ε) :
    1 ≤ 2 * ε := by
  have h := reversed.q_sub_le_of_approximateIC (by norm_num) hs ht
  norm_num [reversed] at h
  exact h

example : reversed.payoff 0 (reversed.strategy 1) = reversed.U 0 + 1 / 2 ∧
    reversed.payoff 1 (reversed.strategy 0) = reversed.U 1 + 1 / 2 := by
  norm_num [reversed]

-- With two arbitrary transfers the same reversal is feasible exactly at or above this budget.
example (ε : ℝ) :
    (∃ c : ℝ, 0 * 0 + c ≤ 0 * 1 + ε ∧ 1 * 1 ≤ 1 * 0 + c + ε) ↔ 1 ≤ ε + ε := by
  rw [Choice.exists_intercept_iff_mul_slope_sub_le]
  norm_num

end ApproximateICTest
