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

example (v : Bool → ℝ) : shapleyOperator v false = (v false + v true) / 4 :=
  shapleyOperator_false v

example (v : Bool → ℝ) : shapleyOperator v true = 1 + v true / 2 :=
  shapleyOperator_true v

example : ContractingWith (1 / 2 : ℝ≥0) shapleyOperator :=
  shapleyOperator_contractingWith

example : shapleyValue = candidate := shapleyValue_eq_candidate

example : candidate false = 2 / 3 ∧ candidate true = 2 :=
  ⟨candidate_false, candidate_true⟩

example (v : Bool → ℝ) :
    ‖v - candidate‖ ≤ 2 * ‖v - shapleyOperator v‖ :=
  norm_sub_candidate_le_two_mul_residual v

example (n : ℕ) :
    ‖shapleyOperator^[n] 0 - candidate‖ ≤ 2 * (1 / 2 : ℝ) ^ n :=
  norm_iterate_zero_sub_candidate_le n

example : ‖approximateValue - candidate‖ ≤ 1 / 10 :=
  norm_approximateValue_sub_candidate_le
