/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # A reversal in the preferred default shift -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.Decision.ShiftSwap

noncomputable section

private def law : FinDist Bool :=
  ⟨fun i ↦ if i then 1 / 10 else 9 / 10, by
    constructor
    · intro i
      cases i <;> norm_num
    · norm_num [Fintype.sum_bool]⟩

private theorem law_apply (i : Bool) : law i = if i then 1 / 10 else 9 / 10 := rfl

private def early (i : Bool) : ℝ := if i then 300 else 90
private def late (_ : Bool) : ℝ := 100

example : book law early late 10 - book law late early 10 = -8 ∧
    book law early late 90 = book law late early 90 ∧
    book law early late 200 - book law late early 200 = 11 := by
  norm_num [book, early, late, FinDist.expect, FinDist.pmf_eq_coe, law_apply,
    Fintype.sum_bool, smul_eq_mul, max_def]

example : book law early late 0 = book law late early 0 := free_swap law early late

example {α : Type*} [Fintype α] (d : FinDist α) (X Y : α → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    book d Y X c ≤ book d X Y c ↔ 0 ≤ d.expect (fun i ↦ max (-c) (min c (X i - Y i))) :=
  early_optimal_iff d X Y c hc
