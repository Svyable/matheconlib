/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Equality cases for the binary overlap bounds. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

/-- Symmetric confusion attains the squared bound with unequal gains at each report. -/
example :
    let a := fun y : Bool ↦ if y then (4 : ℝ) else 1
    let b := fun y : Bool ↦ if y then (1 : ℝ) else 4
    let L := ∑ y, min (a y) (b y)
    gainOverlap a b ^ 2 = L * ((∑ y, (a y + b y)) - L) := by
  have h : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  norm_num [gainOverlap, Fintype.sum_bool, min_def, h]

/-- A common report with balanced gains attains the upper bound even with an unused output. -/
example :
    let a := fun y : Bool ↦ if y then (1 : ℝ) else 0
    (∑ y, min (a y) (a y)) = gainOverlap a a := by
  norm_num [gainOverlap, Fintype.sum_bool]

#print axioms gainOverlap_le_garble
#print axioms gainOverlap_bounds
#print axioms decisionValue_garble_overlap_bounds
