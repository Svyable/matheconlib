/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # A fee cliff and the critical phaseout width -/

set_option linter.privateModule false

open MathEconLibExamples.Decision.CareSubsidy

example : cliff (4 / 5) 300 120 1000 1000 - cliff (4 / 5) 300 120 1000 1100 = 40 := by
  norm_num [cliff]

example (x y : ℝ) (h : x < y) :
    cliff (4 / 5) 300 120 1000 y < cliff (4 / 5) 300 120 1000 x ↔
      x ≤ 1000 ∧ 1000 < y ∧ 4 / 5 * (y - x) < 120 :=
  extra_shift_loss_iff _ _ _ _ (by norm_num) h

example : MonotoneOn (phaseout (4 / 5) 300 120 1000 150) (Set.Ici 0) :=
  (phaseout_monotoneOn_iff (4 / 5) 300 120 1000 (w := 150)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

example : phaseout (4 / 5) 300 120 1000 150 1000 =
    phaseout (4 / 5) 300 120 1000 150 1150 := by
  norm_num [phaseout, max_def]

example : phaseout (4 / 5) 300 120 1000 100 1000 -
    phaseout (4 / 5) 300 120 1000 100 1100 = 40 := by
  norm_num [phaseout, max_def]
