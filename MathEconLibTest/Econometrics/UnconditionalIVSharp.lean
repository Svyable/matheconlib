/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Econometrics.UnconditionalIVSharp
import Mathlib.Tactic.NormNum

/-! # Exact population sensitivity examples -/

set_option linter.privateModule false

open MathEconLib.Identification
open MathEconLib.Examples.Econometrics.UnconditionalIVSharp

example : identifiedSet {v : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ i, |v.2 i| ≤ r (1/4) (1/4) i}
    (fun v => A v.1 + v.2) (fun v => L v.1) m = Set.Icc 3 5 := by
  rw [sharp_contrast _ _ (by norm_num) (by norm_num)]
  norm_num

example : ∃ h : Fin 3 → ℝ, A h = m ∧ h 0 = 7 := unused_coordinate 7

-- Reusing conditional radius 1/4 as an unconditional radius would
-- permit target 6. Proper mass scaling gives [3,5], which excludes it.
example : (∃ h, (∀ i, |m i - A h i| ≤ r 1 (1/3) i) ∧ L h = 6) := by
  exact attainable 1 (1/3) 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
