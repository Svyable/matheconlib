/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public contracts for the least excessive majorant characterization. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming MathEconLib.DynamicProgramming.OptimalStopping
open MathEconLib.Probability NNReal

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0) (hβ : β < 1) (u : S → ℝ)

example : IsExcessive M β u ↔ bellman M β u ≤ u :=
  isExcessive_iff_bellman_le M β

example : IsExcessive M β (valueFunction M β hβ) :=
  isExcessive_valueFunction M β hβ

example (hu : IsExcessive M β u) : valueFunction M β hβ ≤ u :=
  valueFunction_le_of_isExcessive M β hβ hu

example : IsLeast {u | IsExcessive M β u} (valueFunction M β hβ) :=
  valueFunction_isLeast_isExcessive M β hβ
