/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A three-report manipulation invisible to all pairwise tests -/

set_option linter.privateModule false

open MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- Each type gains one from the previous outcome and loses one from the next. -/
private def value (t s : Fin 3) : ℝ :=
  if t = s then 0 else if t = s + 1 then 1 else -1

example (s t : Fin 3) :
    misreportLoss value id s t + misreportLoss value id t s = 0 := by
  fin_cases s <;> fin_cases t <;> norm_num [misreportLoss, value, Fin.ext_iff]

private theorem triangle : cycleRegret value id 0 [1, 2] = 1 := by
  norm_num [cycleRegret, misreportLoss, value, Fin.ext_iff]

example : IsLeast {ε | ∃ p, RegretAtMost value id p ε} 1 := by
  constructor
  · refine ⟨fun _ => 0, fun t s => ?_⟩
    simp only [id_eq, sub_zero, value, if_pos rfl]
    split <;> norm_num
    split <;> norm_num
  · rintro ε h
    rw [← triangle]
    exact (exists_payment_regretAtMost_iff value id ε).1 h 0 [1, 2] (by decide)

example {T O : Type*} [Finite T] (v : T → O → ℝ) (f : T → O) (a : T) :
    ∃ ε, IsLeast {r | ∃ p, p a = 0 ∧ RegretAtMost v f p r} ε := by
  obtain ⟨b, l, _, h, _⟩ := minimumRegret v f a
  exact ⟨_, h⟩
