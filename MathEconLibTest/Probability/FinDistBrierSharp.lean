/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked controls for the exact Brier dimension cost: positive (odd `d = 3` constant
`3 / 2` attained, strictly beating the parity-blind `4 / 3`), falsifier (no constant
above `(2m + 1) / (m * (m + 1))` at odd size, none above `2 / m` at even size), and
boundary (exact recovery `TV = 0`, regret `0`; smallest odd case `m = 1`). -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret

namespace MathEconLibTest.FinDistBrierSharp

/-- Positive control, smallest odd case `m = 1` (`d = 3`): the split-uniform pair has
`TV = 1` and Brier regret exactly `3 / 2`, attaining the odd constant
`(2 * 1 + 1) / (1 * 2) = 3 / 2`, which strictly beats the parity-blind stack constant
`4 / 3` — so "no `c' > 4 / d`" is false at `d = 3`. -/
theorem odd_three_attained :
    tv (oddHalfLaw 1 (by norm_num) true) (oddHalfLaw 1 (by norm_num) false) = 1
      ∧ brierRegret (oddHalfLaw 1 (by norm_num) true) (oddHalfLaw 1 (by norm_num) false)
        = 3 / 2
      ∧ (4 : ℝ) / 3 < 3 / 2 := by
  refine ⟨oddHalfLaw_tv 1 (by norm_num), ?_, by norm_num⟩
  rw [oddHalfLaw_brierRegret]
  norm_num

/-- Positive control: the odd interface inequality holds for every pair on a
three-point alphabet with constant `3 / 2`. -/
theorem odd_three_bound (μ ν : FinDist (Fin 1 ⊕ Fin 2)) :
    (3 : ℝ) / 2 * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  have h := odd_card_brier_constant_mul_tv_sq_le (α := Fin 1 ⊕ Fin 2) 1 (by norm_num)
    (by simp) μ ν
  norm_num at h
  linarith [h]

/-- Falsifier control, odd: no constant above `3 / 2` works on `Fin 1 ⊕ Fin 2`. -/
theorem no_better_odd_three_constant :
    ¬ ∃ c : ℝ, (3 : ℝ) / 2 < c ∧
      ∀ μ ν : FinDist (Fin 1 ⊕ Fin 2), c * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  rintro ⟨c, hc, hall⟩
  exact odd_brier_constant_sharp 1 (by norm_num) ⟨c, by norm_num; exact hc, hall⟩

/-- Falsifier control, even: no constant above `2 / 2 = 1 = 4 / 4` works on
`Bool × Fin 2`, the fixed-alphabet sharpness of `c = 4 / d` at even `d = 4`. -/
theorem no_better_even_four_constant :
    ¬ ∃ c : ℝ, (1 : ℝ) < c ∧
      ∀ μ ν : FinDist (Bool × Fin 2), c * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  rintro ⟨c, hc, hall⟩
  exact even_brier_constant_sharp 2 (by norm_num) ⟨c, by norm_num; exact hc, hall⟩

/-- Boundary control: exact recovery — a law against itself has `TV = 0` and Brier
regret `0`, so both parity constants are tight at the origin as well. -/
theorem self_boundary (μ : FinDist (Fin 1 ⊕ Fin 2)) :
    tv μ μ = 0 ∧ brierRegret μ μ = 0 :=
  ⟨tv_self μ, by simp [brierRegret]⟩

end MathEconLibTest.FinDistBrierSharp
