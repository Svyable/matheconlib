/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Without a polyhedron, an optimal price can fail to exist

`ConstrainedDuality.exists_optimal_prices` gives an optimal nonnegative price at every feasible
budget, with no Slater condition. The finite occupation-measure polyhedron carries that
result: the program is a finite linear program, and finite LP duality (Farkas' lemma) attains
the dual. This file shows that the polyhedron is load-bearing. Drop it and keep everything
else (a concave objective, one linear budget, a feasible budget, no Slater point), and the
optimal price disappears.

The program is: maximize `√x` over `x ≥ 0` subject to the budget `x ≤ 0`. Only `x = 0` is
feasible, so the value is `0`. The Lagrangian bound of a price `p ≥ 0` is
`sup_{x ≥ 0} (√x - p x)`, which is `1/(4p)` for `p > 0` and `+∞` for `p = 0`.

* `sqrtProgram_value`: every feasible point has value `0`.
* `sqrtProgram_bound_le`: the price `p` caps the Lagrangian at `1/(4p)`, in the form
  `4 p (√x - p x) ≤ 1`.
* `sqrtProgram_inf_bound`: so the bounds come within any `ε > 0` of the value. There is no
  duality gap in the infimum.
* `sqrtProgram_no_optimal_price`: but no price attains it. For every `p ≥ 0` some `x ≥ 0`
  has `√x - p x > 0`, so every bound is strictly above the value.

The objective is concave and the budget is linear, so this isolates what fails: the feasible
set of a Lagrangian relaxation must be polyhedral (or some other qualification must hold) for
the dual to be attained.
-/

@[expose] public section

namespace MathEconLib.Examples.ConstrainedDualityFalsifier

/-- The program's only feasible point gives value `0`. -/
theorem sqrtProgram_value (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ 0) : Real.sqrt x = 0 := by
  rw [le_antisymm hx hx₀, Real.sqrt_zero]

/-- The price `p` caps the Lagrangian `√x - p x` at `1/(4p)`. -/
theorem sqrtProgram_bound_le (p x : ℝ) (hx : 0 ≤ x) :
    4 * p * (Real.sqrt x - p * x) ≤ 1 := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hid : 1 - 4 * p * (Real.sqrt x - p * x) = (2 * p * Real.sqrt x - 1) ^ 2 := by
    linear_combination (-4 * p ^ 2) * hsq
  have := sq_nonneg (2 * p * Real.sqrt x - 1)
  linarith

/-- The Lagrangian bounds come within any `ε > 0` of the value `0`. -/
theorem sqrtProgram_inf_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ, 0 ≤ x → Real.sqrt x - p * x ≤ ε := by
  refine ⟨1 / ε, (one_div_pos.mpr hε).le, fun x hx ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (sqrtProgram_bound_le (1 / ε) x hx) hε.le
  have hpε : 1 / ε * ε = 1 := div_mul_cancel₀ 1 hε.ne'
  have h3 : ε * (4 * (1 / ε) * (Real.sqrt x - 1 / ε * x)) =
      4 * (Real.sqrt x - 1 / ε * x) * (1 / ε * ε) := by ring
  rw [h3, hpε] at h
  linarith

/-- **No optimal price.** Every nonnegative price leaves the Lagrangian strictly positive
somewhere, so no price attains the value `0`. -/
theorem sqrtProgram_no_optimal_price (p : ℝ) (hp : 0 ≤ p) :
    ∃ x : ℝ, 0 ≤ x ∧ 0 < Real.sqrt x - p * x := by
  have hp1 : 0 < p + 1 := by linarith
  set t : ℝ := 1 / (p + 1)
  have htpos : 0 < t := one_div_pos.mpr hp1
  have htp : t * (p + 1) = 1 := div_mul_cancel₀ 1 hp1.ne'
  refine ⟨t ^ 2, sq_nonneg t, ?_⟩
  rw [Real.sqrt_sq htpos.le]
  have key : t - p * t ^ 2 = t ^ 2 := by linear_combination (-t) * htp
  rw [key]
  exact pow_pos htpos 2

end MathEconLib.Examples.ConstrainedDualityFalsifier
