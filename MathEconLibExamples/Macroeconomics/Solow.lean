/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solow steady states and the Golden Rule

A discrete-time, one-sector economy accumulates capital per effective worker `k`. A share `s`
of output `f k` is saved and invested, capital depreciates at rate `δ`, and effective labor
grows by the gross factor `Γ` each period. Capital per effective worker therefore evolves by

`Γ * k' = (1 - δ) * k + s * f k`,

and consumption per effective worker is the unsaved output `(1 - s) * f k`. With population
growth `n` and labor-augmenting technical progress `g`, the factor is `Γ = (1 + n) * (1 + g)`.

The economic setting has `0 ≤ s ≤ 1`, `0 < δ ≤ 1`, `0 < Γ`, and nonnegative output on
nonnegative capital. Each theorem assumes only the conditions it uses: the steady-state
identities need `Γ ≠ 0`, and feasibility adds the remaining bounds. `capitalStep` divides by
`Γ` with Lean's total division, so at `Γ = 0` it returns `0` and has no economic meaning; no
result here concerns that case.

A steady state is a fixed point of this update. The general results say that `k` is a steady
state exactly when investment covers break-even investment, `s * f k = (Γ - 1 + δ) * k`, and that
steady-state consumption is then output net of break-even investment, `f k - (Γ - 1 + δ) * k`,
whatever the saving rate that sustains `k`. Phelps's Golden Rule follows: a capital stock
maximizing `f k - (Γ - 1 + δ) * k` bounds consumption in every steady state.

The worked instance takes `f = √·` and `Γ = 1`. Its steady states are `0` and `(s / δ) ^ 2`;
steady-state consumption on the second branch is `s * (1 - s) / δ`, which is largest exactly at
the Golden Rule saving rate `s = 1 / 2`. The inequality is derived by applying the general
Golden Rule bound to this instance.

Steady states are fixed points, not limits: the zero state remains a steady state for every
saving rate, and nothing here asserts convergence from a given initial stock.

## Main definitions

* `capitalStep f Γ s δ`: Next period's capital per effective worker.
* `consumption f s`: Consumption per effective worker, `(1 - s) * f k`.
* `sqrtSteadyState s δ`: The steady-state branch `(s / δ) ^ 2` of the square-root instance.

## Main statements

* `capitalStep_nonneg`: The update keeps capital nonnegative when output is nonnegative,
  `0 ≤ s`, `δ ≤ 1`, and `0 < Γ`.
* `isFixedPt_capitalStep_iff`: Steady states are exactly the break-even capital stocks.
* `consumption_eq_of_isFixedPt`: Steady-state consumption is `f k - (Γ - 1 + δ) * k`.
* `consumption_le_of_isFixedPt_of_isMaxOn`: The Golden Rule bound on steady-state consumption.
* `isFixedPt_sqrt_iff`: For `f = √·` and `Γ = 1`, the steady states are `0` and `(s / δ) ^ 2`.
* `consumption_sqrtSteadyState`: Consumption on that branch is `s * (1 - s) / δ`.
* `sqrtSteadyState_strictMonoOn`: The branch is strictly increasing in the saving rate.
* `consumption_sqrtSteadyState_le` and `consumption_sqrtSteadyState_eq_iff`: The saving rate
  `1 / 2` maximizes steady-state consumption on the branch, uniquely.

## Scope

This example covers steady states and steady-state consumption only. It does not formalize
convergence, existence of a positive steady state for a general production function, the
continuous-time model, discounted welfare, or optimality along transition paths. The Golden
Rule compares steady states; it does not say that saving half of output is optimal for a
household.

## References

This is a textbook formalization, not a new result. Solow (1956) works in continuous time,
without depreciation or technical progress, with capital per worker following
`r' = s * F(r, 1) - n * r`. This module uses the discrete-time analogue with depreciation and
labor-augmenting progress and covers only its steady-state relations. Phelps (1961)
characterizes the Golden Rule by the condition that the marginal product of capital equal the
growth rate; here the maximization is stated directly, so no differentiability is assumed.

Robert M. Solow (1956), *A Contribution to the Theory of Economic Growth*,
*Quarterly Journal of Economics* **70**(1), 65–94.
[DOI: 10.2307/1884513](https://doi.org/10.2307/1884513).

Edmund S. Phelps (1961), *The Golden Rule of Accumulation: A Fable for Growthmen*,
*American Economic Review* **51**(4), 638–643.
[JSTOR: 1812790](https://www.jstor.org/stable/1812790).
-/

@[expose] public section

open Function

namespace MathEconLib.Examples.Macroeconomics.Solow

/-! ### The general capital update -/

section General

variable {f : ℝ → ℝ} {Γ s δ k : ℝ}

/-- Next period's capital per effective worker, given output per effective worker `f`, the gross
growth factor `Γ` of effective labor, the saving rate `s`, and the depreciation rate `δ`:
`Γ * capitalStep f Γ s δ k = (1 - δ) * k + s * f k`. -/
noncomputable def capitalStep (f : ℝ → ℝ) (Γ s δ k : ℝ) : ℝ :=
  ((1 - δ) * k + s * f k) / Γ

/-- Consumption per effective worker: the share `1 - s` of output that is not saved. -/
def consumption (f : ℝ → ℝ) (s k : ℝ) : ℝ :=
  (1 - s) * f k

/-- The update keeps capital nonnegative. -/
theorem capitalStep_nonneg (hΓ : 0 < Γ) (hs : 0 ≤ s) (hδ : δ ≤ 1) (hk : 0 ≤ k)
    (hf : 0 ≤ f k) : 0 ≤ capitalStep f Γ s δ k :=
  div_nonneg (add_nonneg (mul_nonneg (by linarith) hk) (mul_nonneg hs hf)) hΓ.le

/-- With no output from zero capital, zero capital is a steady state for every saving rate. -/
theorem isFixedPt_capitalStep_zero (hf : f 0 = 0) : IsFixedPt (capitalStep f Γ s δ) 0 := by
  simp [IsFixedPt, capitalStep, hf]

/-- A capital stock is a steady state exactly when investment equals break-even investment,
the capital needed to offset depreciation and growth in effective labor. -/
theorem isFixedPt_capitalStep_iff (hΓ : Γ ≠ 0) :
    IsFixedPt (capitalStep f Γ s δ) k ↔ s * f k = (Γ - 1 + δ) * k := by
  rw [IsFixedPt, capitalStep, div_eq_iff hΓ]
  constructor <;> intro h <;> linear_combination h

/-- Steady-state consumption is output net of break-even investment. -/
theorem consumption_eq_of_isFixedPt (hΓ : Γ ≠ 0) (h : IsFixedPt (capitalStep f Γ s δ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k := by
  rw [consumption]
  linear_combination -(isFixedPt_capitalStep_iff hΓ).1 h

/-- **The Golden Rule** (Phelps, 1961). If `kG` maximizes output net of break-even investment over
a set `S`, then consumption in any steady state in `S`, sustained by any saving rate, is at most
`f kG - (Γ - 1 + δ) * kG`. -/
theorem consumption_le_of_isFixedPt_of_isMaxOn {kG : ℝ} {S : Set ℝ} (hΓ : Γ ≠ 0)
    (hG : IsMaxOn (fun k ↦ f k - (Γ - 1 + δ) * k) S kG) (hk : k ∈ S)
    (h : IsFixedPt (capitalStep f Γ s δ) k) :
    consumption f s k ≤ f kG - (Γ - 1 + δ) * kG := by
  rw [consumption_eq_of_isFixedPt hΓ h]
  exact isMaxOn_iff.1 hG k hk

end General

/-! ### Square-root output without effective-labor growth -/

section Sqrt

variable {s δ k : ℝ}

/-- The positive steady-state branch `(s / δ) ^ 2` for output `√k` and `Γ = 1`. -/
noncomputable def sqrtSteadyState (s δ : ℝ) : ℝ :=
  (s / δ) ^ 2

/-- For output `√k` and `Γ = 1`, the nonnegative steady states are `0` and `(s / δ) ^ 2`.
The two coincide when `s = 0`. -/
theorem isFixedPt_sqrt_iff (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    IsFixedPt (capitalStep Real.sqrt 1 s δ) k ↔ k = 0 ∨ k = sqrtSteadyState s δ := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ k = r ^ 2 :=
    ⟨√k, Real.sqrt_nonneg k, (Real.sq_sqrt hk).symm⟩
  have hq : 0 ≤ s / δ := div_nonneg hs hδ.le
  rw [isFixedPt_capitalStep_iff one_ne_zero, Real.sqrt_sq hr, sqrtSteadyState,
    sq_eq_sq₀ hr hq, pow_eq_zero_iff two_ne_zero]
  constructor
  · intro h
    have h' : r * (s - δ * r) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · right
      field_simp
      linarith
  · rintro (rfl | rfl)
    · ring
    · field_simp
      ring

/-- Consumption on the positive branch is `s * (1 - s) / δ`. -/
theorem consumption_sqrtSteadyState (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) = s * (1 - s) / δ := by
  rw [consumption, sqrtSteadyState, Real.sqrt_sq (div_nonneg hs hδ.le)]
  ring

/-- Saving more raises steady-state capital on the positive branch. -/
theorem sqrtSteadyState_strictMonoOn (hδ : 0 < δ) :
    StrictMonoOn (fun s ↦ sqrtSteadyState s δ) (Set.Ici 0) := by
  intro a ha b _ hab
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hab hδ) (div_nonneg ha hδ.le) two_ne_zero

/-- The Golden Rule capital stock `1 / (4 * δ ^ 2)` maximizes `√k - δ * k` over nonnegative
capital. -/
private theorem isMaxOn_sqrt_sub (hδ : 0 < δ) :
    IsMaxOn (fun k ↦ √k - (1 - 1 + δ) * k) (Set.Ici 0) (sqrtSteadyState (1 / 2) δ) := by
  rw [isMaxOn_iff]
  intro k (hk : 0 ≤ k)
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ k = r ^ 2 :=
    ⟨√k, Real.sqrt_nonneg k, (Real.sq_sqrt hk).symm⟩
  have hG : 0 ≤ 1 / 2 / δ := div_nonneg (by norm_num) hδ.le
  simp only [sqrtSteadyState, Real.sqrt_sq hr, Real.sqrt_sq hG]
  have key : 1 / 2 / δ - (1 - 1 + δ) * (1 / 2 / δ) ^ 2 - (r - (1 - 1 + δ) * r ^ 2) =
      (2 * δ * r - 1) ^ 2 / (4 * δ) := by
    field_simp
    ring
  have hsq : 0 ≤ (2 * δ * r - 1) ^ 2 / (4 * δ) := by positivity
  linarith

/-- **The Golden Rule** for the square-root instance: among saving rates `s ≥ 0`, steady-state
consumption on the positive branch is largest at `s = 1 / 2`. The proof applies
`consumption_le_of_isFixedPt_of_isMaxOn`. -/
theorem consumption_sqrtSteadyState_le (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) ≤
      consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) δ) := by
  have hfix : IsFixedPt (capitalStep Real.sqrt 1 s δ) (sqrtSteadyState s δ) :=
    (isFixedPt_sqrt_iff hs hδ (sq_nonneg _)).2 (Or.inr rfl)
  have hfixG : IsFixedPt (capitalStep Real.sqrt 1 (1 / 2) δ) (sqrtSteadyState (1 / 2) δ) :=
    (isFixedPt_sqrt_iff (by norm_num) hδ (sq_nonneg _)).2 (Or.inr rfl)
  rw [consumption_eq_of_isFixedPt one_ne_zero hfixG]
  exact consumption_le_of_isFixedPt_of_isMaxOn one_ne_zero (isMaxOn_sqrt_sub hδ)
    (sq_nonneg _) hfix

/-- The Golden Rule saving rate is the unique maximizer on the positive branch. -/
theorem consumption_sqrtSteadyState_eq_iff (hs : 0 ≤ s) (hδ : 0 < δ) :
    consumption Real.sqrt s (sqrtSteadyState s δ) =
        consumption Real.sqrt (1 / 2) (sqrtSteadyState (1 / 2) δ) ↔ s = 1 / 2 := by
  rw [consumption_sqrtSteadyState hs hδ, consumption_sqrtSteadyState (by norm_num) hδ,
    div_left_inj' hδ.ne']
  constructor
  · intro h
    have h' : (s - 1 / 2) ^ 2 = 0 := by linear_combination -h
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h']
  · rintro rfl
    norm_num

end Sqrt

end MathEconLib.Examples.Macroeconomics.Solow
