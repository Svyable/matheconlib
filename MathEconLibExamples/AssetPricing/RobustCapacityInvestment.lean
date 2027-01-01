/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.RobustCapacity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Optimal investment with a robust mean-shortfall budget

A unit of capacity costs one, and a unit of permitted expected unmet demand costs
lambda. Minimize capacity plus lambda times shortage tolerance on (0,m].
The capacity function is the sharp two-moment stop-loss envelope inverse from
RobustCapacity (#2132). This is a static distributionally robust objective, not an
outage-probability, dynamic-storage, or empirical investment model.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.CallMomentBound

/-- Total investment and shortage penalty at a chosen positive tolerance. -/
def investmentCost (m q λ e : ℝ) : ℝ := capacity m q e + λ * e

/-- Low-branch cost above its common supporting line. -/
theorem capacity_tangent_gap (m q e : ℝ) (hm : 0 < m) (he : 0 < e) :
    (m - e + (q - m ^ 2) / (4 * e)) - q * (m - e) / m ^ 2 =
      (q - m ^ 2) * (m - 2 * e) ^ 2 / (4 * e * m ^ 2) := by
  field_simp [hm.ne', he.ne']
  ring

/-- The linear high-branch expression supports the entire capacity curve. -/
theorem capacity_ge_tangent (m q e : ℝ) (hm : 0 < m) (he : 0 < e)
    (hq : m ^ 2 ≤ q) : q * (m - e) / m ^ 2 ≤ capacity m q e := by
  by_cases h : m / 2 ≤ e
  · simp only [capacity, h, ite_true]
  · simp only [capacity, h, ite_false]
    have hg := capacity_tangent_gap m q e hm he
    have hn : 0 ≤ (q - m ^ 2) * (m - 2 * e) ^ 2 / (4 * e * m ^ 2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg _)) (by positivity)
    linarith only [hg, hn]

/-- At tolerance equal to the mean no capacity is needed. -/
theorem investment_at_mean (m q λ : ℝ) (hm : 0 < m) :
    investmentCost m q λ m = λ * m := by
  have h : m / 2 ≤ m := by linarith only [hm]
  simp only [investmentCost, capacity, h, ite_true, sub_self, mul_zero, zero_div, zero_add]

/-- Below the marginal price q/m², no positive capacity investment can improve
the objective attained by accepting tolerance m. -/
theorem investment_low_price (m q λ e : ℝ) (hm : 0 < m) (hq : m ^ 2 ≤ q)
    (hλ : λ ≤ q / m ^ 2) (he : 0 < e) (hem : e ≤ m) :
    investmentCost m q λ m ≤ investmentCost m q λ e := by
  rw [investment_at_mean m q λ hm]
  unfold investmentCost
  have hc := capacity_ge_tangent m q e hm he hq
  have hline : q * (m - e) / m ^ 2 + λ * e =
      λ * m + (q / m ^ 2 - λ) * (m - e) := by ring
  linarith only [hc, hline,
    mul_nonneg (sub_nonneg.mpr hλ) (sub_nonneg.mpr hem)]

/-- At the critical penalty every tolerance in [m/2,m] ties with the optimum. -/
theorem investment_critical_flat (m q e : ℝ) (hm : 0 < m)
    (he : m / 2 ≤ e) :
    investmentCost m q (q / m ^ 2) e = (q / m ^ 2) * m := by
  simp only [investmentCost, capacity, he, ite_true]
  ring

/-- On the low branch, the difference from the prescribed stationary point is
exactly a nonnegative quadratic-over-linear gap. -/
theorem low_investment_gap (m q λ e e0 : ℝ) (he : 0 < e) (h0 : 0 < e0)
    (hλ : λ = 1 + (q - m ^ 2) / (4 * e0 ^ 2)) :
    (m - e + (q - m ^ 2) / (4 * e) + λ * e) -
      (m - e0 + (q - m ^ 2) / (4 * e0) + λ * e0) =
        (λ - 1) * (e - e0) ^ 2 / e := by
  rw [hλ]
  field_simp [he.ne', h0.ne']
  ring

/-- The low-regime stationary price is strictly above the linear branch slope
when the variance is positive and the target tolerance is below m/2. -/
theorem stationary_price_gt (m q λ e0 : ℝ) (hm : 0 < m) (hq : m ^ 2 < q)
    (h0 : 0 < e0) (hhalf : e0 < m / 2)
    (hλ : λ = 1 + (q - m ^ 2) / (4 * e0 ^ 2)) :
    q / m ^ 2 < λ := by
  have hsmall : 4 * e0 ^ 2 < m ^ 2 := by
    have hh := (sq_lt_sq₀ (show 0 ≤ 2 * e0 by positivity) hm.le).2
      (show 2 * e0 < m by linarith only [hhalf])
    nlinarith only [hh]
  have hd : 0 < 4 * e0 ^ 2 := by positivity
  have hfrac := div_lt_div_of_pos_left (sub_pos.mpr hq) hd hsmall
  have heq : (q - m ^ 2) / m ^ 2 = q / m ^ 2 - 1 := by
    rw [sub_div, div_self (pow_ne_zero _ hm.ne')]
  linarith only [hλ, hfrac, heq]

/-- For positive variance, a prescribed low-branch stationary point is the unique
global optimum over positive tolerances at most m. -/
theorem investment_unique_low (m q λ e0 e : ℝ) (hm : 0 < m) (hq : m ^ 2 < q)
    (h0 : 0 < e0) (hhalf : e0 < m / 2)
    (hλ : λ = 1 + (q - m ^ 2) / (4 * e0 ^ 2))
    (he : 0 < e) (_hem : e ≤ m) (hne : e ≠ e0) :
    investmentCost m q λ e0 < investmentCost m q λ e := by
  have hlambda : 0 < λ - 1 := by
    rw [hλ, add_sub_cancel_left]
    exact div_pos (sub_pos.mpr hq) (by positivity)
  have h0cost : investmentCost m q λ e0 =
      m - e0 + (q - m ^ 2) / (4 * e0) + λ * e0 := by
    simp only [investmentCost, capacity, not_le.mpr hhalf, ite_false]
  by_cases h : m / 2 ≤ e
  · have hboundary : investmentCost m q λ (m / 2) =
        m - m / 2 + (q - m ^ 2) / (4 * (m / 2)) + λ * (m / 2) := by
      simp only [investmentCost, capacity, le_rfl, ite_true, capacity_boundary m q hm]
    have hg := low_investment_gap m q λ (m / 2) e0 (by positivity) h0 hλ
    have hp : 0 < (λ - 1) * (m / 2 - e0) ^ 2 / (m / 2) :=
      div_pos (mul_pos hlambda (sq_pos_of_pos (sub_pos.mpr hhalf))) (by positivity)
    have hlt : investmentCost m q λ e0 < investmentCost m q λ (m / 2) := by
      rw [h0cost, hboundary]
      linarith only [hg, hp]
    have hmono : investmentCost m q λ (m / 2) ≤ investmentCost m q λ e := by
      simp only [investmentCost, capacity, h, le_rfl, ite_true]
      have hprice := stationary_price_gt m q λ e0 hm hq h0 hhalf hλ
      have hl : q * (m - e) / m ^ 2 + λ * e -
          (q * (m - m / 2) / m ^ 2 + λ * (m / 2)) =
            (λ - q / m ^ 2) * (e - m / 2) := by ring
      linarith only [hl, mul_nonneg (sub_nonneg.mpr hprice.le) (sub_nonneg.mpr h)]
    exact hlt.trans_le hmono
  · have hgap := low_investment_gap m q λ e e0 he h0 hλ
    have hp : 0 < (λ - 1) * (e - e0) ^ 2 / e :=
      div_pos (mul_pos hlambda (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) he
    rw [h0cost]
    simp only [investmentCost, capacity, h, ite_false]
    linarith only [hgap, hp]

/-- Exact low-price, critical-price and interior optimum controls. -/
theorem investment_controls :
    investmentCost 2 5 1 2 = 2 ∧
      investmentCost 2 5 (5 / 4) 1 = 5 / 2 ∧
      investmentCost 2 5 2 (1 / 2) = 3 := by
  norm_num [investmentCost, capacity]

end MathEconLibExamples.CallMomentBound
