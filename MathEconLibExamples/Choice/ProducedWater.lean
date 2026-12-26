/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

/-!
# Produced water reuse for a shale gas completion

A pad has an existing stock of produced water. Recovered water displaces freshwater
one for one. All remaining stock, including treatment rejects, requires disposal.
The treatment limit is measured in usable output. It can incorporate a recovery
fraction times available feed. There is no storage or export in this period.

The gas decision compares the entire project with an outside payoff, which may
include costs of managing the stock without drilling. Output is fixed conditional
on completion. All quantities and prices use consistent units.
-/

@[expose] public section

namespace MathEconLib.Examples.ProducedWater

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Water quantities, caps and unit prices. Treatment costs are linear plus quadratic. -/
structure Pad (K : Type*) where
  demand : K
  stock : K
  withdrawal : K
  disposal : K
  capacity : K
  freshPrice : K
  disposalPrice : K
  linear : K
  curvature : K

variable (p : Pad K)

/-- Physical balances for a recovered volume x. -/
def Feasible (x : K) : Prop :=
  0 ≤ x ∧ x ≤ p.capacity ∧ 0 ≤ p.demand - x ∧ p.demand - x ≤ p.withdrawal ∧
    0 ≤ p.stock - x ∧ p.stock - x ≤ p.disposal

/-- Both caps can force reuse of the same unit. -/
def floorReuse : K := max 0 (max (p.demand - p.withdrawal) (p.stock - p.disposal))

/-- Usable volume is limited by treatment, demand and feed. -/
def ceilingReuse : K := min p.capacity (min p.demand p.stock)

/-- The water balances reduce to one closed interval. -/
theorem feasible_iff (x : K) :
    Feasible p x ↔ floorReuse p ≤ x ∧ x ≤ ceilingReuse p := by
  simp only [Feasible, floorReuse, ceilingReuse, max_le_iff, le_min_iff, sub_nonneg]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨⟨a, by constructor <;> linarith⟩, b, c, e⟩
  · rintro ⟨⟨a, d, f⟩, b, c, e⟩
    exact ⟨a, b, c, by linarith, e, by linarith⟩

/-- Exact feasibility test, including coincident endpoints. -/
theorem exists_iff : (∃ x, Feasible p x) ↔ floorReuse p ≤ ceilingReuse p := by
  simp only [feasible_iff]
  exact ⟨fun ⟨_, a, b⟩ => a.trans b, fun h => ⟨_, le_rfl, h⟩⟩

/-- Total water bill conditional on completing the well. -/
def cost (x : K) : K :=
  p.freshPrice * (p.demand - x) + p.disposalPrice * (p.stock - x) +
    p.linear * x + p.curvature * x ^ 2

/-- Net unit saving before the quadratic treatment charge. -/
def saving : K := p.freshPrice + p.disposalPrice - p.linear

/-- Clip the unconstrained optimum to the physical interval. -/
def reuse : K :=
  max (floorReuse p) (min (ceilingReuse p) (saving p / (2 * p.curvature)))

theorem reuse_feasible (h : floorReuse p ≤ ceilingReuse p) : Feasible p (reuse p) :=
  (feasible_iff p _).2 ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

omit [IsStrictOrderedRing K] in
/-- Exact excess cost, retaining the marginal cost term at either binding cap. -/
theorem cost_gap (x : K) :
    cost p x - cost p (reuse p) = p.curvature * (x - reuse p) ^ 2 +
      (2 * p.curvature * reuse p - saving p) * (x - reuse p) := by
  unfold cost saving
  ring

theorem loss_bound (ha : 0 < p.curvature) {x : K} (hx : Feasible p x) :
    p.curvature * (x - reuse p) ^ 2 ≤ cost p x - cost p (reuse p) := by
  obtain ⟨hl, hu⟩ := (feasible_iff p x).1 hx
  have hd : 0 < 2 * p.curvature := by linarith
  rw [cost_gap, le_add_iff_nonneg_right]
  rcases le_total (saving p / (2 * p.curvature)) (floorReuse p) with h | h
  · rw [reuse, max_eq_left ((min_le_right _ _).trans h)]
    exact mul_nonneg (sub_nonneg.mpr (by linarith [(div_le_iff₀ hd).mp h])) (sub_nonneg.mpr hl)
  rw [reuse, max_eq_right (le_min (hl.trans hu) h)]
  rcases le_total (ceilingReuse p) (saving p / (2 * p.curvature)) with k | k
  · rw [min_eq_left k]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (by linarith [(le_div_iff₀ hd).mp k])) (sub_nonpos.mpr hu)
  rw [min_eq_right k, mul_div_cancel₀ _ hd.ne', sub_self, zero_mul]

/-- Every distinct feasible alternative is strictly more expensive. -/
theorem strict_loss (ha : 0 < p.curvature) {x : K} (hx : Feasible p x)
    (hne : x ≠ reuse p) : cost p (reuse p) < cost p x :=
  sub_pos.mp ((mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le
    (loss_bound p ha hx))

/-- A viable plan exists exactly at or above the break-even gas price,
provided the physical caps are compatible. Fixed costs exclude water. -/
theorem completion_iff (ha : 0 < p.curvature) (price output fixed outside : K)
    (hq : 0 < output) :
    (∃ x, Feasible p x ∧ outside ≤ price * output - fixed - cost p x) ↔
      floorReuse p ≤ ceilingReuse p ∧
        (outside + fixed + cost p (reuse p)) / output ≤ price := by
  rw [div_le_iff₀ hq]
  constructor
  · rintro ⟨x, hx, h⟩
    have hc := (mul_nonneg ha.le (sq_nonneg _)).trans (loss_bound p ha hx)
    exact ⟨(exists_iff p).mp ⟨x, hx⟩, by linarith⟩
  · rintro ⟨h, hp⟩
    exact ⟨_, reuse_feasible p h, by linarith⟩

/-- When both shortfalls coincide, easing either cap alone preserves every plan. -/
theorem tied_caps (tie : p.demand - p.withdrawal = p.stock - p.disposal)
    {d : K} (hd : 0 ≤ d) (x : K) :
    (Feasible { p with withdrawal := p.withdrawal + d } x ↔ Feasible p x) ∧
    (Feasible { p with disposal := p.disposal + d } x ↔ Feasible p x) := by
  simp only [feasible_iff, floorReuse, ceilingReuse]
  have hf : p.demand - (p.withdrawal + d) ≤ p.stock - p.disposal := by linarith
  have hw : p.stock - (p.disposal + d) ≤ p.demand - p.withdrawal := by linarith
  rw [max_eq_right hf, max_eq_left hw, tie, max_self]
  exact ⟨Iff.rfl, Iff.rfl⟩


/-- Stylized pad with demand 10, stock 8 and unconstrained reuse 2. -/
private def site (water waste : ℚ) : Pad ℚ :=
  ⟨10, 8, water, waste, 8, 3, 2, 1, 1⟩

private def priceFloor (p : Pad ℚ) : ℚ := (54 + cost p (reuse p)) / 10

-- With fixed cost 54, output 10 and outside payoff zero, each cap alone has zero relief value.
-- Joint relaxation lowers the gas threshold.
example : priceFloor (site 6 4) = 10 ∧ priceFloor (site 8 4) = 10 ∧
    priceFloor (site 6 6) = 10 ∧ priceFloor (site 8 6) = 48 / 5 := by
  decide +kernel

end MathEconLib.Examples.ProducedWater
