/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reversed demand after a price cut

When the same two quantities remain available at both prices, the price cut times
the quantity drop bounds the combined optimality errors from below. With exact
choices this orders every pair of maximizers. A finite menu attains the error bound.
The EnergyLib application is checked separately in research/storage-bids.
Prepared with OpenAI Codex.
-/

public section

namespace StorageOrder

/-- A reversed response requires at least the price cut times the quantity drop
in combined error. Only the two crossed comparisons are needed. -/
theorem reversal_bound {R : ℝ → ℝ} {p b x y ε δ : ℝ}
    (old : R y - y * p ≤ R x - x * p + ε)
    (new : R x - x * b ≤ R y - y * b + δ) :
    (p - b) * (x - y) ≤ ε + δ := by
  linarith

/-- On the menu {0, 10}, revenue 3 per unit and prices 4 then 2, choosing
10 then 0 loses 10 each time. Both inequalities and the bound are tight. -/
theorem reversal_tight :
    (0 : ℝ) * 3 - 0 * 4 = 10 * 3 - 10 * 4 + 10 ∧
    (10 : ℝ) * 3 - 10 * 2 = 0 * 3 - 0 * 2 + 10 ∧
    ((4 : ℝ) - 2) * (10 - 0) = 10 + 10 := by
  norm_num

/-- Strict price cuts order every pair, even with arbitrary fixed net revenue. -/
theorem pair_order {S : Set ℝ} {R : ℝ → ℝ} {p b x y : ℝ}
    (cut : b < p) (hx : x ∈ S) (hy : y ∈ S)
    (old : IsMaxOn (fun t => R t - t * p) S x)
    (new : IsMaxOn (fun t => R t - t * b) S y) : x ≤ y := by
  by_contra! h
  have ho : R y - y * p ≤ R x - x * p := old hy
  have hn : R x - x * b ≤ R y - y * b := new hx
  have bound := reversal_bound (R := R) (p := p) (b := b) (x := x) (y := y)
    (ε := 0) (δ := 0) (by simpa using ho) (by simpa using hn)
  exact (mul_pos (sub_pos.mpr cut) (sub_pos.mpr h)).not_ge (by simpa using bound)

end StorageOrder
