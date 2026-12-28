/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
module
public import MathEconLib.ForMathlib.Order.StrongSetOrder
public import EnergyLib.Storage.Bids

/-! A fixed menu of quantities and a strict unit price cut order even tied optimizers.
No convexity, continuity or uniqueness is needed. -/
public section
namespace StorageOrder
open EnergyLib.Foundations.Planning

/-- A reversed response requires at least the price cut times the quantity drop
in combined error. Only the two crossed comparisons are needed. -/
theorem reversal_bound {R : ℝ → ℝ} {p b x y ε δ : ℝ}
    (old : R y - y*p ≤ R x - x*p + ε)
    (new : R x - x*b ≤ R y - y*b + δ) :
    (p - b) * (x - y) ≤ ε + δ := by
  linarith

/-- On the menu {0, 10}, revenue 3 per unit and prices 4 then 2, choosing
10 then 0 loses 10 each time. Both inequalities and the bound are tight. -/
theorem reversal_tight :
    (0 : ℝ)*3 - 0*4 = 10*3 - 10*4 + 10 ∧
    (10 : ℝ)*3 - 10*2 = 0*3 - 0*2 + 10 ∧
    ((4 : ℝ) - 2) * (10 - 0) = 10 + 10 := by
  norm_num

/-- Strict price cuts order every pair, even with arbitrary fixed net revenue. -/
theorem pair_order {S : Set ℝ} {R : ℝ → ℝ} {p b x y : ℝ}
    (cut : b < p) (hx : x ∈ S) (hy : y ∈ S)
    (old : IsMaxOn (fun t => R t - t*p) S x)
    (new : IsMaxOn (fun t => R t - t*b) S y) : x ≤ y := by
  by_contra! h
  have ho : R y - y*p ≤ R x - x*p := old hy
  have hn : R x - x*b ≤ R y - y*b := new hx
  have bound := reversal_bound (R := R) (p := p) (b := b) (x := x) (y := y)
    (ε := 0) (δ := 0) (by simpa using ho) (by simpa using hn)
  exact (mul_pos (sub_pos.mpr cut) (sub_pos.mpr h)).not_ge (by simpa using bound)

/-- EnergyLib's gross margin as a worked strong-set comparison on any fixed menu. -/
theorem storage_order (S : Set ℝ) (s r : ℝ) {p b : ℝ} (cut : b ≤ p) :
    StrongSetLE {x ∈ S | IsMaxOn (fun t => storageArbitrageMargin t p s r) S x}
      {y ∈ S | IsMaxOn (fun t => storageArbitrageMargin t b s r) S y} := by
  rintro x ⟨hx, ho⟩ y ⟨hy, hn⟩
  rcases lt_or_eq_of_le cut with h | rfl
  · simp only [storageArbitrageMargin, mul_sub] at ho hn
    have hxy := pair_order (R := fun t => t * (s*r)) h hx hy ho hn
    rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact ⟨⟨hx, by simpa only [storageArbitrageMargin, mul_sub] using ho⟩,
      ⟨hy, by simpa only [storageArbitrageMargin, mul_sub] using hn⟩⟩
  · rcases le_total x y with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
      exact ⟨⟨hx, ho⟩, ⟨hy, hn⟩⟩
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h]
      exact ⟨⟨hy, hn⟩, ⟨hx, ho⟩⟩
end StorageOrder
