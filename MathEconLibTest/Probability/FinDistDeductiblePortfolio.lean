/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.DeductiblePortfolio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sharp shared-budget endpoint regressions -/

@[expose] public section

open BigOperators

namespace MathEconLibTest.BudgetedEndpoint

private theorem square_convex :
    ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have he : s * x ^ 2 + t * y ^ 2 - (s * x + t * y) ^ 2 =
      s * t * (x - y) ^ 2 := by
    have h : t = 1 - s := by linarith
    rw [h]
    ring
  have hn := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))
  linarith only [he, hn]

private theorem square_monotone :
    MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Icc 0 1) := by
  intro a ha b hb hab
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.1 hb.1)]

/-- Two quadratic responses, each capped at one, and one unit of shared width:
the least universal loss bound is exactly three halves. -/
theorem quadratic_budget_exact {W : ℝ} :
    (∀ a b : Fin 2 → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
      (∑ i, (b i - a i)) ≤ 1 → (∑ i, (b i ^ 2 - a i ^ 2)) ≤ W) ↔ 3 / 2 ≤ W := by
  have h := MathEconLib.budgeted_endpoint_increment_iff
    (ι := Fin 2) (F := fun _ x ↦ x ^ 2) (G := fun _ ↦ 1)
    (w := fun _ ↦ 1) (c := fun _ ↦ 1) (D := 1) (W := W)
    (fun _ ↦ square_convex) (fun _ ↦ square_monotone) (fun _ ↦ zero_le_one)
  simp only [one_mul] at h
  rw [h]
  constructor
  · intro hW
    have hhalf := hW (fun _ ↦ 1 / 2)
      (by intro i; constructor <;> norm_num) (by norm_num [Fin.sum_univ_two])
    norm_num [Fin.sum_univ_two] at hhalf
    linarith only [hhalf]
  · intro hW δ _ hbudget
    simp only [Fin.sum_univ_two] at hbudget ⊢
    nlinarith only [hW, hbudget, sq_nonneg (δ 0 - 1 / 2), sq_nonneg (δ 1 - 1 / 2)]

/-- Concentrating the width in just one of the two quadratic responses yields
only one, below the equal allocation's three halves. -/
theorem quadratic_concentrated_strict :
    (1 : ℝ) ^ 2 - 0 ^ 2 + (1 ^ 2 - 1 ^ 2) <
      (1 ^ 2 - (1 / 2) ^ 2) + (1 ^ 2 - (1 / 2) ^ 2) := by norm_num

/-- A negative benefit weight invalidates replacement by the rightmost pair,
even for a monotone convex response and an unchanged width. -/
theorem negative_weight_control :
    -(1 / 2 : ℝ) ^ 2 > -(1 ^ 2 - (1 / 2) ^ 2 : ℝ) := by norm_num

end MathEconLibTest.BudgetedEndpoint
