/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.BilateralBargaining
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Product-maximizing bilateral transfers

With gross gains measured relative to disagreement, maximize the product of
the two individually rational net gains. The directional transfer interval
comes from `BilateralBargaining.LeftIR`. This is a constrained two-person
Nash product criterion, not a proof of the bargaining axioms or a protocol.

References: Nash (1950), *The Bargaining Problem*, Econometrica 18(2),
155–162, https://doi.org/10.2307/1907266; Coase (1960), *The Problem of
Social Cost*, https://doi.org/10.1086/466560.
-/

@[expose] public section

namespace MathEconLib.Competition.BilateralBargaining

open MathEconLib.Preferences

/-- The product of the individually rational gains in a fixed transfer direction. -/
noncomputable def gainProduct (η x y t : ℝ) : ℝ := (x - t) * (y + η * t)

/-- The vertex of the concave quadratic product, clipped at zero. Feasibility
of a positive-delivery transfer ensures the other interval endpoints do not
bind beyond this clipping. -/
noncomputable def productTransfer (η x y : ℝ) : ℝ := max 0 ((η * x - y) / (2 * η))

/-- Feasibility ensures the clipped vertex lies in the entire Coase interval. -/
theorem productTransfer_feasible {η x y : ℝ} (hη : 0 < η)
    (h : ∃ t, LeftIR η x y t) : LeftIR η x y (productTransfer η x y) := by
  obtain ⟨hx, hy⟩ := (left_exists_iff hη.le).mp h
  apply (left_interval_iff hη).mpr
  unfold productTransfer
  constructor
  · apply max_le (le_max_left _ _)
    apply le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ hη (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hy hη.le]
  · apply max_le hx
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hy]

/-- The clipped vertex gives the same transfer as clipping to both endpoints
of the feasible interval. -/
theorem productTransfer_eq_clip {η x y : ℝ} (hη : 0 < η)
    (h : ∃ t, LeftIR η x y t) :
    productTransfer η x y =
      max (max 0 (-y / η)) (min x ((η * x - y) / (2 * η))) := by
  obtain ⟨hx, hy⟩ := (left_exists_iff hη.le).mp h
  have hvx : (η * x - y) / (2 * η) ≤ x := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hy]
  have hvl : -y / η ≤ (η * x - y) / (2 * η) := by
    rw [div_le_div_iff₀ hη (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hy hη.le]
  rw [productTransfer, min_eq_right hvx, max_assoc, max_eq_right hvl]

/-- Exact quadratic loss from the constrained optimum. -/
theorem gainProduct_gap_eq {η x y : ℝ} (hη : 0 < η) (t : ℝ) :
    gainProduct η x y (productTransfer η x y) - gainProduct η x y t =
      η * ((t - (η * x - y) / (2 * η)) ^ 2 -
        (productTransfer η x y - (η * x - y) / (2 * η)) ^ 2) := by
  unfold gainProduct
  field_simp [hη.ne']
  ring

/-- The loss is at least the curvature times squared distance from the
constrained optimum. Equality holds in the interior vertex case. -/
theorem gainProduct_gap_lower {η x y t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    η * (t - productTransfer η x y) ^ 2 ≤
      gainProduct η x y (productTransfer η x y) - gainProduct η x y t := by
  rw [gainProduct_gap_eq hη]
  unfold productTransfer
  let v := (η * x - y) / (2 * η)
  change η * (t - max 0 v) ^ 2 ≤ η * ((t - v) ^ 2 - (max 0 v - v) ^ 2)
  rcases le_or_gt 0 v with hv | hv
  · rw [max_eq_right hv, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
  · rw [max_eq_left hv.le, sub_zero]
    nlinarith only [mul_nonneg hη.le (mul_nonneg ht (neg_nonneg.mpr hv.le))]

/-- If the direction is feasible, the positive-delivery optimum is attained
and uniquely determined, even when the feasible interval is a singleton. -/
theorem productTransfer_unique {η x y : ℝ} (hη : 0 < η)
    (h : ∃ t, LeftIR η x y t) :
    MathEconLib.Choice.maximizers (Preference.ofUtility (gainProduct η x y))
      {t | LeftIR η x y t} = {productTransfer η x y} := by
  have hh := productTransfer_feasible hη h
  ext t
  rw [MathEconLib.Choice.mem_maximizers_ofUtility, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hm⟩
    have hle : gainProduct η x y (productTransfer η x y) ≤ gainProduct η x y t := hm hh
    have hg := gainProduct_gap_lower (x := x) (y := y) hη ht.1
    have hz : η * (t - productTransfer η x y) ^ 2 ≤ 0 := by linarith only [hle, hg]
    by_contra hn
    exact (not_lt_of_ge hz) (mul_pos hη (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  · rintro rfl
    refine ⟨hh, ?_⟩
    intro u hu
    change gainProduct η x y u ≤ gainProduct η x y (productTransfer η x y)
    have hg := gainProduct_gap_lower (x := x) (y := y) hη hu.1
    nlinarith only [hg, mul_nonneg hη.le (sq_nonneg (u - productTransfer η x y))]

/-- At zero delivery, paying cannot improve the product. Positive recipient
gain gives unique zero transfer; a zero recipient gain leaves all feasible
transfers tied. -/
theorem zero_delivery_product_gap (x y t : ℝ) :
    gainProduct 0 x y 0 - gainProduct 0 x y t = t * y := by
  unfold gainProduct
  ring

/-- The product is positive at an individually rational transfer precisely
when both gains are strictly positive. -/
theorem gainProduct_pos_iff {η x y t : ℝ} (h : LeftIR η x y t) :
    0 < gainProduct η x y t ↔ LeftStrict η x y t := by
  unfold gainProduct LeftStrict
  constructor
  · intro hp
    rcases (mul_pos_iff.mp hp) with hp | hp
    · exact ⟨h.1, hp⟩
    · exact (not_lt_of_ge h.2.1 hp.1).elim
  · rintro ⟨_, hx, hy⟩
    exact mul_pos hx hy

/-- Under frictionless transfers in either direction, the maximum product
equals one quarter of squared total gain. Nonnegative total gain is exactly
the feasibility condition; the product-maximizing transfer direction is
from the higher gross gain toward the lower. -/
theorem frictionless_product_optimum (x y : ℝ) (h : 0 ≤ x + y) :
    IsGreatest
      (gainProduct 1 x y '' {t | LeftIR 1 x y t} ∪
        gainProduct 1 y x '' {t | LeftIR 1 y x t})
      (((x + y) / 2) ^ 2) := by
  constructor
  · rcases le_or_gt y x with hxy | hxy
    · left
      refine ⟨(x - y) / 2, ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      unfold gainProduct
      ring
    · right
      refine ⟨(y - x) / 2, ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      unfold gainProduct
      ring
  · intro p hp
    rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · unfold gainProduct
      nlinarith only [sq_nonneg (x - y - 2 * t)]
    · unfold gainProduct
      nlinarith only [sq_nonneg (y - x - 2 * t)]

end MathEconLib.Competition.BilateralBargaining
