/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Competition.CongestionPricing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniqueness and sharper congestion overpricing estimates

At full marginal pricing, an exact fixed-quote comparison with another equally
good allocation forces equal loads on every strictly positive-slope resource.
For excessive prices, completing the square in the current load (instead of
the alternative load) yields a stronger uniform bound, attained by two queues.

The square completion and attaining family were suggested by `scduko` in
[MathEconLib #1559](https://github.com/matheconlib/matheconlib/pull/1559#issuecomment-8152351600).
-/

@[expose] public section

namespace MathEconLib.Competition.CongestionPricing

open Finset

variable {E : Type*} [Fintype E] (a b x y : E → ℝ)

/-- Equal-cost loads satisfying the exact marginal-quote comparison agree on
every resource with strictly increasing latency. -/
theorem full_price_load_unique (ha : ∀ e, 0 ≤ a e)
    (h : ∑ e, x e * quote a b (fun _ ↦ 1) x e ≤
      ∑ e, y e * quote a b (fun _ ↦ 1) x e)
    (hc : cost a b y ≤ cost a b x) (e : E) (he : 0 < a e) : x e = y e := by
  have hraw : (∑ i, a i * (y i - x i) ^ 2) ≤ 0 := by
    have hh : ∑ i, a i * (y i - (1 + (1 : ℝ)) * x i / 2) ^ 2 =
        ∑ i, a i * (y i - x i) ^ 2 := by
      apply sum_congr rfl
      intro i _
      ring
    -- The square-completion identity has zero underpricing term.
    have hh' := gap_eq a b (fun _ ↦ 1) x y
    simp only [sub_self, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sum_const_zero, add_zero] at hh'
    rw [hh] at hh'
    linarith only [hh', h, hc]
  have hnon : ∀ i, 0 ≤ a i * (y i - x i) ^ 2 :=
    fun i ↦ mul_nonneg (ha i) (sq_nonneg _)
  have hz : ∑ i, a i * (y i - x i) ^ 2 = 0 :=
    le_antisymm hraw (sum_nonneg fun i _ ↦ hnon i)
  have hze := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hnon i).mp hz e (mem_univ e)
  rcases mul_eq_zero.mp hze with hzero | hzero
  · exact (he.ne' hzero).elim
  · have hz' : y e - x e = 0 := by
      rw [pow_two] at hzero
      exact (mul_eq_zero.mp hzero).elim id id
    linarith

/-- The optimal uniform overpricing coefficient for a scalar fraction. -/
noncomputable def overpriceFactor (t : ℝ) : ℝ := (1 + t) ^ 2 / (4 * t)

theorem one_le_overpriceFactor {t : ℝ} (ht : 0 < t) : 1 ≤ overpriceFactor t := by
  rw [overpriceFactor, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (t - 1)]

theorem overpriceFactor_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    overpriceFactor s ≤ overpriceFactor t := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := hs'.trans_le hst
  have hst' : 0 ≤ (t - s) * (s * t - 1) := by
    have h : 1 ≤ s * t := calc
      1 ≤ t := hs.trans hst
      _ = 1 * t := by ring
      _ ≤ s * t := mul_le_mul_of_nonneg_right hs ht'.le
    exact mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)
  unfold overpriceFactor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hst']

/-- Completing the square in the current load gives an exact identity for
strictly positive resource-specific pricing fractions. -/
theorem overprice_gap_eq (θ : E → ℝ) (hθ : ∀ e, 0 < θ e) :
    ∑ e, overpriceFactor (θ e) * (a e * y e ^ 2 + b e * y e) +
      ((∑ e, x e * quote a b θ x e) - ∑ e, y e * quote a b θ x e) =
      cost a b x +
        ∑ e, (θ e * a e * (x e - (1 + θ e) * y e / (2 * θ e)) ^ 2) +
        ∑ e, (overpriceFactor (θ e) - 1) * b e * y e := by
  unfold cost quote
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold overpriceFactor
  field_simp [(hθ e).ne']
  ring

/-- Uniformly excessive prices, possibly heterogeneous across resources, satisfy
the sharp bound with additive comparison error outside the coefficient. -/
theorem overprice_bound (θ : E → ℝ) {T ε : ℝ}
    (hθ : ∀ e, 1 ≤ θ e) (hT : ∀ e, θ e ≤ T)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hy : ∀ e, 0 ≤ y e)
    (h : ∑ e, x e * quote a b θ x e ≤ (∑ e, y e * quote a b θ x e) + ε) :
    cost a b x ≤ overpriceFactor T * cost a b y + ε := by
  have hθ' : ∀ e, 0 < θ e := fun e ↦ by linarith [hθ e]
  have hs : 0 ≤ ∑ e, θ e * a e * (x e - (1 + θ e) * y e / (2 * θ e)) ^ 2 :=
    sum_nonneg fun e _ ↦ mul_nonneg (mul_nonneg (hθ' e).le (ha e)) (sq_nonneg _)
  have hb' : 0 ≤ ∑ e, (overpriceFactor (θ e) - 1) * b e * y e :=
    sum_nonneg fun e _ ↦ mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (one_le_overpriceFactor (hθ' e))) (hb e)) (hy e)
  have hp : ∑ e, overpriceFactor (θ e) * (a e * y e ^ 2 + b e * y e) ≤
      overpriceFactor T * cost a b y := by
    rw [cost, mul_sum]
    apply sum_le_sum
    intro e _
    rw [show y e * (b e + a e * y e) = a e * y e ^ 2 + b e * y e by ring]
    exact mul_le_mul_of_nonneg_right (overpriceFactor_mono (hθ e) (hT e))
      (add_nonneg (mul_nonneg (ha e) (sq_nonneg _)) (mul_nonneg (hb e) (hy e)))
  linarith only [overprice_gap_eq a b x y θ hθ', h, hs, hb', hp]


/-- The coefficient is attained for every uniform fraction at least one.
The first queue has latency equal to load and the second constant latency
twice the coefficient. The physical optimum sends all work to the first queue. -/
theorem overprice_two_queue_sharp (t : ℝ) (ht : 1 ≤ t) :
    let a : Bool → ℝ := fun i ↦ if i then 1 else 0
    let b : Bool → ℝ := fun i ↦ if i then 0 else 2 * overpriceFactor t
    let x : Bool → ℝ := fun i ↦ if i then (1 + t) / (2 * t) else 1 - (1 + t) / (2 * t)
    let y : Bool → ℝ := fun i ↦ if i then 1 else 0
    let q := quote a b (fun _ ↦ t) x
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ cost a b y = 1 ∧
      cost a b x = overpriceFactor t * cost a b y ∧
      ∀ z : Bool → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i) = 1 →
        (∑ i, x i * q i) = (∑ i, z i * q i) ∧ cost a b y ≤ cost a b z := by
  intro a b x y q
  have ht' : 0 < t := by linarith
  have hm : (1 + t) / (2 * t) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · simpa [x] using sub_nonneg.mpr hm
    · change 0 ≤ (1 + t) / (2 * t)
      positivity
  · simp [x]
  · simp [cost, y, a, b]
  · simp [cost, x, y, a, b, overpriceFactor]
    field_simp [ht'.ne']; ring
  · intro z hzn hz
    simp at hz
    have he : z false = 1 - z true := by linarith
    constructor
    · simp [q, quote, x, a, b, overpriceFactor, he]
      field_simp [ht'.ne']; ring
    · simp [cost, a, b, y, he]
      have hr := one_le_overpriceFactor ht'
      have hz' : z true ≤ 1 := by linarith [hzn false]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz')
        (show 0 ≤ 2 * overpriceFactor t - 1 - z true by linarith)]

end MathEconLib.Competition.CongestionPricing
