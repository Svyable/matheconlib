/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PolygonMomentsGeometry
import Mathlib.Tactic.NormNum

/-! # Moment-only covariance ambiguity on finite laws

The reachable standard deviation interval is attained with one uniform
four-state experiment for every finite collection of means and standard
deviations. The result is not a fixed-marginal joint mixability theorem.
The covariance used below is the existing merged finite payoff covariance
from PortfolioAllocation.
-/

@[expose] public noncomputable section

open BigOperators Finset WithLp
open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

namespace MathEconLibExamples.PolygonMoments

variable {I : Type*} [Fintype I]

/-- Maximum length, including zero so an empty portfolio has a defined radius. -/
def largest (ℓ : I → ℝ) : ℝ :=
  (insert 0 (univ.image ℓ)).max' (by simp)

/-- Lower radius of the chain with the given nonnegative lengths. -/
def lower (ℓ : I → ℝ) : ℝ := max 0 (2*largest ℓ - ∑ i, ℓ i)

private theorem le_largest (ℓ : I → ℝ) (i : I) : ℓ i ≤ largest ℓ := by
  unfold largest
  exact Finset.le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

private theorem largest_le (ℓ : I → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ℓ i ≤ b) : largest ℓ ≤ b := by
  unfold largest
  apply Finset.max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact hb
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h i

/-- The exact scalar band is equivalent to all constituent triangle constraints. -/
theorem band_iff (ℓ : I → ℝ) (hn : ∀ i, 0 ≤ ℓ i) (t : ℝ) :
    lower ℓ ≤ t ∧ t ≤ (∑ i, ℓ i) ↔
      0 ≤ t ∧ t ≤ (∑ i, ℓ i) ∧ ∀ i, 2*ℓ i-(∑ j, ℓ j) ≤ t := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₁' := (max_le_iff.mp h₁)
    refine ⟨h₁'.1,h₂,fun i ↦ ?_⟩
    linarith only [h₁'.2,le_largest ℓ i]
  · rintro ⟨ht,hu,hl⟩
    have hs : 0 ≤ ∑ i, ℓ i := Finset.sum_nonneg fun i _ ↦ hn i
    have hM := largest_le ℓ ((t+∑ i,ℓ i)/2) (by positivity)
      (fun i ↦ by linarith only [hl i])
    exact ⟨max_le ht (by linarith only [hM]),hu⟩

variable {Ω : Type*} [Fintype Ω]

/-- Standard deviation using the native scalar covariance. -/
def sd (p : FinDist Ω) (x : Ω → ℝ) : ℝ := Real.sqrt (cov p x x)

/-- Portfolio payoff with signed exposures. -/
def weightedSum (w : I → ℝ) (x : I → Ω → ℝ) : Ω → ℝ := ∑ i, w i • x i

/-- Embed centered state payoffs into Mathlib's existing Euclidean space,
scaling coordinates by square roots of their probability masses. -/
private def centeredMap (p : FinDist Ω) : (Ω → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun x := WithLp.toLp 2 (fun ω ↦ Real.sqrt (p.pmf ω) * (x ω - p.expect x))
  map_add' x y := by
    ext ω
    change Real.sqrt (p.pmf ω) * ((x+y) ω - p.expect (x+y)) =
      Real.sqrt (p.pmf ω) * (x ω-p.expect x) +
      Real.sqrt (p.pmf ω) * (y ω-p.expect y)
    rw [FinDist.expect_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext ω
    change Real.sqrt (p.pmf ω) * ((c • x) ω - p.expect (c • x)) =
      c * (Real.sqrt (p.pmf ω) * (x ω - p.expect x))
    rw [FinDist.expect_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem centered_norm (p : FinDist Ω) (x : Ω → ℝ) :
    ‖centeredMap p x‖ = sd p x := by
  unfold sd
  rw [← Real.sqrt_sq (norm_nonneg (centeredMap p x)),
    EuclideanSpace.real_norm_sq_eq, variance_eq]
  congr 1
  rw [FinDist.expect_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Real.sqrt (p.pmf i) * (x i-p.expect x))^2 =
    p.pmf i * (x i-p.expect x)^2
  rw [mul_pow, Real.sq_sqrt (p.nonneg i)]

/-- Universal risk band under every finite common law, with arbitrary
correlation, null states and signed weights. -/
theorem weighted_sd_bound (p : FinDist Ω) (w : I → ℝ) (x : I → Ω → ℝ) :
    lower (fun i ↦ |w i|*sd p (x i)) ≤ sd p (weightedSum w x) ∧
      sd p (weightedSum w x) ≤ ∑ i, |w i|*sd p (x i) := by
  let ℓ := fun i ↦ |w i|*sd p (x i)
  let v := fun i ↦ w i • centeredMap p (x i)
  have hℓ (i : I) : 0 ≤ ℓ i := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hv (i : I) : ‖v i‖ = ℓ i := by
    unfold v ℓ
    rw [norm_smul, Real.norm_eq_abs, centered_norm]
  have he : sd p (weightedSum w x) = ‖∑ i,v i‖ := by
    rw [← centered_norm]
    simp only [weightedSum, map_sum, map_smul, v]
  change lower ℓ ≤ sd p (weightedSum w x) ∧ sd p (weightedSum w x) ≤ ∑ i,ℓ i
  rw [he, band_iff ℓ hℓ]
  refine ⟨norm_nonneg _,?_,?_⟩
  · have h := norm_sum_le (univ : Finset I) v
    simpa only [hv] using h
  · intro i
    have h := norm_sum_lower (univ : Finset I) v (mem_univ i)
    simpa only [hv] using h

/-- Four equiprobable sign pairs, used for the moment-only realization. -/
def fourLaw : FinDist (Bool × Bool) := FinDist.uniform

/-- A two-point sign. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Plane-vector realization as a finite payoff. The same two independent
symmetric signs are used for every vector. -/
def realize : ℂ →ₗ[ℝ] (Bool × Bool → ℝ) where
  toFun z s := z.re * sign s.1 + z.im * sign s.2
  map_add' x y := by
    funext s
    simp only [Complex.add_re, Complex.add_im, Pi.add_apply]
    ring
  map_smul' c x := by
    funext s
    simp only [Complex.smul_re, Complex.smul_im, Pi.smul_apply, smul_eq_mul]
    ring

theorem mean_realize (z : ℂ) : fourLaw.expect (realize z) = 0 := by
  unfold fourLaw
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  norm_num [realize, sign, Fintype.sum_bool, Fintype.card_prod]
  ring

theorem second_realize (z : ℂ) :
    fourLaw.expect (fun s ↦ (realize z s)^2) = z.re^2+z.im^2 := by
  unfold fourLaw
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  norm_num [realize, sign, Fintype.sum_bool, Fintype.card_prod]
  ring

theorem mean_shift_realize (m : ℝ) (z : ℂ) :
    fourLaw.expect (fun s ↦ m + realize z s) = m := by
  rw [FinDist.expect_const_add, mean_realize, add_zero]

/-- A shifted plane vector has its Euclidean length as standard deviation;
the shift is an arbitrary prescribed mean. -/
theorem sd_shift_realize (m : ℝ) (z : ℂ) :
    sd fourLaw (fun s ↦ m + realize z s) = ‖z‖ := by
  unfold sd
  rw [variance_eq, mean_shift_realize, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  have he : (fun s ↦ (m + realize z s - m)^2) = fun s ↦ (realize z s)^2 := by
    funext s
    ring
  rw [he, second_realize]

/-- Every point of the exact moment-only band is attained on the same
uniform four-state law, with arbitrary prescribed means. A zero weight
still permits its own prescribed standard deviation. -/
theorem weighted_sd_attained (w σ μ : I → ℝ) (hn : ∀ i, 0 ≤ σ i) (t : ℝ)
    (hb : lower (fun i ↦ |w i|*σ i) ≤ t ∧ t ≤ ∑ i, |w i|*σ i) :
    ∃ x : I → Bool × Bool → ℝ,
      (∀ i, fourLaw.expect (x i) = μ i ∧ sd fourLaw (x i) = σ i) ∧
      sd fourLaw (weightedSum w x) = t := by
  classical
  let ℓ := fun i ↦ |w i|*σ i
  have hℓ (i : I) : 0 ≤ ℓ i := mul_nonneg (abs_nonneg _) (hn i)
  change lower ℓ ≤ t ∧ t ≤ ∑ i,ℓ i at hb
  obtain ⟨ht,hu,hl⟩ := (band_iff ℓ hℓ t).mp hb
  have hu' : ‖(t : ℂ)‖ ≤ ∑ i,ℓ i := by rw [Complex.norm_of_nonneg ht]; exact hu
  have hl' (i : I) (_ : i ∈ (univ : Finset I)) :
      2*ℓ i-(∑ j,ℓ j) ≤ ‖(t : ℂ)‖ := by rw [Complex.norm_of_nonneg ht]; exact hl i
  obtain ⟨v,hv,hvs⟩ := complex_polygon_exists (univ : Finset I) ℓ hℓ (t : ℂ) hu' hl'
  let z := fun i ↦ if w i = 0 then (σ i : ℂ) else v i / (w i : ℂ)
  have hz (i : I) : ‖z i‖ = σ i := by
    unfold z
    split_ifs with h
    · exact Complex.norm_of_nonneg (hn i)
    · rw [norm_div, Complex.norm_real, hv i (mem_univ _)]
      unfold ℓ
      apply (div_eq_iff (abs_ne_zero.mpr h)).2
      ring
  have hwz (i : I) : w i • z i = v i := by
    by_cases h : w i = 0
    · have hv0 : v i = 0 := norm_eq_zero.mp (by
        rw [hv i (mem_univ _)]
        simp [ℓ,h])
      simp [h,hv0]
    · simp only [z, h, ite_false, Complex.real_smul]
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]
  let x := fun i s ↦ μ i + realize (z i) s
  refine ⟨x,fun i ↦ ⟨mean_shift_realize _ _,(sd_shift_realize _ _).trans (hz i)⟩,?_⟩
  have he : (∑ i,w i • realize (z i)) = realize (t : ℂ) := by
    calc
      _ = ∑ i, realize (w i • z i) := by simp only [map_smul]
      _ = ∑ i, realize (v i) := by simp only [hwz]
      _ = _ := by rw [← map_sum,hvs]
  have hsum : weightedSum w x = fun s ↦ (∑ i,w i*μ i) + realize (t : ℂ) s := by
    funext s
    have hp := congrFun he s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hp
    simp only [weightedSum,x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,hp]
  rw [hsum,sd_shift_realize,Complex.norm_of_nonneg ht]

/-- The exact attainable standard deviations under moment-only information.
Even restricting to the four equiprobable sign pairs loses no attainable
weighted-sum standard deviation. -/
theorem weighted_sd_attainable_iff (w σ μ : I → ℝ) (hn : ∀ i, 0 ≤ σ i) (t : ℝ) :
    (∃ x : I → Bool × Bool → ℝ,
      (∀ i, fourLaw.expect (x i) = μ i ∧ sd fourLaw (x i) = σ i) ∧
      sd fourLaw (weightedSum w x) = t) ↔
    lower (fun i ↦ |w i|*σ i) ≤ t ∧ t ≤ ∑ i, |w i|*σ i := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := weighted_sd_bound fourLaw w x
    have hs (i : I) : sd fourLaw (x i) = σ i := (hx i).2
    simpa only [hs] using h
  · exact weighted_sd_attained w σ μ hn t

end MathEconLibExamples.PolygonMoments
