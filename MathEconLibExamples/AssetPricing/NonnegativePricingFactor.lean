/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PricingFactorVariance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact nonnegative pricing-factor frontier for one market claim

For a finite prior, a normalized nonnegative factor matching a specified
market price exists exactly when the price lies between supported market
payoffs. An attained least-variance factor has the form
`max 0 (a + b * M w)`. A scalar intermediate-value argument constructs
its coefficients, including boundary prices, tied payoffs and null states.
The exact optimality certificate retains a nonnegative contact term at
the zero-density states.

This is the one-market case of the positive-factor mean-variance frontier
studied by Hansen and Jagannathan (1991), DOI 10.1086/261749. The price is
supplied, and can in particular be the endogenous price from #1690. No
claim is made about general multi-asset market feasibility.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)

/-- A nonnegative normalized factor matches the supplied gross market price.
Nonnegativity is only economically meaningful on prior support. -/
def NonnegativePricingFactor (M : Ω → ℝ) (p : ℝ) (z : Ω → ℝ) : Prop :=
  (∀ w, 0 < π.pmf w → 0 ≤ z w) ∧ π.expect z = 1 ∧
    π.expect (fun w => z w * M w) = p

/-- An affine function clipped at zero, without imposing a positive slope. -/
def clippedFactor (M : Ω → ℝ) (a b : ℝ) (w : Ω) : ℝ := max 0 (a + b * M w)

private def rawFactor (M : Ω → ℝ) (p t : ℝ) (w : Ω) : ℝ :=
  max 0 (1 + t * (M w - p))

private def centeredMoment (M : Ω → ℝ) (p t : ℝ) : ℝ :=
  ∑ w, π.pmf w * (M w - p) * rawFactor M p t w

private theorem centeredMoment_continuous (M : Ω → ℝ) (p : ℝ) :
    Continuous (centeredMoment π M p) := by
  unfold centeredMoment rawFactor
  exact continuous_finsetSum _ fun w _ =>
    continuous_const.mul (continuous_const.max
      (continuous_const.add (continuous_id.mul continuous_const)))

/-- If a nonnegative pricing factor exists, the market price lies between
two supported market payoffs. Both endpoints are allowed. -/
theorem supported_bracket_of_factor {M : Ω → ℝ} {p : ℝ} {z : Ω → ℝ}
    (hz : NonnegativePricingFactor π M p z) :
    ∃ l h : Ω, 0 < π.pmf l ∧ 0 < π.pmf h ∧ M l ≤ p ∧ p ≤ M h := by
  obtain ⟨hn, hz1, hp⟩ := hz
  let ν : FinDist Ω := ⟨fun w => π.pmf w * z w, fun w => by
    change 0 ≤ π.pmf w * z w
    by_cases h : 0 < π.pmf w
    · exact mul_nonneg (π.nonneg w) (hn w h)
    · rw [le_antisymm (le_of_not_gt h) (π.nonneg w), zero_mul],
    by simpa only [FinDist.expect_eq_sum, smul_eq_mul] using hz1⟩
  have hν : ν.expect M = p := by
    rw [FinDist.expect_eq_sum]
    simp only [ν, FinDist.pmf, smul_eq_mul, mul_assoc]
    simpa only [FinDist.expect_eq_sum, smul_eq_mul] using hp
  have hνsupport (w : Ω) (hw : w ∈ ν.support) : w ∈ π.support := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra! hn
    have he : π.pmf w = 0 := le_antisymm hn (π.nonneg w)
    have he' : 0 < π.pmf w * z w := (Finset.mem_filter.mp hw).2
    rw [he, zero_mul] at he'
    exact (lt_irrefl _ he')
  obtain ⟨w, hw⟩ := π.exists_pmf_pos
  have hne : π.support.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image π.support M hne
  obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image π.support M hne
  have hlow := ν.expect_mono_of_support (fun _ => M l) M
    (fun w hw => hmin w (hνsupport w hw))
  have hhigh := ν.expect_mono_of_support M (fun _ => M h)
    (fun w hw => hmax w (hνsupport w hw))
  rw [ν.expect_const, hν] at hlow hhigh
  exact ⟨l, h, (Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hh).2, hlow, hhigh⟩

private theorem centeredMoment_bracket (M : Ω → ℝ) (p : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ centeredMoment π M p (-L) ≤ 0 ∧
      0 ≤ centeredMoment π M p L := by
  let L := ∑ w, (|M w - p|)⁻¹
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (abs_nonneg _)
  have hbound (w : Ω) (hw : M w - p ≠ 0) : 1 ≤ L * |M w - p| := by
    have h := Finset.single_le_sum (f := fun w => (|M w - p|)⁻¹)
      (fun i _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ w)
    have hs := mul_le_mul_of_nonneg_right h (abs_nonneg (M w - p))
    rw [inv_mul_cancel₀ (abs_ne_zero.mpr hw)] at hs
    exact hs
  refine ⟨L, hL, ?_, ?_⟩
  · unfold centeredMoment
    apply Finset.sum_nonpos
    intro w _
    by_cases hw : M w - p ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (π.nonneg w) hw)
        (le_max_left _ _)
    · have h := hbound w (ne_of_gt (lt_of_not_ge hw))
      rw [abs_of_pos (lt_of_not_ge hw)] at h
      rw [rawFactor, max_eq_left (by nlinarith only [h] : 1 + -L * (M w - p) ≤ 0),
        mul_zero]
  · unfold centeredMoment
    apply Finset.sum_nonneg
    intro w _
    by_cases hw : 0 ≤ M w - p
    · exact mul_nonneg (mul_nonneg (π.nonneg w) hw) (le_max_left _ _)
    · have h := hbound w (ne_of_lt (lt_of_not_ge hw))
      rw [abs_of_neg (lt_of_not_ge hw)] at h
      rw [rawFactor, max_eq_left (by nlinarith only [h] : 1 + L * (M w - p) ≤ 0),
        mul_zero]

/-- A supported price bracket constructs a clipped affine pricing factor.
The normalizing mass is positive even for endpoint prices or a constant market. -/
theorem exists_clippedFactor_of_bracket (M : Ω → ℝ) (p : ℝ)
    (h : ∃ l u : Ω, 0 < π.pmf l ∧ 0 < π.pmf u ∧ M l ≤ p ∧ p ≤ M u) :
    ∃ a b, NonnegativePricingFactor π M p (clippedFactor M a b) := by
  obtain ⟨l, u, hl, hu, hlow, hhigh⟩ := h
  obtain ⟨L, hL, hlo, hhi⟩ := centeredMoment_bracket π M p
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show -L ≤ L by linarith)
    (centeredMoment_continuous π M p).continuousOn ⟨hlo, hhi⟩
  let q := π.expect (rawFactor M p t)
  have hq : 0 < q := by
    unfold q
    rw [FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    apply Finset.sum_pos' (fun w _ => mul_nonneg (π.nonneg w) (le_max_left _ _))
    by_cases ht₀ : 0 ≤ t
    · have hraw : 0 < rawFactor M p t u := by
        unfold rawFactor
        have := mul_nonneg ht₀ (sub_nonneg.mpr hhigh)
        exact (show 0 < 1 + t * (M u - p) by linarith).trans_le (le_max_right _ _)
      exact ⟨u, Finset.mem_univ _, mul_pos hu hraw⟩
    · have hraw : 0 < rawFactor M p t l := by
        unfold rawFactor
        have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ht₀) (sub_nonpos.mpr hlow)
        exact (show 0 < 1 + t * (M l - p) by linarith).trans_le (le_max_right _ _)
      exact ⟨l, Finset.mem_univ _, mul_pos hl hraw⟩
  have hmoment : π.expect (fun w => rawFactor M p t w * M w) = p * q := by
    have he : π.expect (fun w => rawFactor M p t w * (M w - p)) = 0 := by
      rw [FinDist.expect_eq_sum]
      simp only [smul_eq_mul]
      rw [← ht]
      unfold centeredMoment
      exact Finset.sum_congr rfl fun w _ => by ring
    have he' : (fun w => rawFactor M p t w * (M w - p)) =
        fun w => rawFactor M p t w * M w - (p • rawFactor M p t) w := by
      funext w
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [he', π.expect_sub, π.expect_smul, smul_eq_mul] at he
    exact sub_eq_zero.mp he
  let a := (1 - t * p) / q
  let b := t / q
  have hclip : clippedFactor M a b = q⁻¹ • rawFactor M p t := by
    funext w
    have hlin : a + b * M w = (1 + t * (M w - p)) / q := by
      dsimp [a, b]
      ring
    unfold clippedFactor rawFactor
    rw [hlin, Pi.smul_apply, smul_eq_mul]
    by_cases hraw : 0 ≤ 1 + t * (M w - p)
    · rw [max_eq_right hraw, max_eq_right (div_nonneg hraw hq.le), div_eq_mul_inv, mul_comm]
    · have hnp := le_of_not_ge hraw
      rw [max_eq_left hnp, max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp hq.le), mul_zero]
  refine ⟨a, b, fun w _ => le_max_left _ _, ?_, ?_⟩
  · rw [hclip, π.expect_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hq.ne'
  · have he : (fun w => clippedFactor M a b w * M w) =
        q⁻¹ • (fun w => rawFactor M p t w * M w) := by
      funext w
      rw [hclip]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [he, π.expect_smul, smul_eq_mul, hmoment]
    field_simp

/-- The exact feasible price region for nonnegative factors, without
assuming distinct payoffs or full prior support. -/
theorem nonnegativePricingFactor_exists_iff (M : Ω → ℝ) (p : ℝ) :
    (∃ z, NonnegativePricingFactor π M p z) ↔
      ∃ l u : Ω, 0 < π.pmf l ∧ 0 < π.pmf u ∧ M l ≤ p ∧ p ≤ M u := by
  constructor
  · rintro ⟨z, hz⟩
    exact supported_bracket_of_factor π hz
  · intro h
    obtain ⟨a, b, hm⟩ := exists_clippedFactor_of_bracket π M p h
    exact ⟨_, hm⟩

/-- Exact finite loss identity for a clipped affine matching factor and
any other normalized factor matching the same market price. -/
theorem clippedFactor_variance_gap (M : Ω → ℝ) (p a b : ℝ) (z : Ω → ℝ)
    (hm : NonnegativePricingFactor π M p (clippedFactor M a b))
    (hz : NonnegativePricingFactor π M p z) :
    cov π z z - cov π (clippedFactor M a b) (clippedFactor M a b) =
      π.expect (fun w => (z w - clippedFactor M a b w) ^ 2) +
        2 * π.expect (fun w =>
          (clippedFactor M a b w - (a + b * M w)) * (z w - clippedFactor M a b w)) := by
  let m := clippedFactor M a b
  let r := z - m
  have hr : π.expect r = 0 := by
    change π.expect (fun w => z w - m w) = 0
    rw [π.expect_sub, hz.2.1, hm.2.1, sub_self]
  have hrM : π.expect (fun w => r w * M w) = 0 := by
    have he : (fun w => r w * M w) = fun w => z w * M w - m w * M w := by
      funext w
      simp [r, sub_mul]
    rw [he, π.expect_sub, hz.2.2, hm.2.2, sub_self]
  have hzero : π.expect (fun w => (a + b * M w - 1) * r w) = 0 := by
    have he : (fun w => (a + b * M w - 1) * r w) =
        (a - 1) • r + b • (fun w => r w * M w) := by
      funext w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, π.expect_add, π.expect_smul, π.expect_smul, hr, hrM, smul_zero, smul_zero, add_zero]
  have hsq : (fun w => (z w - 1) ^ 2) =
      (fun w => (m w - 1) ^ 2) + (fun w => (r w) ^ 2) +
        (2 : ℝ) • (fun w => (m w - (a + b * M w)) * r w) +
        (2 : ℝ) • (fun w => (a + b * M w - 1) * r w) := by
    funext w
    simp only [r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [variance_eq, hz.2.1, variance_eq, hm.2.1, hsq, π.expect_add, π.expect_add,
    π.expect_add, π.expect_smul, π.expect_smul, hzero, smul_zero, add_zero, smul_eq_mul]
  change π.expect (fun w => (m w - 1) ^ 2) + π.expect (fun w => (r w) ^ 2) +
    2 * π.expect (fun w => (m w - (a + b * M w)) * r w) -
    π.expect (fun w => (m w - 1) ^ 2) =
      π.expect (fun w => (r w) ^ 2) +
        2 * π.expect (fun w => (m w - (a + b * M w)) * r w)
  ring

/-- Every nonnegative matching factor's variance loss dominates its
expected squared distance from the clipped factor. -/
theorem clippedFactor_square_le_gap (M : Ω → ℝ) (p a b : ℝ) (z : Ω → ℝ)
    (hm : NonnegativePricingFactor π M p (clippedFactor M a b))
    (hz : NonnegativePricingFactor π M p z) :
    π.expect (fun w => (z w - clippedFactor M a b w) ^ 2) ≤
      cov π z z - cov π (clippedFactor M a b) (clippedFactor M a b) := by
  rw [clippedFactor_variance_gap π M p a b z hm hz]
  have h := π.expect_mono_of_support (fun _ => (0 : ℝ))
    (fun w => (clippedFactor M a b w - (a + b * M w)) *
      (z w - clippedFactor M a b w)) (fun w hw => by
        have hn := hz.1 w (Finset.mem_filter.mp hw).2
        change 0 ≤ (max 0 (a + b * M w) - (a + b * M w)) *
          (z w - max 0 (a + b * M w))
        by_cases hlin : 0 ≤ a + b * M w
        · rw [max_eq_right hlin, sub_self, zero_mul]
        · rw [max_eq_left (le_of_not_ge hlin), sub_zero]
          exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hlin)) hn)
  rw [π.expect_const] at h
  linarith

/-- A clipped affine matching factor attains the least nonnegative variance. -/
theorem clippedFactor_isLeast (M : Ω → ℝ) (p a b : ℝ)
    (hm : NonnegativePricingFactor π M p (clippedFactor M a b)) :
    IsLeast {v : ℝ | ∃ z, NonnegativePricingFactor π M p z ∧ v = cov π z z}
      (cov π (clippedFactor M a b) (clippedFactor M a b)) := by
  refine ⟨⟨_, hm, rfl⟩, ?_⟩
  rintro v ⟨z, hz, rfl⟩
  have h := clippedFactor_square_le_gap π M p a b z hm hz
  have hnn := π.expect_nonneg (fun w => (z w - clippedFactor M a b w) ^ 2)
    (fun _ => sq_nonneg _)
  linarith

/-- Every attaining factor agrees with the clipped factor on positive-mass
states. Values on null states remain unconstrained. -/
theorem clippedFactor_unique_on_support (M : Ω → ℝ) (p a b : ℝ) (z : Ω → ℝ)
    (hm : NonnegativePricingFactor π M p (clippedFactor M a b))
    (hz : NonnegativePricingFactor π M p z)
    (he : cov π z z = cov π (clippedFactor M a b) (clippedFactor M a b)) :
    ∀ w, 0 < π.pmf w → z w = clippedFactor M a b w := by
  have h := clippedFactor_square_le_gap π M p a b z hm hz
  rw [he, sub_self] at h
  have hzero := le_antisymm h (π.expect_nonneg _ (fun _ => sq_nonneg _))
  rw [π.expect_eq_sum] at hzero
  simp only [smul_eq_mul] at hzero
  intro w hw
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (π.nonneg i) (sq_nonneg _))).mp hzero w (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hterm).resolve_left hw.ne'))

/-- At every feasible price the exact minimum is attained. -/
theorem exists_nonnegativePricingFactor_minimum (M : Ω → ℝ) (p : ℝ)
    (h : ∃ z, NonnegativePricingFactor π M p z) :
    ∃ a b, NonnegativePricingFactor π M p (clippedFactor M a b) ∧
      IsLeast {v : ℝ | ∃ z, NonnegativePricingFactor π M p z ∧ v = cov π z z}
        (cov π (clippedFactor M a b) (clippedFactor M a b)) := by
  obtain ⟨a, b, hm⟩ := exists_clippedFactor_of_bracket π M p
    ((nonnegativePricingFactor_exists_iff π M p).mp h)
  exact ⟨a, b, hm, clippedFactor_isLeast π M p a b hm⟩

/-- Specialization to the gross market price derived by mean-variance
clearing. A nonnegative minimum exists exactly at supported feasible prices. -/
theorem endogenous_nonnegative_minimum_iff (T : ℝ) (M : Ω → ℝ) :
    (∃ a b, NonnegativePricingFactor π M (equilibriumPrice π T M M) (clippedFactor M a b) ∧
      IsLeast {v : ℝ | ∃ z, NonnegativePricingFactor π M (equilibriumPrice π T M M) z ∧
        v = cov π z z} (cov π (clippedFactor M a b) (clippedFactor M a b))) ↔
      ∃ l u : Ω, 0 < π.pmf l ∧ 0 < π.pmf u ∧
        M l ≤ equilibriumPrice π T M M ∧ equilibriumPrice π T M M ≤ M u := by
  constructor
  · rintro ⟨a, b, hm, _⟩
    exact supported_bracket_of_factor π hm
  · intro h
    exact exists_nonnegativePricingFactor_minimum π M _
      ((nonnegativePricingFactor_exists_iff π M _).mpr h)

end MathEconLibExamples.PortfolioAllocation
