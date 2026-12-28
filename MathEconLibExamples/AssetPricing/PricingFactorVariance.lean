/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.EndogenousStatePrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The minimum-variance endogenous pricing factor

The endogenous affine density from mean–variance clearing is already the
least-variance signed pricing factor compatible with a unit safe price and
the market payoff's price. The exact variance excess of any competing factor
is its expected squared residual. This is a one-market, finite
Hansen–Jagannathan bound, not a characterization of arbitrary traded spaces.

If the endogenous affine factor is negative on a supported state, any
nonnegative factor pricing these two claims pays a strictly positive variance
penalty. The bound on that penalty uses the negative part of the affine
factor, without assuming that a nonnegative matching factor exists.

## References

Lars Peter Hansen and Ravi Jagannathan (1991), *Implications of Security
Market Data for Models of Dynamic Economies*, Journal of Political Economy
99(2), 225–262. <https://doi.org/10.1086/261749>.
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)

/-- The endogenous affine density has the market variance divided by
the square of aggregate risk tolerance. -/
theorem affineDensity_variance (T : ℝ) (M : Ω → ℝ) :
    cov π (affineDensity π T M) (affineDensity π T M) =
      cov π M M / T ^ 2 := by
  rw [variance_eq, affineDensity_mean, variance_eq]
  have he : (fun w => (affineDensity π T M w - 1) ^ 2) =
      T⁻¹ ^ 2 • (fun w => (M w - π.expect M) ^ 2) := by
    funext w
    change (1 - (M w - mean π M) / T - 1) ^ 2 =
      T⁻¹ ^ 2 * (M w - π.expect M) ^ 2
    change (1 - (M w - π.expect M) / T - 1) ^ 2 = _
    rw [div_eq_mul_inv]
    ring
  rw [he, π.expect_smul, smul_eq_mul, div_eq_mul_inv, inv_pow, mul_comm]

/-- Matching the safe and market prices leaves an exact orthogonal residual.
No positive market variance or nonnegative pricing factor is presumed. -/
theorem pricingFactor_variance_decomposition (T : ℝ) (M z : Ω → ℝ)
    (hz : π.expect z = 1)
    (hprice : π.expect (fun w => z w * M w) = equilibriumPrice π T M M) :
    cov π z z = cov π M M / T ^ 2 +
      π.expect (fun w => (z w - affineDensity π T M w) ^ 2) := by
  let m := affineDensity π T M
  let r := z - m
  have hm : π.expect m = 1 := affineDensity_mean π T M
  have hr : π.expect r = 0 := by
    change π.expect (fun w => z w - m w) = 0
    rw [π.expect_sub, hz, hm, sub_self]
  have hprice_m : π.expect (fun w => m w * M w) = equilibriumPrice π T M M :=
    (equilibriumPrice_expect_density π T M M).symm
  have hrM : π.expect (fun w => r w * M w) = 0 := by
    have he : (fun w => r w * M w) =
        (fun w => z w * M w - m w * M w) := by
      funext w
      simp [r, sub_mul]
    rw [he, π.expect_sub, hprice, hprice_m, sub_self]
  have hcent : π.expect (fun w => (m w - 1) * r w) = 0 := by
    have he : (fun w => (m w - 1) * r w) =
        (-T⁻¹) • (fun w => r w * M w - (mean π M • r) w) := by
      funext w
      simp only [m, affineDensity, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [he, π.expect_smul, π.expect_sub, π.expect_smul, hrM, hr, smul_zero, sub_self, smul_zero]
  have hsq : (fun w => (z w - 1) ^ 2) =
      (fun w => (m w - 1) ^ 2) + (fun w => (r w) ^ 2) +
        (2 : ℝ) • (fun w => (m w - 1) * r w) := by
    funext w
    simp only [r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    cov π z z = π.expect (fun w => (z w - 1) ^ 2) := by rw [variance_eq, hz]
    _ = cov π m m + π.expect (fun w => (r w) ^ 2) := by
      rw [hsq, π.expect_add, π.expect_add, π.expect_smul, hcent, smul_zero, add_zero,
        variance_eq π m, hm]
    _ = _ := by
      rw [show m = affineDensity π T M from rfl, affineDensity_variance]
      rfl

/-- The signed affine factor minimizes variance among all normalized
factors pricing the market, including the degenerate constant market. -/
theorem pricingFactor_variance_le (T : ℝ) (M z : Ω → ℝ)
    (hz : π.expect z = 1)
    (hp : π.expect (fun w => z w * M w) = equilibriumPrice π T M M) :
    cov π M M / T ^ 2 ≤ cov π z z := by
  rw [pricingFactor_variance_decomposition π T M z hz hp]
  exact le_add_of_nonneg_right (π.expect_nonneg _ fun _ => sq_nonneg _)

/-- The exact minimum is attained by the endogenous affine factor itself. -/
theorem affineDensity_minimum (T : ℝ) (M : Ω → ℝ) :
    IsLeast {v : ℝ | ∃ z : Ω → ℝ, π.expect z = 1 ∧
      π.expect (fun w => z w * M w) = equilibriumPrice π T M M ∧ v = cov π z z}
      (cov π M M / T ^ 2) := by
  constructor
  · exact ⟨_, affineDensity_mean π T M, (equilibriumPrice_expect_density π T M M).symm,
      (affineDensity_variance π T M).symm⟩
  · rintro v ⟨z, hz, hp, rfl⟩
    exact pricingFactor_variance_le π T M z hz hp

/-- The minimum-variance factor is unique on the positive-mass support.
Null-state values cannot be identified from the variance criterion. -/
theorem pricingFactor_variance_eq_iff (T : ℝ) (M z : Ω → ℝ)
    (hz : π.expect z = 1)
    (hp : π.expect (fun w => z w * M w) = equilibriumPrice π T M M) :
    cov π z z = cov π M M / T ^ 2 ↔
      ∀ w, 0 < π.pmf w → z w = affineDensity π T M w := by
  rw [pricingFactor_variance_decomposition π T M z hz hp, add_eq_left]
  rw [π.expect_eq_sum]
  simp only [smul_eq_mul]
  constructor
  · intro h w hw
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (π.nonneg a) (sq_nonneg _))).mp h w (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hterm).resolve_left hw.ne'))
  · intro h
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : 0 < π.pmf w
    · rw [h w hw, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    · rw [le_antisymm (le_of_not_gt hw) (π.nonneg w), zero_mul]

/-- Every nonnegative matching factor pays at least the squared negative
part of the affine factor. This quantitative penalty does not use a
strictly positive variance assumption. -/
theorem nonnegative_pricingFactor_variance_penalty (T : ℝ) (M z : Ω → ℝ)
    (hz : π.expect z = 1)
    (hp : π.expect (fun w => z w * M w) = equilibriumPrice π T M M)
    (hn : ∀ w, 0 < π.pmf w → 0 ≤ z w) :
    cov π M M / T ^ 2 +
      π.expect (fun w => (max (-affineDensity π T M w) 0) ^ 2) ≤ cov π z z := by
  rw [pricingFactor_variance_decomposition π T M z hz hp]
  apply add_le_add le_rfl
  apply π.expect_mono_of_support
  intro w hw
  have hz₀ := hn w (Finset.mem_filter.mp hw).2
  by_cases hm : affineDensity π T M w ≤ 0
  · rw [max_eq_left (neg_nonneg.mpr hm)]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hm) (by linarith) 2
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hm)), zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

/-- A negative affine density on positive-mass support makes the signed
minimum unattainable by any nonnegative matching factor. -/
theorem nonnegative_pricingFactor_strict_gap (T : ℝ) (M z : Ω → ℝ)
    (hz : π.expect z = 1)
    (hp : π.expect (fun w => z w * M w) = equilibriumPrice π T M M)
    (hn : ∀ w, 0 < π.pmf w → 0 ≤ z w)
    (hneg : ∃ w, 0 < π.pmf w ∧ affineDensity π T M w < 0) :
    cov π M M / T ^ 2 < cov π z z := by
  have hle := pricingFactor_variance_le π T M z hz hp
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨w, hw, hm⟩ := hneg
  have heq := (pricingFactor_variance_eq_iff π T M z hz hp).mp he.symm w hw
  exact (not_lt_of_ge (hn w hw)) (heq ▸ hm)

end MathEconLibExamples.PortfolioAllocation
