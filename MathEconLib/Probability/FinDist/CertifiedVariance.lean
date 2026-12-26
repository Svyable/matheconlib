/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.PoissonCertificate
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Certified long-run variance from a trial potential

The long-run variance of a finite Markov reward, the variance in the Markov-chain central limit
theorem, is `σ² = longRunVariance μ P v` for a Poisson potential `v`. In practice one computes a
trial potential `w` and a trial gain `g'` instead. This file bounds the resulting error by the
defect `ρ` of the trial pair alone:

`|σ(w) - σ(v)| ≤ ‖ρ - μ ρ‖_{L²(μ)} / γ`,

where `γ` is a coercivity margin of the centred Dirichlet form. With the canonical path margin
`2 q / D²` of an irreducible chain the bound is fully explicit, and it holds for periodic chains,
where no mixing time exists.

Two facts drive it. The map `f ↦ √(μᵢ Pᵢⱼ) (fⱼ - (P f)ᵢ)` is linear with squared norm
`longRunVariance μ P f`, so `σ` is a seminorm. And a one-step variance is at most the squared
deviation from any constant, so under stationarity `σ(f)² ≤ ‖f - μ f‖²`.

## Main statements

* `FinDist.longRunVariance_le_expect_centered_sq`: `σ(f)² ≤ ‖f - μ f‖²` for a stationary `μ`.
* `FinDist.abs_sqrt_longRunVariance_sub_le`: the long-run standard deviation of a reward, from a
  trial potential, within the centred defect over `γ`.
* `FinDist.abs_sqrt_longRunVariance_sub_le_of_walks`: the explicit canonical path version.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

/-- The transitions of `f` weighted by the square root of their stationary flow. -/
private noncomputable def flowVector (μ : FinDist α) (P : α → FinDist α) (f : α → ℝ) :
    EuclideanSpace ℝ (α × α) :=
  WithLp.toLp 2 fun p ↦ √(μ.pmf p.1 * (P p.1).pmf p.2) * (f p.2 - (P p.1).expect f)

private theorem norm_flowVector_sq (f : α → ℝ) :
    ‖flowVector μ P f‖ ^ 2 = longRunVariance μ P f := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [flowVector, PiLp.toLp_apply, longRunVariance, stepVariance, expect_eq_sum,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (μ.nonneg i) ((P i).nonneg j))]
  ring

private theorem flowVector_sub (a b : α → ℝ) :
    flowVector μ P (fun j ↦ a j - b j) = flowVector μ P a - flowVector μ P b := by
  ext p
  simp only [flowVector, PiLp.toLp_apply, PiLp.sub_apply, expect_sub]
  ring

private theorem sqrt_longRunVariance (f : α → ℝ) :
    √(longRunVariance μ P f) = ‖flowVector μ P f‖ := by
  rw [← norm_flowVector_sq, Real.sqrt_sq (norm_nonneg _)]

public section

/-- Under stationarity the long-run variance of a potential is at most its centred `L²(μ)`
energy: each one-step variance is at most the squared deviation from the stationary mean. -/
theorem longRunVariance_le_expect_centered_sq (hμ : finMixture μ P = μ) (f : α → ℝ) :
    longRunVariance μ P f ≤ μ.expect fun i ↦ centered μ f i ^ 2 := by
  have hstep (i : α) : stepVariance P f i ≤ (P i).expect fun j ↦ centered μ f j ^ 2 := by
    simp only [stepVariance, centered]
    rw [expect_sq_sub_const, expect_sq_sub_const]
    nlinarith [sq_nonneg ((P i).expect f - μ.expect f)]
  calc longRunVariance μ P f ≤ μ.expect fun i ↦ (P i).expect fun j ↦ centered μ f j ^ 2 :=
        expect_mono _ _ _ hstep
    _ = μ.expect fun i ↦ centered μ f i ^ 2 := by rw [← expect_finMixture, hμ]

/-- **Certified long-run variance.** Let `v` solve the Poisson equation of `r` and let `(w, g')`
be any trial pair with defect `ρ`. A coercivity margin `γ > 0` gives
`|σ(w) - σ(v)| ≤ ‖ρ - μ ρ‖_{L²(μ)} / γ`, where `σ = √longRunVariance`. No mixing is assumed. -/
theorem abs_sqrt_longRunVariance_sub_le (hμ : finMixture μ P = μ) {γ : ℝ} (hγ : 0 < γ)
    (hc : CenteredCoercive μ P γ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) (w : α → ℝ) (g' : ℝ) :
    |√(longRunVariance μ P w) - √(longRunVariance μ P v)| ≤
      √(μ.expect fun i ↦ centered μ (poissonDefect P r w g') i ^ 2) / γ := by
  obtain ⟨-, hcert⟩ := poisson_error_le hμ hγ.le hc hv w g'
  set Y := μ.expect fun i ↦ centered μ (poissonDefect P r w g') i ^ 2
  set X := μ.expect fun i ↦ centered μ (fun j ↦ w j - v j) i ^ 2
  have hX : X ≤ Y / γ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hγ 2)]
    linarith
  have hvar := longRunVariance_le_expect_centered_sq hμ (fun j ↦ w j - v j)
  rw [sqrt_longRunVariance, sqrt_longRunVariance]
  calc |‖flowVector μ P w‖ - ‖flowVector μ P v‖| ≤ ‖flowVector μ P w - flowVector μ P v‖ :=
        abs_norm_sub_norm_le _ _
    _ = √(longRunVariance μ P fun j ↦ w j - v j) := by
        rw [← flowVector_sub, sqrt_longRunVariance]
    _ ≤ √(Y / γ ^ 2) := Real.sqrt_le_sqrt (hvar.trans hX)
    _ = √Y / γ := by rw [Real.sqrt_div' _ (pow_nonneg hγ.le 2), Real.sqrt_sq hγ.le]

/-- **Explicit certified long-run variance.** If every ordered pair of states is joined by a
walk of at most `D > 0` transitions, each carrying stationary flow at least `q > 0`, then a
trial pair with defect `ρ` estimates the long-run standard deviation within
`D² ‖ρ - μ ρ‖_{L²(μ)} / (2 q)`, periodic chains included. -/
theorem abs_sqrt_longRunVariance_sub_le_of_walks (hμ : finMixture μ P = μ) {q D : ℝ}
    (hq0 : 0 < q) (hD0 : 0 < D) (hq : ∀ u w, 0 < (P u).pmf w → q ≤ μ.pmf u * (P u).pmf w)
    (hD : ∀ x y, ∃ s ≤ D, SupportWalk P (fun _ ↦ (1 : ℝ)) x y s) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) (w : α → ℝ) (g' : ℝ) :
    |√(longRunVariance μ P w) - √(longRunVariance μ P v)| ≤
      D ^ 2 / (2 * q) * √(μ.expect fun i ↦ centered μ (poissonDefect P r w g') i ^ 2) := by
  have h := abs_sqrt_longRunVariance_sub_le hμ (by positivity)
    (centeredCoercive_of_walks hq0 hq hD) hv w g'
  calc _ ≤ _ := h
    _ = _ := by field_simp

end

end MathEconLib.Probability.FinDist
