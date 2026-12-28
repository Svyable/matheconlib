/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LinearRegression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Least-squares backward-error certificates

Fix a linear design and a claimed coefficient. How far are the observed
outcomes from the affine set on which that coefficient solves the native
normal equations? This is an arithmetic compatibility question, not a test
of misconduct. It does not infer which observations are wrong, or whether a
reported coefficient was computed by the declared method.

Unrestricted perturbations have a unique minimum-norm witness, the negative
projection of the residual onto the design range. Its squared norm is exactly
the excess squared residual norm of the claimed coefficient over an optimum.

For a specified linear space of admissible perturbations, feasibility is a
range-membership condition. Given one feasible perturbation, the unique
minimum-norm witness is obtained by removing its projection onto the kernel
of the restricted map. No unqualified solvability, inverse, or finite-rank
assumption is introduced; the required orthogonal projection is explicit.

The result consumes the native rank-free regression API of #1466 and uses
Mathlib's existing orthogonal projections. It is a backward-error certificate
for a fixed design, not data cleaning, a proposal to alter records, or an
inference about provenance or intent.
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace

namespace MathEconLib.Statistics.LinearRegression

variable {B E : Type*} [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : B →ₗ[ℝ] E) [X.range.HasOrthogonalProjection]

/-- Required change of fitted outcomes to make the claimed coefficient
solve the exact regression normal equations. -/
noncomputable def backwardTarget (y : E) (b : B) : E :=
  -X.range.starProjection (y - X b)

/-- Only the projection of a hypothetical perturbation onto the design
range matters for backward feasibility. -/
theorem isLeastSquaresCoeff_perturbed_iff (y δ : E) (b : B) :
    IsLeastSquaresCoeff X (y + δ) b ↔
      X.range.starProjection δ = backwardTarget X y b := by
  have he : y + δ - X b = (y - X b) + δ := by abel
  rw [IsLeastSquaresCoeff, ← starProjection_apply_eq_zero_iff, he, map_add]
  unfold backwardTarget
  constructor
  · intro h
    calc
      X.range.starProjection δ =
          (X.range.starProjection (y - X b) + X.range.starProjection δ) -
            X.range.starProjection (y - X b) := by abel
      _ = -X.range.starProjection (y - X b) := by rw [h, zero_sub]
  · intro h
    rw [h, add_neg_cancel]

/-- The target is itself in the design range. -/
theorem backwardTarget_mem (y : E) (b : B) : backwardTarget X y b ∈ X.range :=
  X.range.neg_mem (starProjection_apply_mem _ _)

/-- The unrestricted minimum-norm witness is feasible. -/
theorem backwardTarget_feasible (y : E) (b : B) :
    IsLeastSquaresCoeff X (y + backwardTarget X y b) b :=
  (isLeastSquaresCoeff_perturbed_iff X y _ b).2
    (starProjection_eq_self_iff.mpr (backwardTarget_mem X y b))

/-- Every feasible perturbation pays the target's squared norm plus its
exact orthogonal excess. Equality forces the perturbation itself, not just
its projection, to agree with the target. -/
theorem backward_cost_gap (y δ : E) (b : B)
    (h : IsLeastSquaresCoeff X (y + δ) b) :
    ‖δ‖ ^ 2 = ‖backwardTarget X y b‖ ^ 2 + ‖δ - backwardTarget X y b‖ ^ 2 := by
  have hp := (isLeastSquaresCoeff_perturbed_iff X y δ b).1 h
  have hn := norm_sq_eq_add_norm_sq_starProjection δ X.range
  rw [starProjection_orthogonal_val, hp] at hn
  exact hn

/-- Exact unrestricted squared backward-error budget. -/
theorem exists_backward_budget_iff (y : E) (b : B) (budget : ℝ) :
    (∃ δ, IsLeastSquaresCoeff X (y + δ) b ∧ ‖δ‖ ^ 2 ≤ budget) ↔
      ‖backwardTarget X y b‖ ^ 2 ≤ budget := by
  constructor
  · rintro ⟨δ, hδ, hb⟩
    have hg := backward_cost_gap X y δ b hδ
    linarith [sq_nonneg ‖δ - backwardTarget X y b‖]
  · intro hb
    exact ⟨backwardTarget X y b, backwardTarget_feasible X y b, hb⟩

theorem backward_cost_eq_iff (y δ : E) (b : B)
    (h : IsLeastSquaresCoeff X (y + δ) b) :
    ‖δ‖ ^ 2 = ‖backwardTarget X y b‖ ^ 2 ↔ δ = backwardTarget X y b := by
  constructor
  · intro he
    have hg := backward_cost_gap X y δ b h
    have hz : ‖δ - backwardTarget X y b‖ ^ 2 = 0 := by linarith only [he, hg]
    have hn : ‖δ - backwardTarget X y b‖ = 0 :=
      mul_self_eq_zero.mp (by simpa [pow_two] using hz)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro he
    rw [he]

/-- The minimum squared backward error is exactly twice the excess
half-squared loss. No inverse or full-column-rank premise is needed. -/
theorem backward_cost_eq_excess_loss (y : E) (b bStar : B)
    (h : IsLeastSquaresCoeff X y bStar) :
    ‖backwardTarget X y b‖ ^ 2 = ‖y - X b‖ ^ 2 - ‖y - X bStar‖ ^ 2 := by
  have hf := (isLeastSquaresCoeff_iff_fitted_eq_starProjection X y bStar).1 h
  have hp : X.range.starProjection (y - X b) = X bStar - X b := by
    rw [map_sub, ← hf, starProjection_eq_self_iff.mpr (X.mem_range_self b)]
  have hr : y - X b - (X bStar - X b) = y - X bStar := by abel
  have hn := norm_sq_eq_add_norm_sq_starProjection (y - X b) X.range
  rw [starProjection_orthogonal_val, hp, hr] at hn
  unfold backwardTarget
  rw [hp, norm_neg]
  linarith only [hn]

section Restricted

variable (A : Submodule ℝ E)

/-- Restrict the existing orthogonal projection to admissible hypothetical
perturbations. A fixed observation corresponds to a zero coordinate in A. -/
noncomputable def restrictedBackwardMap : A →ₗ[ℝ] E :=
  X.range.starProjection.toLinearMap.comp A.subtype

/-- Exact range criterion, not merely a necessary rank bound. -/
theorem exists_restricted_backward_iff (y : E) (b : B) :
    (∃ δ : A, IsLeastSquaresCoeff X (y + (δ : E)) b) ↔
      backwardTarget X y b ∈ (restrictedBackwardMap X A).range := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ, (isLeastSquaresCoeff_perturbed_iff X y _ b).1 hδ⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨δ, (isLeastSquaresCoeff_perturbed_iff X y _ b).2 hδ⟩

variable [(restrictedBackwardMap X A).ker.HasOrthogonalProjection]

/-- Given one feasible perturbation, remove the part invisible to the design.
This remains a member of the admissible subspace A. -/
noncomputable def restrictedBackwardMinimum (δ₀ : A) : A :=
  δ₀ - (restrictedBackwardMap X A).ker.starProjection δ₀

theorem restrictedBackwardMinimum_feasible (y : E) (b : B) (δ₀ : A)
    (h₀ : IsLeastSquaresCoeff X (y + (δ₀ : E)) b) :
    IsLeastSquaresCoeff X (y + (restrictedBackwardMinimum X A δ₀ : E)) b := by
  have hk : (restrictedBackwardMap X A).ker.starProjection δ₀ ∈
      (restrictedBackwardMap X A).ker := starProjection_apply_mem _ _
  rw [LinearMap.mem_ker] at hk
  apply (isLeastSquaresCoeff_perturbed_iff X y _ b).2
  change restrictedBackwardMap X A (restrictedBackwardMinimum X A δ₀) =
    backwardTarget X y b
  rw [restrictedBackwardMinimum, map_sub, hk, sub_zero]
  exact (isLeastSquaresCoeff_perturbed_iff X y _ b).1 h₀

/-- Exact Pythagorean accounting in the restricted edit space, conditional
on feasibility. Infeasibility has already been characterized independently. -/
theorem restricted_backward_cost_gap (y : E) (b : B) (δ₀ δ : A)
    (h₀ : IsLeastSquaresCoeff X (y + (δ₀ : E)) b)
    (hδ : IsLeastSquaresCoeff X (y + (δ : E)) b) :
    ‖δ‖ ^ 2 = ‖restrictedBackwardMinimum X A δ₀‖ ^ 2 +
      ‖δ - restrictedBackwardMinimum X A δ₀‖ ^ 2 := by
  let K := (restrictedBackwardMap X A).ker
  let m := restrictedBackwardMinimum X A δ₀
  have hm : IsLeastSquaresCoeff X (y + (m : E)) b :=
    restrictedBackwardMinimum_feasible X A y b δ₀ h₀
  have hpδ : restrictedBackwardMap X A δ = backwardTarget X y b :=
    (isLeastSquaresCoeff_perturbed_iff X y _ b).1 hδ
  have hpm : restrictedBackwardMap X A m = backwardTarget X y b :=
    (isLeastSquaresCoeff_perturbed_iff X y _ b).1 hm
  have hk : δ - m ∈ K := by
    change δ - m ∈ (restrictedBackwardMap X A).ker
    rw [LinearMap.mem_ker, map_sub, hpδ, hpm, sub_self]
  have hmo : m ∈ Kᗮ := sub_starProjection_mem_orthogonal δ₀
  have hp : K.starProjection δ = δ - m := by
    apply eq_starProjection_of_mem_orthogonal hk
    rw [sub_sub_cancel]
    exact hmo
  have hn := norm_sq_eq_add_norm_sq_starProjection δ K
  rw [starProjection_orthogonal_val, hp, sub_sub_cancel] at hn
  change ‖δ‖ ^ 2 = ‖m‖ ^ 2 + ‖δ - m‖ ^ 2
  linarith only [hn]

theorem exists_restricted_backward_budget_iff (y : E) (b : B) (δ₀ : A)
    (h₀ : IsLeastSquaresCoeff X (y + (δ₀ : E)) b) (budget : ℝ) :
    (∃ δ : A, IsLeastSquaresCoeff X (y + (δ : E)) b ∧ ‖δ‖ ^ 2 ≤ budget) ↔
      ‖restrictedBackwardMinimum X A δ₀‖ ^ 2 ≤ budget := by
  constructor
  · rintro ⟨δ, hδ, hb⟩
    have hg := restricted_backward_cost_gap X A y b δ₀ δ h₀ hδ
    linarith [sq_nonneg ‖δ - restrictedBackwardMinimum X A δ₀‖]
  · intro hb
    exact ⟨restrictedBackwardMinimum X A δ₀,
      restrictedBackwardMinimum_feasible X A y b δ₀ h₀, hb⟩

theorem restricted_backward_cost_eq_iff (y : E) (b : B) (δ₀ δ : A)
    (h₀ : IsLeastSquaresCoeff X (y + (δ₀ : E)) b)
    (hδ : IsLeastSquaresCoeff X (y + (δ : E)) b) :
    ‖δ‖ ^ 2 = ‖restrictedBackwardMinimum X A δ₀‖ ^ 2 ↔
      δ = restrictedBackwardMinimum X A δ₀ := by
  constructor
  · intro he
    have hg := restricted_backward_cost_gap X A y b δ₀ δ h₀ hδ
    have hz : ‖δ - restrictedBackwardMinimum X A δ₀‖ ^ 2 = 0 := by
      linarith only [he, hg]
    have hn : ‖δ - restrictedBackwardMinimum X A δ₀‖ = 0 :=
      mul_self_eq_zero.mp (by simpa [pow_two] using hz)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro he
    rw [he]

end Restricted

end MathEconLib.Statistics.LinearRegression
