/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LeastSquaresBackwardError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Synthetic fixed-record backward-error certificates

Two artificial observations (0,4), with a claimed intercept-only estimate 1
instead of 2. The minimum squared discrepancy from the exact normal-equation
fiber is 2 when both coordinates may vary, 4 when the second is held fixed,
and the fiber is empty if both coordinates are fixed.

The hypothetical perturbations certify arithmetic distances only. They are
not reconstructed records, corrections prescribed for real data, or evidence
about anyone's intent.
-/

@[expose] public noncomputable section

open Submodule MathEconLib.Statistics.LinearRegression
open scoped InnerProductSpace

namespace MathEconLibTest.LeastSquaresBackwardError

local notation "Obs" => EuclideanSpace ℝ (Fin 2)

def coordinateColumn (i : Fin 2) : ℝ →ₗ[ℝ] Obs :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) i)

def meanDesign : ℝ →ₗ[ℝ] Obs := coordinateColumn 0 + coordinateColumn 1

def outcome : Obs := EuclideanSpace.single 1 4

private theorem meanDesign_apply (b : ℝ) :
    meanDesign b = EuclideanSpace.single 0 b + EuclideanSpace.single 1 b := rfl

private theorem norm_two (δ : Obs) : ‖δ‖ ^ 2 = (δ 0) ^ 2 + (δ 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Actual native normal equation for the claimed intercept, not an assumed
scalar formula. -/
theorem normal_equation (δ : Obs) :
    IsLeastSquaresCoeff meanDesign (outcome + δ) 1 ↔ δ 0 + δ 1 = -2 := by
  have he (t : ℝ) :
      ⟪outcome + δ - meanDesign 1, meanDesign t⟫_ℝ = t * (δ 0 + δ 1 + 2) := by
    rw [meanDesign_apply t, inner_add_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    norm_num [outcome, meanDesign_apply]
    ring
  rw [IsLeastSquaresCoeff, mem_orthogonal']
  constructor
  · intro h
    have h1 := h (meanDesign 1) (meanDesign.mem_range_self 1)
    rw [he] at h1
    linarith
  · rintro h _ ⟨t, rfl⟩
    rw [he, h]
    ring

/-- The exact unrestricted distance to the asserted optimum is 2. -/
theorem unrestricted_budget (budget : ℝ) :
    (∃ δ : Obs, IsLeastSquaresCoeff meanDesign (outcome + δ) 1 ∧
      ‖δ‖ ^ 2 ≤ budget) ↔ 2 ≤ budget := by
  constructor
  · rintro ⟨δ, hd, hb⟩
    have h := (normal_equation δ).1 hd
    rw [norm_two] at hb
    have hs := congrArg (fun z : ℝ => z ^ 2) h
    nlinarith [sq_nonneg (δ 0 - δ 1)]
  · intro hb
    let δ : Obs := EuclideanSpace.single 0 (-1) + EuclideanSpace.single 1 (-1)
    refine ⟨δ, (normal_equation δ).2 (by norm_num [δ]), ?_⟩
    rw [norm_two]
    norm_num [δ]
    exact hb

/-- If the second observation is immutable, admissible changes form a
closed linear subspace with exactly that coordinate zero. -/
def firstOnly : Submodule ℝ Obs where
  carrier := {δ | δ 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a 1 = 0 at ha
    change b 1 = 0 at hb
    change (a + b) 1 = 0
    simp [ha, hb]
  smul_mem' := by
    intro c a ha
    change a 1 = 0 at ha
    change (c • a) 1 = 0
    simp [ha]

def firstWitness : firstOnly :=
  ⟨EuclideanSpace.single 0 (-2), by simp [firstOnly]⟩

private theorem firstWitness_feasible :
    IsLeastSquaresCoeff meanDesign (outcome + (firstWitness : Obs)) 1 := by
  apply (normal_equation _).2
  norm_num [firstWitness]

/-- The exact restricted distance increases from 2 to 4. -/
theorem first_only_budget (budget : ℝ) :
    (∃ δ : firstOnly, IsLeastSquaresCoeff meanDesign (outcome + (δ : Obs)) 1 ∧
      ‖δ‖ ^ 2 ≤ budget) ↔ 4 ≤ budget := by
  constructor
  · rintro ⟨δ, hd, hb⟩
    have h := (normal_equation (δ : Obs)).1 hd
    have hz : (δ : Obs) 1 = 0 := δ.property
    have hf : (δ : Obs) 0 = -2 := by linarith
    change ‖(δ : Obs)‖ ^ 2 ≤ budget at hb
    rw [norm_two, hf, hz] at hb
    norm_num at hb
    exact hb
  · intro hb
    refine ⟨firstWitness, firstWitness_feasible, ?_⟩
    change ‖(firstWitness : Obs)‖ ^ 2 ≤ budget
    rw [norm_two]
    norm_num [firstWitness]
    exact hb

/-- The native projection certificate really recovers the unrestricted
minimum value, via the independently checked numerical fixture. -/
theorem unrestricted_certificate_value :
    ‖backwardTarget meanDesign outcome 1‖ ^ 2 = 2 := by
  apply le_antisymm
  · exact (exists_backward_budget_iff meanDesign outcome 1 2).1
      ((unrestricted_budget 2).2 le_rfl)
  · exact (unrestricted_budget _).1
      ((exists_backward_budget_iff meanDesign outcome 1 _).2 le_rfl)

/-- The restricted native projection certificate recovers the sharp
immutable-coordinate value, with a genuine finite-dimensional instance. -/
theorem restricted_certificate_value :
    ‖restrictedBackwardMinimum meanDesign firstOnly firstWitness‖ ^ 2 = 4 := by
  apply le_antisymm
  · exact (exists_restricted_backward_budget_iff meanDesign firstOnly outcome 1
      firstWitness firstWitness_feasible 4).1 ((first_only_budget 4).2 le_rfl)
  · exact (first_only_budget _).1
      ((exists_restricted_backward_budget_iff meanDesign firstOnly outcome 1
        firstWitness firstWitness_feasible _).2 le_rfl)

/-- If both observations are fixed, no admissible perturbation can
rationalize the claimed coefficient. -/
theorem both_fixed_impossible :
    backwardTarget meanDesign outcome 1 ∉
      (restrictedBackwardMap meanDesign (⊥ : Submodule ℝ Obs)).range := by
  intro h
  obtain ⟨δ, hd⟩ := (exists_restricted_backward_iff meanDesign ⊥ outcome 1).2 h
  have hz : (δ : Obs) ∈ (⊥ : Submodule ℝ Obs) := δ.property
  rw [Submodule.mem_bot] at hz
  have hn := (normal_equation (δ : Obs)).1 hd
  rw [hz] at hn
  norm_num at hn

end MathEconLibTest.LeastSquaresBackwardError
