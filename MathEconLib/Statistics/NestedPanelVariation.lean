/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.Panel
import Mathlib.Tactic.Linarith

/-!
# Nested strata and within-group variation

A finer partition of finite observations can only reduce the sum of squared
residuals after removing group effects. The exact reduction is the squared
difference between the fine- and coarse-group means, weighted by the number of
observed rows in each fine group. Empty groups contribute nothing. This is a
finite-sample orthogonal decomposition, not a claim about causal inference or
optimal choice under a Blackwell comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathEconLib.Statistics.Panel

open Finset

variable {R I J : Type*} [Fintype R] [DecidableEq I] [DecidableEq J]
  (fine : R → I) (coarse : I → J)

private theorem centered_sum_zero (y : EuclideanSpace ℝ R)
    (i : I) (hi : i ∈ univ.image fine) :
    ∑ r with fine r = i, (y r - unitMean fine y i) = 0 := by
  obtain ⟨r, -, hr⟩ := mem_image.mp hi
  have hn : (#{r | fine r = i} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ r, hr⟩))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, unitMean, mul_div_cancel₀ _ hn, sub_self]

/-- The exact loss of squared variation on adding finer nested group effects.
The coefficients in the between-group term are observed multiplicities, not
equal weights on group centroids. -/
theorem nested_unitDemean_sum_sq (y : EuclideanSpace ℝ R) :
    (∑ r, (unitDemean (coarse ∘ fine) y r) ^ 2) =
      (∑ r, (unitDemean fine y r) ^ 2) +
        ∑ i ∈ univ.image fine, (#{r | fine r = i} : ℝ) *
          (unitMean fine y i - unitMean (coarse ∘ fine) y (coarse i)) ^ 2 := by
  simp only [unitDemean_apply]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fine) (g := fine) (by simp),
    ← sum_fiberwise_of_maps_to (t := univ.image fine) (g := fine) (by simp),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  let d := unitMean fine y i - unitMean (coarse ∘ fine) y (coarse i)
  calc
    _ = ∑ r with fine r = i, ((y r - unitMean fine y i) + d) ^ 2 := by
      apply sum_congr rfl
      intro r hr
      simp only [Function.comp_apply]
      rw [(mem_filter.mp hr).2]
      dsimp [d]
      ring
    _ = ∑ r with fine r = i,
        ((y r - unitMean fine y i) ^ 2 + (2 * d) * (y r - unitMean fine y i) + d ^ 2) := by
      apply sum_congr rfl
      intro r _
      ring
    _ = (∑ r with fine r = i, (y r - unitMean fine y i) ^ 2) +
        (2 * d) * (∑ r with fine r = i, (y r - unitMean fine y i)) +
        (#{r | fine r = i} : ℝ) * d ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [centered_sum_zero fine y i hi, mul_zero, add_zero]
      congr 1
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.mp hr).2]

omit [DecidableEq I] [DecidableEq J] in
/-- Finer within-group residuals have weakly smaller squared variation. -/
theorem nested_unitDemean_sum_sq_le (y : EuclideanSpace ℝ R) :
    (∑ r, (unitDemean fine y r) ^ 2) ≤
      ∑ r, (unitDemean (coarse ∘ fine) y r) ^ 2 := by
  classical
  rw [nested_unitDemean_sum_sq fine coarse]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- There is no improvement precisely when every observed fine-group mean
already equals its parent-group mean. -/
theorem nested_unitDemean_sum_sq_eq_iff (y : EuclideanSpace ℝ R) :
    (∑ r, (unitDemean fine y r) ^ 2) =
      (∑ r, (unitDemean (coarse ∘ fine) y r) ^ 2) ↔
      ∀ i ∈ univ.image fine, unitMean fine y i = unitMean (coarse ∘ fine) y (coarse i) := by
  rw [nested_unitDemean_sum_sq fine coarse]
  constructor
  · intro h i hi
    have hz : (∑ j ∈ univ.image fine, (#{r | fine r = j} : ℝ) *
        (unitMean fine y j - unitMean (coarse ∘ fine) y (coarse j)) ^ 2) = 0 := by
      linarith
    have hle := single_le_sum (f := fun j => (#{r | fine r = j} : ℝ) *
        (unitMean fine y j - unitMean (coarse ∘ fine) y (coarse j)) ^ 2)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hi
    rw [hz] at hle
    obtain ⟨r, -, hr⟩ := mem_image.mp hi
    have hpos : 0 < (#{r | fine r = i} : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩)
    have he : (unitMean fine y i - unitMean (coarse ∘ fine) y (coarse i)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hpos
    nlinarith
  · intro h
    have hz : (∑ j ∈ univ.image fine, (#{r | fine r = j} : ℝ) *
        (unitMean fine y j - unitMean (coarse ∘ fine) y (coarse j)) ^ 2) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [h j hj, sub_self]
      simp
    rw [hz, add_zero]

end MathEconLib.Statistics.Panel
