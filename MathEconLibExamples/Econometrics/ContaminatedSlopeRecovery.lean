/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.AffineSlopeRecovery
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Estimating a common effect with an unknown set of reliable reports

The reliable moments belong to one of a known family of sets. On those rows the affine
model holds up to heterogeneous error bounds. All other reports can be arbitrary.
The researcher sees the data but does not see the reliable set.

A uniform absolute-error tolerance is attainable exactly when **every two** possible
reliable sets share a pair of rows meeting the secant bound. Necessity splices opposite
models together on the two sets. Sufficiency uses a different secant for each comparison
of compatible models, then takes the supremum of the lower endpoints of all admissible
decision intervals. The estimator need not identify which reports are reliable.
-/

public section

namespace MathEconLib.Examples.Econometrics.AffineSlopeRecovery

variable {ι : Type*} {x r : ι → ℝ} {R : ℝ} {𝒮 : Set (Set ι)}

/-- If two possible reliable sets have no adequate common secant, one data vector
supports slopes of opposite sign, both with magnitude strictly above the tolerance. -/
theorem exists_conflicting_reports [Finite ι] (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R)
    {S T : Set ι} (h : ¬ ∃ i ∈ S ∩ T, ∃ j ∈ S ∩ T,
      x i < x j ∧ r i + r j ≤ R * (x j - x i)) :
    ∃ (d : ι → ℝ) (a t : ℝ), R < t ∧
      (∀ i ∈ S, |d i - (a + t * x i)| ≤ r i) ∧
      (∀ i ∈ T, |d i - (-a + -t * x i)| ≤ r i) := by
  classical
  obtain ⟨a, t, ht, hfit⟩ := exists_hidden_slope (x := fun i : ↥(S ∩ T) ↦ x i)
    (r := fun i ↦ r i) (fun i ↦ hr i) hR (by
      rintro ⟨i, j, hij⟩
      exact h ⟨i, i.property, j, j.property, hij⟩)
  refine ⟨fun i ↦ if i ∈ S then (if i ∈ T then 0 else a + t * x i)
            else -(a + t * x i), a, t, ht, ?_, ?_⟩
  · intro i hi
    by_cases hj : i ∈ T
    · simp only [ite_eq_left hi, ite_eq_left hj, zero_sub, abs_neg]
      exact hfit ⟨i, hi, hj⟩
    · simp only [ite_eq_left hi, ite_eq_right hj, sub_self, abs_zero]
      exact hr i
  · intro i hj
    rw [show -a + -t * x i = -(a + t * x i) by linarith]
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi, ite_eq_left hj, zero_sub, neg_neg]
      exact hfit ⟨i, hi, hj⟩
    · simp only [ite_eq_right hi, sub_self, abs_zero]
      exact hr i

/-- Exact minimax test for arbitrary families of possible reliable rows. The same
decoder must work for all sets, even when the pattern of errors depends on the data. -/
theorem exists_robust_decoder_iff [Finite ι] (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R) :
    (∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ), ∀ S ∈ 𝒮,
      (∀ i ∈ S, |d i - (a + b * x i)| ≤ r i) → |δ d - b| ≤ R) ↔
    ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, ∃ i ∈ S ∩ T, ∃ j ∈ S ∩ T,
      x i < x j ∧ r i + r j ≤ R * (x j - x i) := by
  constructor
  · rintro ⟨δ, hδ⟩ S hS T hT
    by_contra h
    obtain ⟨d, a, t, ht, hp, hm⟩ := exists_conflicting_reports hr hR h
    have h₁ := (abs_le.mp (hδ d a t S hS hp)).1
    have h₂ := (abs_le.mp (hδ d (-a) (-t) T hT hm)).2
    linarith only [ht, h₁, h₂]
  · intro h
    let lower (d : ι → ℝ) : Set ℝ := {z | ∃ (a b : ℝ), ∃ S ∈ 𝒮,
      (∀ i ∈ S, |d i - (a + b * x i)| ≤ r i) ∧ z = b - R}
    refine ⟨fun d ↦ sSup (lower d), ?_⟩
    intro d a b S hS hd
    have hmem : b - R ∈ lower d := ⟨a, b, S, hS, hd, rfl⟩
    have hub : b + R ∈ upperBounds (lower d) := by
      rintro _ ⟨a', b', T, hT, hd', rfl⟩
      obtain ⟨i, hi, j, hj, hij, hbudget⟩ := h S hS T hT
      have h₁ := (abs_le.mp (secant_error_le hij hbudget (hd i hi.1) (hd j hj.1))).2
      have h₂ := (abs_le.mp (secant_error_le hij hbudget (hd' i hi.2) (hd' j hj.2))).1
      linarith only [h₁, h₂]
    have hlo := le_csSup (show BddAbove (lower d) from ⟨_, hub⟩) hmem
    have hhi : sSup (lower d) ≤ b + R := csSup_le ⟨_, hmem⟩ hub
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- With up to `f` arbitrary reports of unknown location, check the design after deleting
up to `2 * f` rows. The factor two is exact because two explanations of the same report
may disagree about every unreliable row. -/
theorem exists_decoder_with_outliers_iff [Finite ι] (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R) (f : ℕ) :
    (∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ), ∀ B : Finset ι, B.card ≤ f →
      (∀ i ∉ B, |d i - (a + b * x i)| ≤ r i) → |δ d - b| ≤ R) ↔
    ∀ B : Finset ι, B.card ≤ 2 * f → ∃ i ∉ B, ∃ j ∉ B,
      x i < x j ∧ r i + r j ≤ R * (x j - x i) := by
  classical
  let good (B : Finset ι) : Set ι := {i | i ∉ B}
  let sets : Set (Set ι) := {S | ∃ B : Finset ι, B.card ≤ f ∧ S = good B}
  have mem (B : Finset ι) (hB : B.card ≤ f) : good B ∈ sets := ⟨B, hB, rfl⟩
  have test := exists_robust_decoder_iff (𝒮 := sets) (x := x) hr hR
  constructor
  · rintro ⟨δ, hδ⟩ B hB
    have hp := test.mp ⟨δ, by
      rintro d a b _ ⟨C, hC, rfl⟩
      exact hδ d a b C hC⟩
    obtain ⟨C, hCB, hc⟩ := Finset.le_card_iff_exists_subset_card.mp (min_le_right f B.card)
    have h₁ : C.card ≤ f := hc.le.trans (min_le_left _ _)
    have h₂ : (B \ C).card ≤ f := by
      rw [Finset.card_sdiff_of_subset hCB, hc]
      omega
    obtain ⟨i, hi, j, hj, pair⟩ := hp _ (mem C h₁) _ (mem (B \ C) h₂)
    have outside (k : ι) (hk : k ∈ good C ∩ good (B \ C)) : k ∉ B :=
      fun h ↦ hk.2 (Finset.mem_sdiff.mpr ⟨h, hk.1⟩)
    exact ⟨i, outside i hi, j, outside j hj, pair⟩
  · intro h
    have hp : ∀ S ∈ sets, ∀ T ∈ sets, ∃ i ∈ S ∩ T, ∃ j ∈ S ∩ T,
        x i < x j ∧ r i + r j ≤ R * (x j - x i) := by
      rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩
      have hcard : (B ∪ C).card ≤ 2 * f := (Finset.card_union_le _ _).trans (by omega)
      obtain ⟨i, hi, j, hj, pair⟩ := h _ hcard
      have common (k : ι) (hk : k ∉ B ∪ C) : k ∈ good B ∩ good C :=
        ⟨fun h' ↦ hk (Finset.mem_union.mpr (.inl h')),
          fun h' ↦ hk (Finset.mem_union.mpr (.inr h'))⟩
      exact ⟨i, common i hi, j, common j hj, pair⟩
    obtain ⟨δ, hδ⟩ := test.mpr hp
    exact ⟨δ, fun d a b B hB ↦ hδ d a b _ (mem B hB)⟩

end MathEconLib.Examples.Econometrics.AffineSlopeRecovery
