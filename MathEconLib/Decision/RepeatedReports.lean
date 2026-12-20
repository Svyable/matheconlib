/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BinaryOverlap

/-!
# Learning a binary decision from independent reports

A worker deciding whether to take an offer or wait only needs to distinguish states
that favor opposite actions. We bound the gap to perfect information by a sum over
such pairs. Each independent report multiplies each pair's term by its own
Bhattacharyya coefficient. The reports can differ in quality. Conversely a pair
with identical report laws and opposing strict incentives forces a permanent loss.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y I : Type*} [Fintype Θ] [Fintype Y] [Fintype I] [DecidableEq I]

/-- Joint law of independent finite reports. Apply separately in each state. -/
noncomputable def independentReports (p : I → FinDist Y) : FinDist (I → Y) :=
  ⟨fun x ↦ ∏ i, (p i).pmf (x i),
    fun x ↦ Finset.prod_nonneg fun i _ ↦ (p i).nonneg (x i), by
      change (∑ x : I → Y, ∏ i, (p i).pmf (x i)) = 1
      rw [← Fintype.prod_sum (fun i ↦ (p i).pmf)]
      simp only [FinDist.sum_one, Finset.prod_const_one]⟩

/-- Independent observations multiply the overlap of two conditional laws. -/
theorem gainOverlap_independentReports (p q : I → FinDist Y) :
    gainOverlap (independentReports p).pmf (independentReports q).pmf =
      ∏ i, gainOverlap (p i).pmf (q i).pmf := by
  unfold gainOverlap
  rw [Fintype.prod_sum (fun i y ↦ √((p i).pmf y) * √((q i).pmf y))]
  apply Finset.sum_congr rfl
  intro x _
  change √(∏ i, (p i).pmf (x i)) * √(∏ i, (q i).pmf (x i)) = _
  rw [Real.sqrt_prod _ (fun i _ ↦ (p i).nonneg (x i)),
    Real.sqrt_prod _ (fun i _ ↦ (q i).nonneg (x i)), Finset.prod_mul_distrib]

private theorem sqrt_sum_le (f : Θ → ℝ) (hf : ∀ θ, 0 ≤ f θ) :
    √(∑ θ, f θ) ≤ ∑ θ, √(f θ) := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun θ ↦ √(f θ)) (fun _ _ ↦ Real.sqrt_nonneg _)
  simpa only [fun θ ↦ Real.sq_sqrt (hf θ)] using h

private theorem overlap_mixtures_le (P : Θ → FinDist Y) (a b : Θ → ℝ)
    (ha : ∀ θ, 0 ≤ a θ) (hb : ∀ θ, 0 ≤ b θ) :
    gainOverlap (fun y ↦ ∑ θ, (P θ).pmf y * a θ) (fun y ↦ ∑ θ, (P θ).pmf y * b θ) ≤
      ∑ θ, ∑ φ, √(a θ) * √(b φ) * gainOverlap (P θ).pmf (P φ).pmf := by
  unfold gainOverlap
  simp_rw [Finset.mul_sum]
  conv_rhs =>
    enter [2, θ]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  refine (mul_le_mul (sqrt_sum_le _ fun θ ↦ mul_nonneg ((P θ).nonneg y) (ha θ))
    (sqrt_sum_le _ fun θ ↦ mul_nonneg ((P θ).nonneg y) (hb θ))
    (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).trans ?_
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro θ _
  apply Finset.sum_le_sum
  intro φ _
  rw [Real.sqrt_mul ((P θ).nonneg y), Real.sqrt_mul ((P φ).nonneg y)]
  exact le_of_eq (by ac_rfl)

variable [DecidableEq Θ]

/-- Prior-weighted improvement from taking action `i` instead of the other action,
truncated at zero. Impossible states and ties contribute zero. -/
noncomputable def stateGain (π : FinDist Θ) (u : Bool → Θ → ℝ) (i : Bool) (θ : Θ) : ℝ :=
  max (π.pmf θ * u i θ - π.pmf θ * u (!i) θ) 0

private theorem perfect_loss (π : FinDist Θ) (u : Bool → Θ → ℝ) (P : Θ → FinDist Y) :
    decisionValue π FinDist.pure u - decisionValue π P u =
      ∑ y, min (∑ θ, (P θ).pmf y * stateGain π u true θ)
        (∑ θ, (P θ).pmf y * stateGain π u false θ) := by
  have h := decisionValue_sub_garble_eq_sum_min π FinDist.pure u P
  simp only [FinDist.finMixture_pure_left] at h
  simpa [stateGain, signalPayoff, FinDist.pure_pmf, mul_ite, ite_mul] using h

/-- Each state pair contributes its geometric mean gain times the product of its
report overlaps. Pairs agreeing on a weakly optimal action have zero joint weight. -/
theorem decisionValue_loss_le_prod_overlap (π : FinDist Θ) (u : Bool → Θ → ℝ)
    (P : I → Θ → FinDist Y) :
    decisionValue π FinDist.pure u -
        decisionValue π (fun θ ↦ independentReports (fun i ↦ P i θ)) u ≤
      ∑ θ, ∑ φ, √(stateGain π u true θ) * √(stateGain π u false φ) *
        ∏ i, gainOverlap (P i θ).pmf (P i φ).pmf := by
  let Q := fun θ ↦ independentReports (fun i ↦ P i θ)
  have hn (i : Bool) (y : I → Y) : 0 ≤ ∑ θ, (Q θ).pmf y * stateGain π u i θ :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg ((Q θ).nonneg y) (le_max_right _ _)
  rw [perfect_loss]
  refine (gainOverlap_bounds _ _ (hn true) (hn false)).1.trans ?_
  have h := overlap_mixtures_le Q (stateGain π u true) (stateGain π u false)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
  simpa only [Q, gainOverlap_independentReports] using h

/-- With repeated draws of one experiment the pairwise discounts are geometric,
including the empty experiment at zero draws. -/
theorem decisionValue_loss_le_pow_overlap (π : FinDist Θ) (u : Bool → Θ → ℝ)
    (P : Θ → FinDist Y) (n : ℕ) :
    decisionValue π FinDist.pure u -
        decisionValue π (fun θ ↦ independentReports (fun _ : Fin n ↦ P θ)) u ≤
      ∑ θ, ∑ φ, √(stateGain π u true θ) * √(stateGain π u false φ) *
        gainOverlap (P θ).pmf (P φ).pmf ^ n := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    decisionValue_loss_le_prod_overlap π u (fun _ : Fin n ↦ P)

/-- An observationally identical pair with opposing incentives forces a loss
at least as large as its smaller gain, even when other states are present. -/
theorem min_stateGain_le_decisionValue_loss (π : FinDist Θ) (u : Bool → Θ → ℝ)
    (P : Θ → FinDist Y) {θ φ : Θ} (h : P θ = P φ) :
    min (stateGain π u true θ) (stateGain π u false φ) ≤
      decisionValue π FinDist.pure u - decisionValue π P u := by
  rw [perfect_loss]
  have hle (i : Bool) (s : Θ) (y : Y) :
      (P s).pmf y * stateGain π u i s ≤ ∑ t, (P t).pmf y * stateGain π u i t :=
    Finset.single_le_sum (f := fun t ↦ (P t).pmf y * stateGain π u i t)
      (fun t _ ↦ mul_nonneg ((P t).nonneg y) (le_max_right _ _)) (Finset.mem_univ s)
  calc
    _ = ∑ y, (P θ).pmf y * min (stateGain π u true θ) (stateGain π u false φ) := by
      rw [← Finset.sum_mul, FinDist.sum_one, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ((P θ).nonneg y)).trans
          (hle true θ y)
      · rw [h]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ((P φ).nonneg y)).trans
          (hle false φ y)

end MathEconLib.Decision
