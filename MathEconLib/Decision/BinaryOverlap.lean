/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BinaryLoss
public import Mathlib.Analysis.Real.Sqrt

/-!
# Overlap bounds for the cost of pooling binary decisions

Apply the classical fidelity inequalities (Fuchs and van de Graaf, 1999) to the
payoff gains on opposite sides of a decision. These weights need neither normalization
nor equal totals. Pooling can only increase their square-root overlap.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-- Bhattacharyya coefficient of two finite weight vectors, without normalization. -/
noncomputable def gainOverlap (a b : Y → ℝ) : ℝ :=
  ∑ y, √(a y) * √(b y)

/-- A common stochastic reporting rule can only increase overlap. -/
theorem gainOverlap_le_garble (a b : Y → ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (M : Y → FinDist Z) :
    gainOverlap a b ≤ gainOverlap (fun z ↦ ∑ y, (M y).pmf z * a y)
      (fun z ↦ ∑ y, (M y).pmf z * b y) := by
  calc
    _ = ∑ z, ∑ y, (M y).pmf z * (√(a y) * √(b y)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, FinDist.sum_one, one_mul, gainOverlap]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      refine le_trans (le_of_eq ?_) (Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun y ↦ mul_nonneg ((M y).nonneg z) (ha y))
        (fun y ↦ mul_nonneg ((M y).nonneg z) (hb y)))
      apply Finset.sum_congr rfl
      intro y _
      rw [Real.sqrt_mul ((M y).nonneg z), Real.sqrt_mul ((M y).nonneg z),
        mul_mul_mul_comm, Real.mul_self_sqrt ((M y).nonneg z)]

/-- The loss is at most the overlap. Conversely the squared overlap is at most
the loss times the remaining gain. Both bounds allow zero weights. -/
theorem gainOverlap_bounds (a b : Y → ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let L := ∑ y, min (a y) (b y)
    L ≤ gainOverlap a b ∧ gainOverlap a b ^ 2 ≤ L * ((∑ y, (a y + b y)) - L) := by
  let f := fun y ↦ min (a y) (b y)
  let g := fun y ↦ max (a y) (b y)
  have hf : ∀ y, 0 ≤ f y := fun y ↦ le_min (ha y) (hb y)
  have hg : ∀ y, 0 ≤ g y := fun y ↦ (ha y).trans (le_max_left _ _)
  have he : gainOverlap a b = gainOverlap f g := by
    apply Finset.sum_congr rfl
    intro y _
    rcases le_total (a y) (b y) with h | h
    · simp only [f, g, min_eq_left h, max_eq_right h]
    · simp only [f, g, min_eq_right h, max_eq_left h, mul_comm]
  dsimp only
  rw [he]
  constructor
  · apply Finset.sum_le_sum
    intro y _
    exact (Real.mul_self_sqrt (hf y)).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (min_le_max _ _)) (Real.sqrt_nonneg _))
  · have hs : (∑ y, (a y + b y)) - (∑ y, min (a y) (b y)) = ∑ y, g y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ sub_eq_of_eq_add (max_add_min _ _).symm
    rw [hs]
    have hn : 0 ≤ gainOverlap f g := Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h := pow_le_pow_left₀ hn (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ ↦ hf y),
      Real.sq_sqrt (Finset.sum_nonneg fun y _ ↦ hg y)] at h

/-- Payoff gain from selecting action `i` on the fine reports sent to `z`. -/
noncomputable def pooledGain (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) (i : Bool) (z : Z) : ℝ :=
  ∑ y, (M y).pmf z * max (signalPayoff π P u y i - signalPayoff π P u y (!i)) 0

/-- Two-sided control of the value lost by pooling, in payoff units. -/
theorem decisionValue_garble_overlap_bounds (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) :
    let L := decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u
    let a := pooledGain π P u M true
    let b := pooledGain π P u M false
    L ≤ gainOverlap a b ∧ gainOverlap a b ^ 2 ≤ L * ((∑ z, (a z + b z)) - L) := by
  have h (i : Bool) (z : Z) : 0 ≤ pooledGain π P u M i z :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((M y).nonneg z) (le_max_right _ _)
  dsimp only
  rw [decisionValue_sub_garble_eq_sum_min]
  exact gainOverlap_bounds _ _ (h true) (h false)

end MathEconLib.Decision
