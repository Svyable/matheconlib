/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.MenuLoss
public import MathEconLib.Decision.Reconstruction
import Mathlib.Tactic.Linarith

/-!
# From midpoint tests to a common decoder

Combine the report-menu maximum with the fixed-prior randomization criterion.
A single decoder has error bounded by the ordered midpoint sum. When all
tests preserve value it reconstructs each positive-prior row exactly.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Nonempty Y]

/-- A single decoder attains the directed menu loss. -/
theorem exists_reconstructionError_eq_menuLoss (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, reconstructionError π P Q K = menuLoss π P Q := by
  obtain ⟨K, v, hv, he⟩ := exists_reconstructionError_eq_decisionValue_sub π P Q
  obtain ⟨w, hw, hw'⟩ := menuLoss_attained π P Q
  refine ⟨K, le_antisymm (he.trans_le (decisionValue_sub_le_menuLoss π P Q v ?_))
    (hw'.symm.trans_le (decisionValue_sub_le_reconstructionError π P Q K w hw))⟩
  intro a b t
  have ha : 0 ≤ v a t := hv.1 a t
  have hb : 0 ≤ v b t := hv.1 b t
  have ha' : v a t ≤ 1 := hv.2 a t
  have hb' : v b t ≤ 1 := hv.2 b t
  rw [abs_le]
  constructor <;> linarith

/-- Ordered binary losses bound the mean error of one randomized decoder. -/
theorem exists_reconstructionError_le_sum_midpointTests [DecidableEq Θ]
    (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z) :
    ∃ K : Z → FinDist Y, reconstructionError π P (fun t ↦ FinDist.finMixture (P t) M) K ≤
      ∑ x, ∑ y, ∑ t, (decisionValue π P (midpointTest π P t x y) -
        decisionValue π (fun s ↦ FinDist.finMixture (P s) M) (midpointTest π P t x y)) := by
  obtain ⟨K, hK⟩ := exists_reconstructionError_eq_menuLoss π P
    (fun t ↦ FinDist.finMixture (P t) M)
  exact ⟨K, hK.trans_le (menuLoss_le_sum_midpointTests π P M)⟩

/-- If all midpoint tests preserve value, one decoder recovers the original
experiment at every state of positive prior probability. -/
theorem exists_decoder_of_midpointTests [DecidableEq Θ]
    (π : FinDist Θ) (P : Θ → FinDist Y) (M : Y → FinDist Z)
    (h : ∀ t x y, decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) (midpointTest π P t x y) =
      decisionValue π P (midpointTest π P t x y)) :
    ∃ K : Z → FinDist Y, ∀ t, 0 < π.pmf t →
      FinDist.finMixture (FinDist.finMixture (P t) M) K = P t := by
  obtain ⟨K, hK⟩ := exists_reconstructionError_le_sum_midpointTests π P M
  simp only [h, sub_self, Finset.sum_const_zero] at hK
  refine ⟨K, ?_⟩
  intro t ht
  let d := fun s y ↦ |(P s).pmf y - (FinDist.finMixture (FinDist.finMixture (P s) M) K).pmf y|
  have hn (s : Θ) : 0 ≤ π.pmf s * ((∑ y, d s y) / 2) :=
    mul_nonneg (π.nonneg s) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two)
  have hz : π.pmf t * ((∑ y, d t y) / 2) ≤ 0 :=
    (Finset.single_le_sum (fun s _ ↦ hn s) (Finset.mem_univ t)).trans hK
  have hs : (∑ y, d t y) ≤ 0 := by
    have hd := nonpos_of_mul_nonpos_right hz ht
    linarith
  apply FinDist.ext
  intro y
  have hy : d t y ≤ 0 := (Finset.single_le_sum (f := d t)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans hs
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _)))).symm

end MathEconLib.Decision
