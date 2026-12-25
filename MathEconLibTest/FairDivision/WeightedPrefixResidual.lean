/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.FairDivision.Indivisible.WeightedPrefixResidual
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace FairDivisionWeightedPrefixTest
open MathEconLib.FairDivision

abbrev goods : Finset (Fin 4) := Finset.univ
abbrev order : Fin goods.card → Fin 2 := fun t ↦ if (t : ℕ) < 2 then 1 else 0
abbrev marked : Finset (Fin 4) := {0, 1}

private theorem countTable :
    prefixTurnCount order 0 0 = 0 ∧ prefixTurnCount order 0 1 = 0 ∧
    prefixTurnCount order 0 2 = 0 ∧ prefixTurnCount order 0 3 = 1 ∧
    prefixTurnCount order 0 4 = 2 ∧ prefixTurnCount order 1 0 = 0 ∧
    prefixTurnCount order 1 1 = 1 ∧ prefixTurnCount order 1 2 = 2 ∧
    prefixTurnCount order 1 3 = 2 ∧ prefixTurnCount order 1 4 = 2 := by decide +kernel

private theorem control : weightedPrefixResidual order 0 1 2 1 1 = 1 := by
  rcases countTable with ⟨i0, i1, i2, i3, i4, j0, j1, j2, j3, j4⟩
  apply le_antisymm
  · obtain ⟨n, hn, he⟩ := exists_weightedPrefixResidual_eq order 0 1 2 1 1
    rw [← he]
    have hn' : n ≤ 4 := by simpa [goods] using hn
    interval_cases n <;> norm_num [weightedPrefixGap, i0, i1, i2, i3, i4, j0, j1, j2, j3, j4]
  · have h := weightedPrefixGap_le_residual order 0 1 2 1 1 2 (by decide +kernel)
    have hgap : weightedPrefixGap order 0 1 2 1 1 2 = 1 := by
      norm_num [weightedPrefixGap, i2, j2]
    rw [hgap] at h
    exact h

example (w : Fin 2 → Fin 4 → ℝ) (hw : NonnegOn goods w)
    (hu : ∀ a g, g ∈ goods → w a g ≤ 1) (τ : GreedyTrace goods w order) :
    ∃ R ⊆ bundle τ.alloc 1, R.card ≤ 1 ∧
      max 0 (bundleValue w 0 (bundle τ.alloc 1 \ R) / 1 -
        bundleValue w 0 (bundle τ.alloc 0) / 2) ≤ 1 := by
  have h := τ.exists_weighted_removal_residual_le hw hu 0 1
    (wi := 2) (wj := 1) zero_lt_one 1
  rw [control] at h
  exact h

example (τ : GreedyTrace goods (markedWeight (I := Fin 2) marked) order)
    {R : Finset (Fin 4)} (hR : R ⊆ bundle τ.alloc 1) (hk : R.card ≤ 1) :
    (1 : ℝ) ≤ max 0 (bundleValue (markedWeight (I := Fin 2) marked) 0
      (bundle τ.alloc 1 \ R) / 1 - bundleValue (markedWeight (I := Fin 2) marked) 0
        (bundle τ.alloc 0) / 2) := by
  have h := GreedyTrace.marked_weighted_residual_ge (wi := 2) (wj := 1) 0 1
    zero_lt_one 1 (Finset.subset_univ marked : marked ⊆ goods) τ hR hk
  have hc : marked.card = 2 := by decide +kernel
  rw [hc] at h
  rcases countTable with ⟨_, _, i2, _, _, _, _, j2, _, _⟩
  have hgap : weightedPrefixGap order 0 1 2 1 1 2 = 1 := by
    norm_num [weightedPrefixGap, i2, j2]
  rw [hgap] at h
  exact h

#print axioms MathEconLib.FairDivision.sum_mul_le_of_signedPrefix
#print axioms MathEconLib.FairDivision.weightedPrefixGap_le_residual
#print axioms MathEconLib.FairDivision.exists_weightedPrefixResidual_eq
#print axioms MathEconLib.FairDivision.GreedyTrace.exists_weighted_removal_residual_le
#print axioms MathEconLib.FairDivision.GreedyTrace.marked_weighted_residual_ge
#print axioms MathEconLib.FairDivision.weightedPrefixResidual_le_iff_universal
#print axioms MathEconLib.FairDivision.weightedPrefixResidual_one
end FairDivisionWeightedPrefixTest
