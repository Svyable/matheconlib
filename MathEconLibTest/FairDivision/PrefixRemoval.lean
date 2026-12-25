/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.FairDivision

namespace FairDivisionPrefixRemovalTest

open MathEconLib.FairDivision

abbrev goods : Finset (Fin 4) := Finset.univ
abbrev order : Fin goods.card → Fin 2 := fun t ↦ if (t : ℕ) < 2 then 1 else 0
abbrev marked : Finset (Fin 4) := {0, 1}

-- Balanced final counts do not certify envy-freeness: the two early picks are the obstruction.
example : prefixTurnCount order 0 4 = prefixTurnCount order 1 4 := by decide +kernel
example : prefixDeficit order 0 1 = 2 := by decide +kernel
example : prefixDeficit (Fin.elim0 : Fin 0 → Fin 2) 0 1 = 0 := by decide +kernel

example (τ : GreedyTrace goods (markedWeight (I := Fin 2) marked) order)
    {R : Finset (Fin 4)} (hR : R ⊆ bundle τ.alloc 1)
    (h : bundleValue (markedWeight (I := Fin 2) marked) 0 (bundle τ.alloc 1 \ R) ≤
      bundleValue (markedWeight (I := Fin 2) marked) 0 (bundle τ.alloc 0)) : 2 ≤ R.card := by
  have hsub : marked ⊆ goods := Finset.subset_univ _
  have h' := τ.card_remove_ge_of_marked hsub 0 1 hR h
  have hdef : prefixTurnCount order 1 marked.card -
      prefixTurnCount order 0 marked.card = 2 := by decide +kernel
  rw [hdef] at h'
  exact h'

example (w : Fin 2 → Fin 4 → ℝ) (hw : NonnegOn goods w)
    (τ : GreedyTrace goods w order) :
    ∃ R ⊆ bundle τ.alloc 1, R.card ≤ 2 ∧
      bundleValue w 0 (bundle τ.alloc 1 \ R) ≤ bundleValue w 0 (bundle τ.alloc 0) := by
  apply τ.exists_removal_of_prefixDeficit_le hw
  decide +kernel

example :
    ¬ (∀ w : Fin 2 → Fin 4 → ℝ, NonnegOn goods w → ∀ τ : GreedyTrace goods w order,
      ∃ R ⊆ bundle τ.alloc 1, R.card ≤ 1 ∧
        bundleValue w 0 (bundle τ.alloc 1 \ R) ≤ bundleValue w 0 (bundle τ.alloc 0)) := by
  rw [← prefixDeficit_le_iff_universal_removal (G := goods) (turn := order) 0 1 1]
  decide +kernel

#print axioms MathEconLib.FairDivision.prefixDeficit_le_iff
#print axioms MathEconLib.FairDivision.exists_prefixDeficit_eq
#print axioms MathEconLib.FairDivision.exists_drop_injOn_turn_le
#print axioms MathEconLib.FairDivision.GreedyTrace.exists_removal_of_prefixDeficit_le
#print axioms MathEconLib.FairDivision.GreedyTrace.marked_pick_iff
#print axioms MathEconLib.FairDivision.GreedyTrace.bundleValue_marked_eq_prefixTurnCount
#print axioms MathEconLib.FairDivision.GreedyTrace.card_remove_ge_of_marked
#print axioms MathEconLib.FairDivision.prefixDeficit_le_iff_universal_removal
end FairDivisionPrefixRemovalTest
