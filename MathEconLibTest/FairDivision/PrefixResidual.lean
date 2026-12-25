/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.FairDivision.Indivisible.PrefixResidual

namespace FairDivisionPrefixResidualTest
open MathEconLib.FairDivision

abbrev goods : Finset (Fin 4) := Finset.univ
abbrev order : Fin goods.card → Fin 2 := fun t ↦ if (t : ℕ) < 2 then 1 else 0
abbrev marked : Finset (Fin 4) := {0, 1}

/-- With two early picks but only one permitted deletion, residual envy is at least one. -/
example (τ : GreedyTrace goods (markedWeight (I := Fin 2) marked) order)
    {R : Finset (Fin 4)} (hR : R ⊆ bundle τ.alloc 1) (hcard : R.card ≤ 1) :
    (1 : ℝ) ≤ max 0 (bundleValue (markedWeight (I := Fin 2) marked) 0
      (bundle τ.alloc 1 \ R) - bundleValue (markedWeight (I := Fin 2) marked) 0
        (bundle τ.alloc 0)) := by
  have hsub : marked ⊆ goods := Finset.subset_univ _
  have hmax : prefixTurnCount order 1 marked.card - prefixTurnCount order 0 marked.card =
      prefixDeficit order 0 1 := by decide +kernel
  have h := GreedyTrace.marked_residual_ge 0 1 1 hsub hmax τ hR hcard
  have he : prefixDeficit order 0 1 - 1 = 1 := by decide +kernel
  rw [he, Nat.cast_one] at h
  exact h

example (w : Fin 2 → Fin 4 → ℝ) (hw : NonnegOn goods w)
    (hu : ∀ a g, g ∈ goods → w a g ≤ 1) (τ : GreedyTrace goods w order) :
    ∃ R ⊆ bundle τ.alloc 1, R.card ≤ 1 ∧ max 0 (bundleValue w 0 (bundle τ.alloc 1 \ R) -
      bundleValue w 0 (bundle τ.alloc 0)) ≤ 1 := by
  have h := τ.exists_removal_residual_le hw hu 0 1 1
  have he : prefixDeficit order 0 1 - 1 = 1 := by decide +kernel
  rw [he, Nat.cast_one] at h
  exact h

#print axioms MathEconLib.FairDivision.GreedyTrace.exists_removal_residual_le
#print axioms MathEconLib.FairDivision.GreedyTrace.marked_residual_ge
#print axioms MathEconLib.FairDivision.prefixResidual_le_iff_universal
end FairDivisionPrefixResidualTest
