/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.TwoSidedObservedStability

/-! # A minimal incompatible set of pair observations -/

@[expose] public section

namespace MathEconLib.Examples.Matching.ObservedStability

open MathEconLib.Matching MathEconLib.Matching.ObservedContractRejections

open Finset

/-- Pair observations on the three non-incumbent contracts. -/
def triangleMenus : Finset (Finset (Fin 4)) := {{1, 2}, {2, 3}, {1, 3}}

private theorem triangle_characterization (D : Finset (Finset (Fin 4))) (hD : D ⊆ triangleMenus) :
    (∃ M : Market Unit Unit (Fin 4), M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable {0} ∧ ∀ Y ∈ D, M.IndRational (Y : Set (Fin 4))) ↔
    ∃ B ⊆ (univ \ {0} : Finset (Fin 4)), ∀ Y ∈ D, (Y ∩ B).card = 1 := by
  have hp : ∀ Y ∈ triangleMenus, (0 : Fin 4) ∉ Y ∧ Y.card = 2 := by decide
  exact native_pair_stability_iff 0 (D : Set (Finset (Fin 4))) (by decide)
    (fun Y hy => hp Y (hD hy))

/-- The full triangle cannot be explained by a common stable native market. -/
theorem triangle_native_no_profile :
    ¬ ∃ M : Market Unit Unit (Fin 4), M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable {0} ∧ ∀ Y ∈ triangleMenus, M.IndRational (Y : Set (Fin 4)) := by
  rw [triangle_characterization triangleMenus Subset.rfl]
  decide

/-- Removing any one observed pair restores compatibility with a common market. -/
theorem triangle_native_erase (Y : Finset (Fin 4)) (hY : Y ∈ triangleMenus) :
    ∃ M : Market Unit Unit (Fin 4), M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable {0} ∧ ∀ Z ∈ triangleMenus.erase Y, M.IndRational (Z : Set (Fin 4)) := by
  apply (triangle_characterization _ (erase_subset _ _)).mpr
  have h : ∀ W ∈ triangleMenus,
      ∃ B ⊆ (univ \ {0} : Finset (Fin 4)),
        ∀ Z ∈ triangleMenus.erase W, (Z ∩ B).card = 1 := by decide
  exact h Y hY

end MathEconLib.Examples.Matching.ObservedStability
