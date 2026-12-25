/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.FairDivision.ExactRanking

open MathEconLib.FairDivision

-- At equal real values a tie between singleton bundles must survive compression.
example (x : ℝ) (hx : 0 ≤ x) :
    ∃ z : Bool → ℕ, (∀ g, z g < 10) ∧ z false = z true := by
  obtain ⟨z, hz, he⟩ := exact_ranking (fun _ : Bool ↦ x) (fun _ ↦ hx)
  refine ⟨z, ?_, ?_⟩
  · simpa [weightLimit] using hz
  · have h₁ := he {false} {true}
    have h₂ := he {true} {false}
    simp only [value, Finset.sum_singleton, lt_self_iff_false, false_iff, not_lt] at h₁ h₂
    exact le_antisymm h₂ h₁

-- Exact representation must allow zero. A positive ticket would break this tie.
example : ∃ z : Unit → ℕ, z () = 0 ∧ ∀ s t, value (fun _ ↦ (0 : ℝ)) s <
    value (fun _ ↦ 0) t ↔ (∑ g ∈ s, z g) < ∑ g ∈ t, z g := by
  obtain ⟨z, _, he⟩ := exact_ranking (fun _ : Unit ↦ 0) (fun _ ↦ le_rfl)
  refine ⟨z, ?_, he⟩
  simpa [value] using he ∅ {()}
