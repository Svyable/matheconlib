/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import Mathlib.Data.Fintype.Card

/-!
# Source-contract regressions for the End-of-Line design

The source conditions suggested by Arthur Ramos in MathEconLib #1023 suffice for
a stronger endpoint guarantee: a non-source vertex fails the predecessor-after-
successor equation. This is finite totality, not a complexity bound. These tests
do not introduce a public game-theory API.
-/

namespace EffectiveBoundaryRegression

/-- A finite self-map with a genuine source cannot have a left inverse everywhere.
The failure can be witnessed away from the source itself. -/
theorem exists_non_source_left_inverse_failure {V : Type*} [Finite V]
    (s p : V → V) (z : V) (hz : s z ≠ z) (hp : p z = z)
    (hs : p (s z) = z) : ∃ v : V, v ≠ z ∧ p (s v) ≠ v := by
  classical
  by_contra h
  have hl : Function.LeftInverse p s := by
    intro v
    by_cases hv : v = z
    · subst v
      exact hs
    · by_contra hn
      exact h ⟨v, hv, hn⟩
  have hsurj : Function.Surjective s := Finite.injective_iff_surjective.mp hl.injective
  obtain ⟨v, hv⟩ := hsurj z
  have hvz : v = z := by
    calc
      v = p (s v) := (hl v).symm
      _ = p z := congrArg p hv
      _ = z := hp
  exact hz (hvz ▸ hv)

/-- The old two-vertex cycle has no loose end. -/
example : Bool.not false ≠ false ∧
    ¬ ∃ v : Bool, v ≠ false ∧
      (Bool.not (Bool.not v) ≠ v ∨ Bool.not (Bool.not v) ≠ v) := by decide

/-- Dropping predecessor-at-source alone permits the old two-cycle. -/
example : Bool.not false ≠ false ∧ Bool.not (Bool.not false) = false ∧
    Bool.not false ≠ false ∧
    ¬ ∃ v : Bool, v ≠ false ∧ Bool.not (Bool.not v) ≠ v := by decide

/-- Dropping inverse agreement on the first step permits a false source. -/
example : (fun _ : Bool => true) false ≠ false ∧
    id false = false ∧ id ((fun _ : Bool => true) false) ≠ false ∧
    ¬ ∃ v : Bool, v ≠ false ∧ id ((fun _ : Bool => true) v) ≠ v := by decide

/-- Dropping the nontrivial first step permits the identity graph. -/
example : id false = false ∧ id (id false) = false ∧
    ¬ ∃ v : Bool, v ≠ false ∧ id (id v) ≠ v := by decide

end EffectiveBoundaryRegression

#print axioms EffectiveBoundaryRegression.exists_non_source_left_inverse_failure
