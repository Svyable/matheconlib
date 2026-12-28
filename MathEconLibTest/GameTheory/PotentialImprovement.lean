/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.PotentialImprovement
public import Mathlib.Data.Fintype.BigOperators

/-!
# Improvement and restricted potential controls

One player has three ordered actions. The exact potential admits two strict
improvements, attaining the finite-profile bound, and restricted moves can
hide a globally profitable deviation. A flat approximate potential allows
a gain exactly equal to its error tolerance, so the tolerance cannot be
replaced by a smaller one.
-/

@[expose] public section

namespace MathEconLibTest.GameTheory.PotentialImprovement

open MathEconLib.GameTheory StrategicGame

/-- The one-player game with payoff equal to its chosen action. -/
def orderedGame : StrategicGame Unit (fun _ ↦ Fin 3) ℝ :=
  ⟨fun _ a ↦ (a () : ℕ)⟩

/-- The native potential is the player's payoff. -/
theorem orderedGame_exact : orderedGame.IsExactPotential (fun a ↦ (a () : ℝ)) := by
  intro a i s
  rfl

/-- Two strict moves, with three visited profiles, attain the cardinal bound. -/
theorem two_moves_sharp :
    DeviationPath.improvesAbove orderedGame 0 (fun _ ↦ 0) [⟨(), 1⟩, ⟨(), 2⟩] ∧
      ([⟨(), (1 : Fin 3)⟩, ⟨(), (2 : Fin 3)⟩] :
        DeviationPath (fun _ : Unit ↦ Fin 3)).length + 1 =
        Fintype.card (Unit → Fin 3) ∧
      ([⟨(), (1 : Fin 3)⟩, ⟨(), (2 : Fin 3)⟩] :
        DeviationPath (fun _ : Unit ↦ Fin 3)).length <
        Fintype.card (Unit → Fin 3) := by
  have hi : DeviationPath.improvesAbove orderedGame 0 (fun _ ↦ 0) [⟨(), 1⟩, ⟨(), 2⟩] := by
    norm_num [DeviationPath.improvesAbove, orderedGame]
  refine ⟨hi, ?_, DeviationPath.length_lt_card_of_exact orderedGame_exact _ _ hi⟩
  rw [Fintype.card_pi]
  simp

/-- A restricted potential maximum can hide a profitable omitted unilateral
deviation, even in an exact potential game. -/
theorem restricted_not_nash :
    (∀ i : Unit, ∀ s : Fin 3, s ≤ 1 →
      orderedGame.payoff i (Function.update (fun _ ↦ 1) i s) ≤
        orderedGame.payoff i (fun _ ↦ 1)) ∧
    ¬ orderedGame.IsNash (fun _ ↦ 1) := by
  constructor
  · have hc := restricted_gain_le_of_potential (G := orderedGame)
      (φ := fun a ↦ (a () : ℝ)) (δ := 0) (ε := 0) (fun _ ↦ 1)
      (fun _ s ↦ s ≤ 1)
      (fun i s _ ↦ by rw [orderedGame_exact (fun _ ↦ 1) i s, add_zero])
      (fun i s hs ↦ by
        cases i
        simp only [Function.update_self, add_zero]
        exact_mod_cast hs)
    simpa using hc
  · rw [isNash_iff]
    intro h
    have ht := h () (2 : Fin 3)
    norm_num [orderedGame] at ht

/-- The one-player binary game with gain one for moving from false to true. -/
def binaryGame : StrategicGame Unit (fun _ ↦ Bool) ℝ :=
  ⟨fun _ a ↦ if a () then 1 else 0⟩

/-- A flat potential has an everywhere valid unit error certificate, and
a locally maximizing profile can nevertheless have payoff gain exactly one.
The error coefficient cannot be lowered below one in this example. -/
theorem exact_error_threshold :
    (∀ (a : Unit → Bool) (i : Unit) (s : Bool),
      binaryGame.payoff i (Function.update a i s) - binaryGame.payoff i a ≤
        (fun _ : Unit → Bool ↦ (0 : ℝ)) (Function.update a i s) -
          (fun _ : Unit → Bool ↦ (0 : ℝ)) a + 1) ∧
    binaryGame.payoff () (Function.update (fun _ ↦ false) () true) -
      binaryGame.payoff () (fun _ ↦ false) = 1 := by
  constructor
  · intro a i s
    cases i
    cases ha : a () <;> cases s <;> norm_num [binaryGame, ha]
  · norm_num [binaryGame]

/-- Retaining the same action is an allowed move in the native path type.
Replacing strict improvement by weak improvement would allow repeated
vertices even under an exact potential. -/
theorem weak_improvement_repeats :
    orderedGame.payoff () (Function.update (fun _ ↦ (0 : Fin 3)) () 0) =
      orderedGame.payoff () (fun _ ↦ 0) ∧
    ¬ (DeviationPath.vertices (fun _ ↦ (0 : Fin 3))
      ([⟨(), 0⟩] : DeviationPath (fun _ : Unit ↦ Fin 3))).Nodup := by
  constructor
  · simp
  · simp [DeviationPath.vertices]

end MathEconLibTest.GameTheory.PotentialImprovement
