/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Distance versus information regressions

Garbling contracts total variation, total variation is the guessing advantage, and the coin and
erasure channel are ranked oppositely by distance and by information.
-/

open MathEconLib.Probability MathEconLib.Decision

noncomputable section

-- Reflexivity: an experiment is a garbling of itself, and the contraction is an equality case.
example (p q : FinDist (Fin 3)) : tvDist p q ≤ tvDist p q :=
  tvDist_le_of_isGarbling (IsGarbling.refl _)

-- Identical signal laws carry no guessing advantage: the guess is a coin flip.
example (p : FinDist (Fin 2)) :
    experimentValue (fun _ => 1 / 2) (binaryExperiment p p) guessPayoff = 1 / 2 := by
  rw [guessValue_binaryExperiment]
  have h : tvDist p p = 0 := by simp [tvDist]
  rw [h]
  norm_num

-- The reversal, in one statement.
example :
    tvDist erasureSignalZero erasureSignalOne < tvDist coinSignalZero coinSignalOne ∧
      binaryMI coinSignalZero coinSignalOne < binaryMI erasureSignalZero erasureSignalOne :=
  ⟨closer_signal_leaks_more.1, closer_signal_leaks_more.2.1⟩

#print axioms MathEconLib.Decision.tvDist_le_of_isGarbling
#print axioms MathEconLib.Decision.guessValue_binaryExperiment
#print axioms MathEconLib.Decision.binaryMI_coinSignal_lt_erasureSignal
#print axioms MathEconLib.Decision.closer_signal_leaks_more
#print axioms MathEconLib.Decision.guessValue_erasureSignal_lt_coinSignal
