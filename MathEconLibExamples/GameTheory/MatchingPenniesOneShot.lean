/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.OneShotDeviation
public import MathEconLibExamples.GameTheory.MatchingPenniesPayoffStream

/-!
# Repeated matching pennies: no history-dependent deviation gains

Smallest client of the one-shot deviation principle
(`MathEconLib.GameTheory.Stochastic.OneShotDeviation`). In repeated matching pennies, built as
a one-state game on the #991 payoff-stream interface, the stationary uniform profile admits no
profitable unilateral deviation by either player, at any history and for any discount factor
`0 ≤ β < 1`, even when the deviation conditions on the whole past.

The proof checks one inequality per player (the state is unique): against a uniform opponent
every admissible mixed action earns `0` in the stage game, and the continuation value is `0`.
The certificate of `deviationGainBound_stationary` then rules out all history-dependent
deviations at once.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.MatchingPenniesOneShot

open MathEconLibExamples.GameTheory.MatchingPennies
open MathEconLibExamples.GameTheory.MatchingPenniesPayoffStream

/-- Against a uniform opponent, every mixed action earns `0` in matching pennies. -/
theorem payoff_update_uniform (i : Fin 2) (d : FinDist (Fin 2)) :
    matchingPennies.finiteExpectedPayoff i (Function.update uniformProfile i d) = 0 := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [expectedPayoff_p0_closed]
    simp [headsBias, uniformProfile, uniformAction]
  · rw [expectedPayoff_p1_closed]
    simp [headsBias, uniformProfile, uniformAction]

/-- The uniform stationary profile has discounted value `0` at every state. -/
private lemma discounted_uniform_zero' {l : ℝ} (i : Fin 2) (s : Unit) :
    Stochastic.discounted
      (mpGame.stream s (Stochastic.stationary Act uniformStationary) i) l = 0 := by
  cases s
  exact discounted_uniform_zero i

/-- **No history-dependent deviation gains.** In repeated matching pennies, for every discount
factor `0 ≤ β < 1`, no player can gain from any unilateral deviation from the stationary uniform
profile, whatever the deviation conditions on, at any history. -/
theorem uniform_deviationGainBound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (i : Fin 2) :
    mpGame.DeviationGainBound β (Stochastic.stationary Act uniformStationary) i 0 := by
  have h := mpGame.deviationGainBound_stationary (ε := 0) hβ0 hβ1 uniformStationary i
    fun s d ↦ by
      simp only [discounted_uniform_zero', zero_div, FinDist.expect_const, mul_zero, add_zero]
      have hpay : (FinDist.productD (Function.update (uniformStationary s) i d)).expect
          (fun a ↦ (mpGame.stageGame s).payoff i a) =
            matchingPennies.finiteExpectedPayoff i (Function.update uniformProfile i d) := by
        rw [StrategicGame.finiteExpectedPayoff_eq_sum, FinDist.expect_eq_sum]
        rfl
      rw [hpay, payoff_update_uniform]
  rwa [zero_div] at h

end MathEconLibExamples.GameTheory.MatchingPenniesOneShot
