/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public one-shot deviation interface

Import only the library umbrella, so the checks cannot supply a missing public export. These
examples pin the public signatures of `Stochastic.OneShotDeviation` on the #991 payoff-stream
types, and run the stationary specialization as a regression: the #991 stationary divided step
form (`discounted_stationary_divided`, at first-stage weight `1 - β`) is re-derived from the
one-shot machinery, without using that theorem.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.Stochastic.OneShotDeviation

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  (A : S → I → Type*) [∀ s i, Fintype (A s i)]

/-- The approximation certificate, against arbitrary history-dependent deviations. -/
example (G : Stochastic.Game A) {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : Stochastic.Profile A) (i : I)
    (hos : ∀ (h : Stochastic.History A) (s : S) (d : FinDist (A s i)),
      G.oneShot β σ i h s d ≤ G.value β σ h s i + ε)
    (ρ : Stochastic.Strategy A i) (h : Stochastic.History A) (s : S) :
    G.value β (Function.update σ i ρ) h s i ≤ G.value β σ h s i + ε / (1 - β) :=
  G.deviationGainBound_of_oneShot hβ0 hβ1 hos ρ h s

/-- The exact one-shot deviation principle. -/
example (G : Stochastic.Game A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : Stochastic.Profile A) (i : I) :
    G.DeviationGainBound β σ i 0 ↔ G.OneShotGainBound β σ i 0 :=
  G.deviationGainBound_zero_iff hβ0 hβ1

/-- The Bellman recursion of the value holds at every history. -/
example (G : Stochastic.Game A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (σ : Stochastic.Profile A) (h : Stochastic.History A) (s : S) (i : I) :
    G.value β σ h s i = (Stochastic.jointLaw A σ h s).expect fun a ↦
      (G.stageGame s).payoff i a +
        β * (G.transition s a).expect fun s' ↦ G.value β σ (⟨s, a⟩ :: h) s' i :=
  G.value_eq hβ0 hβ1 σ h s i

/-- Regression: the #991 stationary divided step form at first-stage weight `1 - β`, derived
from `oneShot_self` and `oneShot_stationary` rather than from
`discounted_stationary_divided`. -/
example (G : Stochastic.Game A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (s : S) (i : I) :
    Stochastic.discounted (G.stream s (Stochastic.stationary A x) i) (1 - β) / (1 - β) =
      (FinDist.productD (x s)).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - (1 - β)) *
          (G.transition s a).expect fun s' ↦
            Stochastic.discounted
              (G.stream s' (Stochastic.stationary A x) i) (1 - β) / (1 - β) := by
  rw [sub_sub_cancel, ← G.value_nil_eq_discounted hβ1,
    ← G.oneShot_self hβ0 hβ1 (Stochastic.stationary A x) i [] s, G.oneShot_stationary hβ1]
  rw [show Function.update (x s) i (Stochastic.stationary A x i [] s) = x s from
    Function.update_eq_self i (x s)]

/-- The regression agrees with the #991 theorem itself. -/
example (G : Stochastic.Game A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (s : S) (i : I) :
    Stochastic.discounted (G.stream s (Stochastic.stationary A x) i) (1 - β) / (1 - β) =
      (FinDist.productD (x s)).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - (1 - β)) *
          (G.transition s a).expect fun s' ↦
            Stochastic.discounted
              (G.stream s' (Stochastic.stationary A x) i) (1 - β) / (1 - β) :=
  G.discounted_stationary_divided (by linarith) (by linarith) x s i

/-- Falsifier: no certificate constant below `ε / (1 - β)` is valid. -/
example {β ε c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 ≤ ε) (hc : c < ε / (1 - β)) :
    (Stochastic.Falsifier.bonusGame ε).OneShotGainBound β (Stochastic.Falsifier.always false)
        () ε ∧
      ¬ (Stochastic.Falsifier.bonusGame ε).DeviationGainBound β
        (Stochastic.Falsifier.always false) () c :=
  ⟨(Stochastic.Falsifier.bonusGame_sharp hβ0 hβ1 hε).1,
    Stochastic.Falsifier.not_deviationGainBound hβ0 hβ1 hε hc⟩

#print axioms Stochastic.Game.deviationGainBound_of_oneShot
#print axioms Stochastic.Game.deviationGainBound_zero_iff
#print axioms Stochastic.Game.deviationGainBound_stationary
#print axioms Stochastic.Falsifier.not_deviationGainBound

end MathEconLibTest.GameTheory.Stochastic.OneShotDeviation
