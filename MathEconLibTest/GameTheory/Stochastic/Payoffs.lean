/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public payoff-stream interface

Import only the library umbrella, so the checks cannot supply a missing
public export. These examples pin the public signatures of the
state-dependent payoff-stream interface (`Stochastic.Payoffs`): the joint
law, the stream recursion for every profile, the uniform stage bound, the
discounted step recursion, the stationary divided step form, and the UG2
deviation characterization. Axiom prints for the three headline theorems
follow the repo pattern (standard three axioms only).
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.Stochastic.Payoffs

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  (A : S → I → Type*) [∀ s i, Fintype (A s i)]

/-- The joint law is the independent product of the profile's action laws. -/
example (σ : Stochastic.Profile A) (h : Stochastic.History A) (s : S) :
    Stochastic.jointLaw A σ h s =
      FinDist.productD (fun i ↦ σ i h s) :=
  rfl

/-- UG2: differing from `σ` in at most coordinate `i` is being a unilateral
deviation at `i`. -/
example (σ τ : Stochastic.Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ, τ = Function.update σ i ρ :=
  Stochastic.deviation_iff

/-- The stream recursion holds for every profile. -/
example (G : Stochastic.Game A) (s : S) (σ : Stochastic.Profile A) (i : I)
    (t : ℕ) :
    G.stream s σ i (t + 1) =
      (Stochastic.jointLaw A σ [] s).expect fun a ↦
        (G.transition s a).expect fun s' ↦
          G.stream s' (Stochastic.Profile.after A σ [] s a) i t :=
  G.stream_succ s σ i t

/-- A uniform bound on stage payoffs exists. -/
example (G : Stochastic.Game A) :
    ∃ B : ℝ, ∀ (t : ℕ) (h : Stochastic.History A) (s : S)
      (σ : Stochastic.Profile A) (i : I), |G.stage t h s σ i| ≤ B :=
  G.stage_bound

/-- The discounted series of any stream has the discounted value as its
sum, for `0 < l ≤ 1`. -/
example (G : Stochastic.Game A) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (σ : Stochastic.Profile A) (i : I) :
    HasSum (fun t ↦ l * (1 - l) ^ t * G.stream s σ i t)
      (Stochastic.discounted (G.stream s σ i) l) :=
  G.hasSum_discounted hl0 hl1 s σ i

/-- The discounted step recursion holds for every profile. -/
example (G : Stochastic.Game A) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (σ : Stochastic.Profile A) (i : I) :
    Stochastic.discounted (G.stream s σ i) l =
      l * (Stochastic.jointLaw A σ [] s).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect fun s' ↦
            Stochastic.discounted
              (G.stream s' (Stochastic.Profile.after A σ [] s a) i) l / l :=
  G.discounted_step hl0 hl1 s σ i

/-- The divided stationary step form: normalized discounted value equals
its own step. -/
example (G : Stochastic.Game A) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (s : S) (i : I) :
    Stochastic.discounted (G.stream s (Stochastic.stationary A x) i) l / l =
      (FinDist.productD (x s)).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect fun s' ↦
            Stochastic.discounted
              (G.stream s' (Stochastic.stationary A x) i) l / l :=
  G.discounted_stationary_divided hl0 hl1 x s i

#print axioms Stochastic.Game.stream_succ
#print axioms Stochastic.Game.discounted_step
#print axioms Stochastic.Game.discounted_stationary_divided

end MathEconLibTest.GameTheory.Stochastic.Payoffs
