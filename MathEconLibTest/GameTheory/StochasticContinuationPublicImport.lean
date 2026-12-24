/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public stochastic continuation interface

Import only the library umbrella and pin all four continuation declarations
for state-dependent action families and the two-player type.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLibTest.GameTheory.StochasticContinuationPublicImport

variable {S : Type*} [Fintype S]
variable {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ)

/-- The induced transition row is available with state-dependent action sets. -/
example (s : S) : FinDist S :=
  StrategicGame.mixedTransitionRow P σ s

/-- Continuation under the induced row is iterated finite expectation. -/
example (s : S) (v : S → ℝ) :
    (StrategicGame.mixedTransitionRow P σ s).expect v =
      (FinDist.productD (σ s)).expect (fun a ↦ (P s a).expect v) :=
  StrategicGame.expect_mixedTransitionRow P σ s v

/-- Discounted immediate and continuation payoffs separate under the mixed profile. -/
example (s : S) (β : ℝ) (v : S → ℝ) :
    (FinDist.productD (σ s)).expect (fun a ↦ r s a + β * (P s a).expect v) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.expect_discountedContinuation P σ r s β v

/-- The strategic-game adapter uses the same action-conditioned continuation payoff. -/
example (s : S) (β : ℝ) (v : S → ℝ) (G : StrategicGame (Fin 2) (A s) ℝ) (i : Fin 2)
    (hpay : G.payoff i = fun a ↦ r s a + β * (P s a).expect v) :
    G.finiteExpectedPayoff i (σ s) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.finiteExpectedPayoff_eq_discountedContinuation P σ r s β v G i hpay

end MathEconLibTest.GameTheory.StochasticContinuationPublicImport

end
