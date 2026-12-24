/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public stochastic continuation interface

Import only the library umbrella, so a missing public export cannot be supplied by a test
or example. These checks pin the signatures of the induced mixed transition row and the
discounted continuation identities for two players, arbitrary statewise action types and a
real discount parameter.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLibTest.GameTheory.StochasticContinuationPublicImport

universe u v

variable {S : Type u} [Fintype S]
variable {A : S → Fin 2 → Type v} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ)

/-- The induced transition row is available for arbitrary statewise action types. -/
example (s : S) : FinDist S :=
  StrategicGame.mixedTransitionRow P σ s

/-- Continuation under the induced row is iterated finite expectation. -/
example (s : S) (v : S → ℝ) :
    (StrategicGame.mixedTransitionRow P σ s).expect v =
      (FinDist.productD (σ s)).expect (fun a ↦ (P s a).expect v) :=
  StrategicGame.expect_mixedTransitionRow P σ s v

/-- Discounted immediate and continuation payoffs separate for any real discount parameter. -/
example (s : S) (β : ℝ) (v : S → ℝ) :
    (FinDist.productD (σ s)).expect (fun a ↦ r s a + β * (P s a).expect v) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.expect_discountedContinuation P σ r s β v

/-- The strategic-game adapter gives the same split for each of the two players. -/
example (s : S) (β : ℝ) (v : S → ℝ) (G : StrategicGame (Fin 2) (A s) ℝ) (i : Fin 2)
    (hpay : G.payoff i = fun a ↦ r s a + β * (P s a).expect v) :
    G.finiteExpectedPayoff i (σ s) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.finiteExpectedPayoff_eq_discountedContinuation P σ r s β v G i hpay

end MathEconLibTest.GameTheory.StochasticContinuationPublicImport
