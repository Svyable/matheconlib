/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Finite-player continuation interface

Check the four signatures through the library umbrella with state- and player-dependent actions.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLibTest.GameTheory.StochasticContinuationPublicImport

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ)

/-- The induced transition row is available for an arbitrary finite player type. -/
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

/-- The strategic-game adapter applies to any finite player type. -/
example (s : S) (β : ℝ) (v : S → ℝ) (G : StrategicGame I (A s) ℝ) (i : I)
    (hpay : G.payoff i = fun a ↦ r s a + β * (P s a).expect v) :
    G.finiteExpectedPayoff i (σ s) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.finiteExpectedPayoff_eq_discountedContinuation P σ r s β v G i hpay

end MathEconLibTest.GameTheory.StochasticContinuationPublicImport

end
