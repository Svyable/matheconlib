/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.DiscountedBeliefState

/-!
# Discounted infinite-horizon regressions

The limit of the posterior-state recursion is the exact infinite-horizon optimum over
history-dependent policies, a stationary posterior policy attains it, and it is the unique
bounded fixed point of a contraction.
-/

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal
open MathEconLib.DynamicProgramming.BeliefState

variable {X A Y : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y]

example (P : Model X A Y) (β : ℝ≥0) (hβ : (β : ℝ) < 1) {R : ℝ}
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) :
    IsGreatest {v | ∃ σ : List (A × Y) → FinDist A, P.Feasible σ ∧ v = P.policyLimit β σ b₀}
      (P.beliefLimit β b₀) :=
  P.isGreatest_beliefLimit β hβ hR b₀

example (P : Model X A Y) (β : ℝ≥0) (hβ : (β : ℝ) < 1) {R : ℝ}
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) :
    P.policyLimit β (P.stationaryPosteriorPolicy β b₀) b₀ = P.beliefLimit β b₀ :=
  P.policyLimit_stationaryPosteriorPolicy β hβ hR b₀

example (P : Model X A Y) (β : ℝ≥0) (hβ : (β : ℝ) < 1) {f g : FinDist X → ℝ}
    (hf : P.bellman β f = f) (hg : P.bellman β g = g) {c : ℝ} (hc : ∀ b, |f b - g b| ≤ c) :
    f = g :=
  P.eq_of_bellman_fixed β hβ hf hg hc

#print axioms Model.abs_bellman_sub_le
#print axioms Model.eq_of_bellman_fixed
#print axioms Model.abs_beliefValue_sub_beliefLimit_le
#print axioms Model.bellman_beliefLimit
#print axioms Model.policyLimit_le_beliefLimit
#print axioms Model.policyLimit_stationaryPosteriorPolicy
#print axioms Model.isGreatest_beliefLimit
#print axioms Model.beliefLimit_sub_policyValue_posteriorPolicy_le
