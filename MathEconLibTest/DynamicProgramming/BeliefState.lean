/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.BeliefState

/-!
# Belief-state reduction regressions

The posterior recursion is the best value over all feasible history-dependent policies, a
perfectly observed model recovers the stochastic Bellman operator, a sufficient compression
is lossless, and dropping a perfectly informative signal loses value.
-/

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal
open MathEconLib.DynamicProgramming.BeliefState

example {X A Y : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y]
    (P : Model X A Y) (β : ℝ≥0) (N : ℕ) (b₀ : FinDist X) :
    IsGreatest {v | ∃ σ, P.Feasible σ ∧ v = b₀.expect (P.policyValue β σ N [])}
      (P.beliefValue β N b₀) :=
  P.isGreatest_beliefValue β N b₀

example {X A Y : Type*} [Fintype X] [Fintype Y] (P : Model X A Y) (β : ℝ≥0) (n : ℕ)
    (b : FinDist X) : P.beliefValue β n b = P.massValue β n b.pmf :=
  P.beliefValue_eq_massValue β n b

example : Dropped.blind.massValue 1 2 Dropped.half <
    Dropped.model.massValue 1 2 Dropped.half := by
  obtain ⟨h0, h1⟩ := Dropped.droppedSignal_value
  rw [h0]
  exact lt_of_lt_of_le one_half_pos h1

#print axioms Model.beliefValue_eq_massValue
#print axioms Model.policyValue_le_beliefValue
#print axioms Model.policyValue_posteriorPolicy
#print axioms Model.isGreatest_beliefValue
#print axioms Model.beliefValue_ofObserved
#print axioms Model.compress_beliefValue_le
#print axioms Model.compress_beliefValue_eq
#print axioms mergeLoss_eq_zero_iff
#print axioms Dropped.droppedSignal_value
