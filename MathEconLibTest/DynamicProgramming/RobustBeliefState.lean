/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.RobustBeliefState

/-!
# Misspecified signal regressions

The misspecified posterior policy loses at most twice the evaluation gap, uniformly in the
horizon when discounted, and the support condition cannot be dropped at a single cell.
-/

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal
open MathEconLib.DynamicProgramming.BeliefState

example {X A Y : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y]
    (P : Model X A Y) (β : ℝ≥0) (Q : A → X → FinDist Y) {R ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (hKL : ∀ a ∈ P.menu, ∀ x', FinDist.klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε)
    (N : ℕ) (b₀ : FinDist X) :
    P.beliefValue β N b₀ -
        b₀.expect (P.policyValue β ((P.withSignal Q).posteriorPolicy β N b₀) N []) ≤
      2 * (2 * R * Real.sqrt (ε / 2) * gapWeight β N) :=
  (P.misspecifiedLoss_le β Q hε hR hKL N b₀).2

/-- Zero divergence on every cell means zero loss. -/
example {X A Y : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y]
    (P : Model X A Y) (β : ℝ≥0) {R : ℝ} (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (N : ℕ) (b₀ : FinDist X) :
    P.beliefValue β N b₀ -
        b₀.expect (P.policyValue β ((P.withSignal P.signal).posteriorPolicy β N b₀) N []) ≤ 0 := by
  have h := (P.misspecifiedLoss_le β P.signal le_rfl hR
    (fun a _ x' ↦ by simp [FinDist.klDiv_self]) N b₀).2
  simpa using h

example (n : ℕ) : gapWeight 1 n = n * (n - 1) / 2 := gapWeight_one n

example : 1 / 2 ≤ Dropped.model.beliefValue 1 2 MissedSupport.coin -
    MissedSupport.coin.expect (Dropped.model.policyValue 1
      (MissedSupport.misspecified.posteriorPolicy 1 2 MissedSupport.coin) 2 []) :=
  MissedSupport.missedSupport_loss.2.2

example (r : Bool → Bool → ℝ) (β : ℝ≥0) (n : ℕ) (b : FinDist Bool) :
    ((Unreachable.model r).compress Unreachable.blindKernel).beliefValue β n b =
      (Unreachable.model r).beliefValue β n b :=
  Unreachable.lossless_not_sufficient.1 r β n b

#print axioms Model.abs_policyValue_withSignal_sub_le
#print axioms Model.misspecifiedLoss_le
#print axioms Model.misspecifiedLoss_le_discounted
#print axioms gapWeight_one
#print axioms MissedSupport.missedSupport_loss
#print axioms Unreachable.lossless_not_sufficient
