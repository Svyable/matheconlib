/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.AffineRegret
public import MathEconLib.SingleParameter.Basic

/-!
# Allocation reversals under approximate incentive compatibility

Only deviations to the other type's strategy action enter the bound.
-/

@[expose] public section

namespace MathEconLib.SingleParameterProblem

/-- An allocation drop between two types bounds from below the common error budget
needed to reconcile their choices with type-deviation IC. -/
theorem q_sub_le_of_approximateIC {Action : Type*} (P : SingleParameterProblem Action)
    {s t ε : ℝ} (hst : s < t)
    (hs : P.payoff s (P.strategy t) ≤ P.U s + ε)
    (ht : P.payoff t (P.strategy s) ≤ P.U t + ε) :
    P.q s - P.q t ≤ 2 * ε / (t - s) := by
  apply Choice.slope_sub_le_of_affine_regret (b := -P.payment (P.strategy s))
    (c := -P.payment (P.strategy t)) hst
  · simpa only [U, payoff, q, sub_eq_add_neg] using hs
  · simpa only [U, payoff, q, sub_eq_add_neg] using ht

end MathEconLib.SingleParameterProblem
