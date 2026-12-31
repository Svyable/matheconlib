/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact two-state regression for the minimization-side robust comparison.
The two admissible rows are deterministic distortions; this is not an
entropy penalty fixture. The eventual Gibbs row instantiation is separate. -/

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.RectangularRobustEvaluation

noncomputable section

namespace MathEconLibTest.RectangularRobustEvaluation

private def r (s : Bool) : ℝ := if s then 1 else 0
private def P (_ : Bool) : FinDist Bool := FinDist.pure true
private def T (v : Bool → ℝ) (s : Bool) : ℝ :=
  r s + (1 / 2 : ℝ) * min (v false) (v true)
private def V (s : Bool) : ℝ := if s then 1 else 0
private def v (_ : Bool) : ℝ := 2
private def J (s : Bool) : ℝ := if s then 2 else 1

private theorem dominates (x : Bool → ℝ) (s : Bool) :
    T x s ≤ rowStep P r (1 / 2 : ℝ) x s := by
  simp only [T, rowStep, P, FinDist.expect_pure]
  linarith only [min_le_right (x false) (x true)]

private theorem value_fixed (s : Bool) : T V s = V s := by
  cases s <;> norm_num [T, r, V]

private theorem evaluation_fixed (s : Bool) :
    rowStep P r (1 / 2 : ℝ) J s = J s := by
  cases s <;> norm_num [rowStep, P, r, J, FinDist.expect_pure]

private theorem selected_row (s : Bool) :
    rowStep P r (1 / 2 : ℝ) v s = T v s := by
  cases s <;> norm_num [rowStep, P, r, T, v, FinDist.expect_pure]

private theorem initial_upper (s : Bool) : T v s ≤ v s := by
  cases s <;> norm_num [T, r, v]

example : ∀ s, V s ≤ J s ∧ J s ≤ T v s ∧ T J s ≤ J s :=
  improvement_sandwich T P r (by norm_num) (by norm_num)
    dominates value_fixed evaluation_fixed selected_row initial_upper

-- The upper certificate may be strictly ABOVE the robust fixed point.
-- Reversing the inequality would be false.
example : V false < J false := by norm_num [V, J]

-- Zero discount comparison remains valid without any strict positivity premise.
example (u w : Bool → ℝ)
    (hu : ∀ s, u s ≤ r s) (hw : ∀ s, r s ≤ w s) :
    ∀ s, u s ≤ w s := by
  apply rowStep_comparison P r (β := 0) (by norm_num) (by norm_num)
  · intro s
    simpa [rowStep] using hu s
  · intro s
    simpa [rowStep] using hw s

end MathEconLibTest.RectangularRobustEvaluation

#print axioms MathEconLib.DynamicProgramming.RectangularRobustEvaluation.rowStep_comparison
#print axioms MathEconLib.DynamicProgramming.RectangularRobustEvaluation.evaluation_upper
#print axioms MathEconLib.DynamicProgramming.RectangularRobustEvaluation.improvement_sandwich
#print axioms MathEconLib.DynamicProgramming.RectangularRobustEvaluation.improvement_error
#print axioms MathEconLib.DynamicProgramming.RectangularRobustEvaluation.evaluation_gap_transport
