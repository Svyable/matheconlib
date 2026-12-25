/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

open MathEconLib.Probability

noncomputable section

-- The bound needs only positive-mass states, even if off-support payoffs
-- are arbitrarily far outside the interval.
example (t : ℝ) :
    (FinDist.pure (0 : Fin 2)).expect
      (fun a => Real.exp (t * ((if a = 0 then (0 : ℝ) else 100) -
        (FinDist.pure (0 : Fin 2)).expect (fun b => if b=0 then (0 : ℝ) else 100)))) ≤
      Real.exp (((0-0)/2 : ℝ)^2 * t^2/2) := by
  apply FinDist.expect_exp_centered_le
  intro a ha
  have h : a=0 := by simpa [FinDist.support_pure] using ha
  subst a
  simp

-- Two competing policies have state-dependent differences in [-1,1].
-- The theorem needs no independence of their payoffs.
example (d : FinDist (Fin 2)) (h : 0 ≤ d.expect (fun a => if a=0 then (1 : ℝ) else -1)) :
    d.probEvent {a | (if a=0 then (1 : ℝ) else -1) ≤ 0} ≤
      Real.exp (-2*(d.expect (fun a => if a=0 then (1 : ℝ) else -1))^2/(1-(-1))^2) := by
  apply FinDist.probEvent_payoff_reversal_le
  · intro a _
    split_ifs <;> norm_num
  · norm_num
  · exact h

#print axioms MathEconLib.Probability.FinDist.expect_exp_centered_le
#print axioms MathEconLib.Probability.FinDist.probEvent_ge_le_exp_moment
#print axioms MathEconLib.Probability.FinDist.probEvent_upper_tail_bounded
#print axioms MathEconLib.Probability.FinDist.probEvent_payoff_reversal_le
