/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TotalVariationEndpointError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sharp endpoint-error mass controls

Two disjoint point laws on two outcomes represent competing deterministic
recommendations. A bounded payoff one unit away from the correct endpoint on
one outcome attains the slack/threshold bound. A constant midpoint payoff
instead incurs endpoint error on both outcomes, attaining the total-mass bound.
-/

@[expose] public noncomputable section

open MathEconLib.Probability BigOperators

namespace MathEconLibTest.Probability.TotalVariationEndpointError

/-- A payoff with one erroneous endpoint in the interval [0,2]. -/
def oneBad (x : Fin 2) : ℝ := if x = 0 then 1 else 0

/-- Exact slack and bad mass attain the coefficient one in the tail inequality. -/
theorem slack_sharp :
    (FinDist.pure (0 : Fin 2)).endpointErrorMass (FinDist.pure 1) oneBad 0 2 1 = 1 ∧
    (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) * (2 - 0) -
      ((FinDist.pure (0 : Fin 2)).expect oneBad - (FinDist.pure 1).expect oneBad) = 1 := by
  norm_num [FinDist.endpointErrorMass, FinDist.endpointError, FinDist.tv,
    Fin.sum_univ_two, FinDist.pure_pmf, FinDist.expect_pure, oneBad]

/-- Here slack divided by the threshold is four, while total signed mass two
is the attained tighter bound. -/
theorem total_mass_sharp :
    (FinDist.pure (0 : Fin 2)).endpointErrorMass (FinDist.pure 1)
      (fun _ ↦ (1 : ℝ)) 0 2 (1 / 2) = 2 ∧
    2 * (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) = 2 ∧
    ((FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) * (2 - 0) -
      ((FinDist.pure (0 : Fin 2)).expect (fun _ ↦ (1 : ℝ)) -
        (FinDist.pure (1 : Fin 2)).expect (fun _ ↦ (1 : ℝ)))) / (1 / 2) = 4 := by
  norm_num [FinDist.endpointErrorMass, FinDist.endpointError, FinDist.tv,
    Fin.sum_univ_two, FinDist.pure_pmf, FinDist.expect_pure]

/-- Approximate optimization over all bounded payoffs cannot certify a smaller
error mass in the first example: its regret budget and bad mass are both one. -/
theorem nearOptimal_control :
    (∀ g : Fin 2 → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 2) →
      (FinDist.pure (0 : Fin 2)).expect g - (FinDist.pure 1).expect g ≤
        (FinDist.pure (0 : Fin 2)).expect oneBad - (FinDist.pure 1).expect oneBad + 1) ∧
    (FinDist.pure (0 : Fin 2)).endpointErrorMass (FinDist.pure 1) oneBad 0 2 1 ≤ 1 := by
  have hl (x : Fin 2) : 0 ≤ oneBad x := by fin_cases x <;> norm_num [oneBad]
  have hu (x : Fin 2) : oneBad x ≤ 2 := by fin_cases x <;> norm_num [oneBad]
  have hopt (g : Fin 2 → ℝ) (hgl : ∀ x, 0 ≤ g x) (hgu : ∀ x, g x ≤ 2) :
      (FinDist.pure (0 : Fin 2)).expect g - (FinDist.pure 1).expect g ≤
        (FinDist.pure (0 : Fin 2)).expect oneBad - (FinDist.pure 1).expect oneBad + 1 := by
    simp only [FinDist.expect_pure]
    norm_num [oneBad]
    exact (hgu 0).trans (le_add_of_nonneg_right (hgl 1))
  refine ⟨hopt, ?_⟩
  have h := FinDist.endpointErrorMass_le_of_nearOptimal
    (FinDist.pure (0 : Fin 2)) (FinDist.pure 1) oneBad 0 2 1 1
    (by norm_num) hl hu (by norm_num) hopt
  exact h.trans (by simpa only [div_one] using
    (min_le_right (2 * (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1)) (1 : ℝ)))

end MathEconLibTest.Probability.TotalVariationEndpointError
