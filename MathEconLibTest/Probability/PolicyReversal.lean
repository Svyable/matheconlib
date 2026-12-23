/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Policy reversal regressions

Markov versus one-draw Hoeffding, and the i.i.d. reversal bound.
-/

open MathEconLib.Probability

noncomputable section

-- A sure advantage of one: Markov certifies that the better policy never loses,
-- while the one-draw Hoeffding bound on `[-1, 1]` only gives `exp (-1/2)`.
example (d : FinDist (Fin 2)) :
    d.probEvent {a | (fun _ : Fin 2 => (1 : ℝ)) a ≤ 0} ≤
      (1 - d.expect (fun _ : Fin 2 => (1 : ℝ))) / 1 :=
  FinDist.probEvent_payoff_reversal_le_markov d _ (fun _ _ => le_rfl) one_pos

-- The scalar comparison at a concrete point.
example : (1 : ℝ) - 1 / 2 ≤ Real.exp (-2 * (1 / 2) ^ 2) :=
  FinDist.one_sub_le_exp_neg_two_mul_sq (by norm_num)

-- Ten independent periods with advantage in `[-1, 1]` and mean advantage `μ ≥ 0`.
example (d : FinDist (Fin 2)) (X : Fin 2 → ℝ) (hX : ∀ a, -1 ≤ X a ∧ X a ≤ 1)
    (hμ : 0 ≤ d.expect X) :
    (FinDist.productD (fun _ : Fin 10 => d)).probEvent {x | ∑ i, X (x i) ≤ 0} ≤
      Real.exp (-2 * (Fintype.card (Fin 10) : ℝ) * (d.expect X) ^ 2 / (1 - -1) ^ 2) :=
  FinDist.probEvent_iid_reversal_le d X (fun a _ => hX a) (by norm_num) hμ

#print axioms MathEconLib.Probability.FinDist.probEvent_payoff_reversal_le_markov
#print axioms MathEconLib.Probability.FinDist.one_sub_le_exp_neg_two_mul_sq
#print axioms MathEconLib.Probability.FinDist.markov_reversal_le_hoeffding
#print axioms MathEconLib.Probability.FinDist.expect_productD_prod
#print axioms MathEconLib.Probability.FinDist.probEvent_sum_reversal_le
#print axioms MathEconLib.Probability.FinDist.probEvent_iid_reversal_le
