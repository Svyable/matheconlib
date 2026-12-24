/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Control budget regressions

Reachable report distributions and the total-variation gap.
-/

open MathEconLib.Probability

noncomputable section

-- Doing nothing is always reachable: the manipulator can copy the honest reports.
example (t : unitInterval) (ht : (t : ℝ) < 1) (p : FinDist (Fin 3)) :
    ∃ r : FinDist (Fin 3), FinDist.mixture t p r = p := by
  rw [exists_mixture_eq_iff t ht]
  intro a
  have h0 := p.nonneg a
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  nlinarith

-- A fair coin cannot be turned into a sure head without full control.
example : ¬ ∃ r : FinDist (Fin 2),
    FinDist.mixture ⟨1 / 2, by norm_num, by norm_num⟩ FinDist.uniform r = FinDist.pure 0 :=
  tvDist_understates_control_budget.2 _ (show (0 : ℝ) < 1 / 2 by norm_num)

-- The fair coin needs full control to become a sure head, though its distance is only `1/2`.
example : maxHonestShare (FinDist.uniform : FinDist (Fin 2)) (FinDist.pure 0) = 0 :=
  maxHonestShare_uniform_pure

-- The minimal budget always covers the total variation.
example (p q : FinDist (Fin 4)) : tvDist p q ≤ 1 - maxHonestShare p q :=
  tvDist_le_one_sub_maxHonestShare p q

-- No manipulation is needed to stay put.
example (p : FinDist (Fin 4)) : maxHonestShare p p = 1 :=
  (maxHonestShare_eq_one_iff p p).mpr rfl

#print axioms MathEconLib.Probability.exists_mixture_eq_iff
#print axioms MathEconLib.Probability.exists_mixture_eq_iff_le_maxHonestShare
#print axioms MathEconLib.Probability.tvDist_le_one_sub_maxHonestShare
#print axioms MathEconLib.Probability.maxHonestShare_eq_one_iff
#print axioms MathEconLib.Probability.maxHonestShare_uniform_pure
#print axioms MathEconLib.Probability.tvDist_mixture_le
#print axioms MathEconLib.Probability.tvDist_le_of_mixture_eq
#print axioms MathEconLib.Probability.tvDist_understates_control_budget
