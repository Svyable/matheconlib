/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ReciprocalFlow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A stationary worker-flow cycle illustrates why net stock stationarity is not
pairwise flow balance. It is a finite mathematical example, not empirical data. -/

namespace MathEconLibTest.ReciprocalFlow
open MathEconLib.Probability
open FinDist
public section

noncomputable def stock : FinDist (Fin 3) := FinDist.uniform

def rate (i j : Fin 3) : ℝ :=
  if (i.val + 1) % 3 = j.val then 1 / 2 else 1 / 4

def transition (i : Fin 3) : FinDist (Fin 3) :=
  ⟨rate i, by intro j; unfold rate; split <;> norm_num,
    by fin_cases i <;> norm_num [rate, Fin.sum_univ_succ]⟩

theorem stock_pmf (i : Fin 3) : stock.pmf i = 1 / 3 := by
  rw [stock, FinDist.uniform_pmf, Fintype.card_fin]
  norm_num

theorem transition_pmf (i j : Fin 3) : (transition i).pmf j = rate i j := rfl

theorem stationary_stock : finMixture stock transition = stock := by
  apply Subtype.ext
  funext j
  change (∑ i, stock.pmf i * (transition i).pmf j) = stock.pmf j
  simp only [stock_pmf, transition_pmf]
  fin_cases j <;> norm_num [rate, Fin.sum_univ_succ]

theorem reciprocal_positive : ReciprocalFlow stock transition := by
  intro i j
  simp only [edgeFlow, stock_pmf, transition_pmf]
  fin_cases i <;> fin_cases j <;> norm_num [rate]

theorem not_edge_balanced : ¬ ∀ i j, edgeFlow stock transition i j =
    edgeFlow stock transition j i := by
  intro h
  have he := h 0 1
  simp only [edgeFlow, stock_pmf, transition_pmf] at he
  norm_num [rate] at he

theorem positive_cycle_production : 0 < flowEntropyProduction stock transition := by
  have hn := flowEntropyProduction_nonneg stock transition reciprocal_positive
  have hz : flowEntropyProduction stock transition ≠ 0 := fun h ↦
    not_edge_balanced ((flowEntropyProduction_eq_zero_iff stock transition
      reciprocal_positive).mp h)
  exact lt_of_le_of_ne hn hz.symm

/-- Without reciprocity the totalized real logarithm can reverse the intended sign. -/
theorem unilateral_flow_falsifier :
    (1 / 4 - 0 : ℝ) * (Real.log (1 / 4) - Real.log 0) < 0 := by
  rw [Real.log_zero, sub_zero, sub_zero]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

end
end MathEconLibTest.ReciprocalFlow
