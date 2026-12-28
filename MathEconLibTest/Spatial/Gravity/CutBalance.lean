/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Spatial.Gravity.CutBalance
public import MathEconLibTest.Spatial.Gravity.FiniteTrade

/-! # Regression tests for local gravity cut balance -/

@[expose] public section

open MathEconLib.Spatial.Gravity MeasureTheory
open MathEconLibTest.Spatial.Gravity.FiniteTrade

namespace MathEconLibTest.Spatial.Gravity.CutBalance

/-- World balance does not guarantee a feasible allocation after trade links close. -/
theorem globally_balanced_autarky_impossible :
    (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) = (∑ j : Fin 2, (![2, 1] : Fin 2 → ℝ) j) ∧
    (∀ (p P : Fin 2 → ℝ) (X : Fin 2 → Fin 2 → ℝ),
      ¬ TradeEquations .count .count autarky 1 p P ![1, 2] ![2, 1] X) := by
  constructor
  · norm_num [Fin.sum_univ_two]
  · intro p P X h
    have hb := h.component_balance ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      (by
        intro i hi j hj
        fin_cases i <;> fin_cases j <;> simp_all [autarky, DFunLike.coe])
      (by
        intro i hi j hj
        fin_cases i <;> fin_cases j <;> simp_all [autarky, DFunLike.coe])
    norm_num [Measure.real] at hb

/-- Feng's two-city trading benchmark has exactly reciprocal cross-cut spending. -/
theorem two_city_cut_ledger :
    cutSales Measure.count Measure.count (![![3 / 7, 1 / 7], ![1 / 7, 2 / 7]])
        ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) = 1 / 7 ∧
    cutSales Measure.count Measure.count (![![3 / 7, 1 / 7], ![1 / 7, 2 / 7]])
        ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) = 1 / 7 := by
  norm_num [cutSales, Measure.real]

end MathEconLibTest.Spatial.Gravity.CutBalance
