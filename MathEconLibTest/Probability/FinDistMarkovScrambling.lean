/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.MarkovScrambling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Sharp delayed-scrambling control -/

@[expose] public section

noncomputable section

open BigOperators MathEconLib.Probability Finset

namespace MathEconLibTest.MarkovScrambling

/-- Three economic states: stay or progress by one state with equal chance,
with the terminal state absorbing. -/
def row (i : Fin 3) : FinDist (Fin 3) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩
    (FinDist.pure i) (FinDist.pure (if i = 0 then 1 else 2))

private theorem row_pmf (i j : Fin 3) :
    (row i).pmf j = (1 / 2 : ℝ) * (if i = j then 1 else 0) +
      (1 / 2 : ℝ) * (if (if i = 0 then (1 : Fin 3) else 2) = j then 1 else 0) := by
  rw [row, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  norm_num

private theorem row_apply (i j : Fin 3) :
    row i j = (1 / 2 : ℝ) * (if i = j then 1 else 0) +
      (1 / 2 : ℝ) * (if (if i = 0 then (1 : Fin 3) else 2) = j then 1 else 0) :=
  row_pmf i j

private theorem step_lower (i j : Fin 3) (h : 0 < (row i).pmf j) :
    (1 / 2 : ℝ) ≤ (row i).pmf j := by
  fin_cases i <;> fin_cases j <;> norm_num [row_apply] at *

private theorem path_two (i : Fin 3) : FinDist.PositivePath row 2 i 2 := by
  fin_cases i
  · exact ⟨1, ⟨0, rfl, by norm_num [row_apply]⟩, by norm_num [row_apply]⟩
  · exact ⟨2, ⟨1, rfl, by norm_num [row_apply]⟩, by norm_num [row_apply]⟩
  · exact ⟨2, ⟨2, rfl, by norm_num [row_apply]⟩, by norm_num [row_apply]⟩

private theorem iterate_one (i : Fin 3) : FinDist.iterateRow row 1 i = row i := by
  simp [FinDist.iterateRow, FinDist.finMixture_pure_left]

private theorem iterate_two_pmf (i j : Fin 3) :
    (FinDist.iterateRow row 2 i).pmf j = ∑ t, (row i).pmf t * (row t).pmf j := by
  rw [FinDist.iterateRow, Function.iterate_succ_apply']
  change (FinDist.finMixture (FinDist.iterateRow row 1 i) row).pmf j = _
  rw [iterate_one, FinDist.finMixture_pmf]

private theorem iterate_two_apply (i j : Fin 3) :
    FinDist.iterateRow row 2 i j = ∑ t, row i t * row t j :=
  iterate_two_pmf i j

/-- One step may have maximal sensitivity, whereas the two-step rate is
strictly contractive and attains exactly the general positive-path bound
1-(1 / 2) ^ 2. -/
theorem sharp_delayed_scrambling :
    FinDist.dobrushin (FinDist.iterateRow row 1) = 1 ∧
      FinDist.dobrushin (FinDist.iterateRow row 2) = 3 / 4 := by
  constructor
  · rw [FinDist.dobrushin_eq_one_iff_disjoint_support]
    refine ⟨0, 2, Finset.disjoint_left.mpr ?_⟩
    intro t ht ht'
    rw [iterate_one] at ht ht'
    fin_cases t <;> norm_num [FinDist.support, row_apply] at *
  · apply le_antisymm
    · have h := FinDist.dobrushin_iterateRow_le_of_positive_paths row 2
        (e := 1 / 2) (by norm_num) step_lower
        (fun i j => ⟨2, path_two i, path_two j⟩)
      norm_num at h
      exact h
    · have h := (FinDist.dobrushin_le_iff_overlap (FinDist.iterateRow row 2) _).mp
        le_rfl 0 2
      norm_num [iterate_two_apply, row_apply, Fin.sum_univ_succ, min_def] at h
      linarith

end MathEconLibTest.MarkovScrambling
