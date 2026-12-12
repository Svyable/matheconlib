/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.Dobrushin

namespace MathEconLib.Probability.FinDist
open scoped BigOperators
private noncomputable def employmentRows (b : Bool) : FinDist Bool :=
  mixture (if b then ⟨9 / 10, by norm_num⟩ else ⟨2 / 5, by norm_num⟩) (pure true) (pure false)

private lemma employmentRows_pmf (b t : Bool) : (employmentRows b).pmf t =
    if t then (if b then (9 / 10 : ℝ) else 2 / 5) else (if b then 1 / 10 else 3 / 5) := by
  cases b <;> cases t <;>
    simp only [employmentRows, mixture_pmf, pure_pmf] <;> norm_num

/-- The employment transition with employment probabilities 9/10 and 2/5 has exact coefficient 1/2. -/
example : IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : FinDist Bool,
    (∑ t, |(finMixture μ employmentRows).pmf t - (finMixture ν employmentRows).pmf t|) ≤
      C * ∑ i, |μ.pmf i - ν.pmf i|} (1 / 2) := by
  refine ⟨⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound employmentRows
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ?_⟩, ?_⟩
  · intro i j
    cases i <;> cases j <;>
      (simp only [Fintype.sum_bool, employmentRows_pmf]; norm_num)
  · intro C h
    rcases (show 0 ≤ C ∧ _ from h) with ⟨hC, h⟩
    have hpair := (sum_abs_finMixture_sub_le_iff_row_pair_bound employmentRows hC).mp h true false
    have hone : (∑ t, |(employmentRows true).pmf t - (employmentRows false).pmf t|) = 1 := by
      simp only [Fintype.sum_bool, employmentRows_pmf]
      norm_num
    rw [hone] at hpair
    linarith

end MathEconLib.Probability.FinDist
