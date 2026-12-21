/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! # Tests for the common event criterion -/

set_option linter.privateModule false

namespace MathEconLib.Probability.FinDist

variable {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]

example (μ : FinDist S) (P : S → FinDist T) :
    (∑ t, |(finMixture μ P).pmf t - (finMixture μ P).pmf t|) =
      dobrushin P * ∑ i, |μ.pmf i - μ.pmf i| :=
  (sum_abs_finMixture_sub_eq_iff μ μ P).2
    ⟨∅, fun _ _ hi _ => (lt_irrefl _ hi).elim⟩

/-- An observed pair saturating a positive coefficient needs at least one separating event. -/
example (μ ν : FinDist S) (P : S → FinDist T)
    (h : ∀ A : Finset T, ∃ i j, ν.pmf i < μ.pmf i ∧ μ.pmf j < ν.pmf j ∧
      (∑ t ∈ A, (P i).pmf t) - (∑ t ∈ A, (P j).pmf t) < dobrushin P) :
    (∑ t, |(finMixture μ P).pmf t - (finMixture ν P).pmf t|) <
      dobrushin P * ∑ i, |μ.pmf i - ν.pmf i| := by
  refine lt_of_le_of_ne ((isLeast_finMixture_lipschitz_rowDiameter P).1.2 μ ν) ?_
  intro he
  obtain ⟨A, ha⟩ := (sum_abs_finMixture_sub_eq_iff μ ν P).1 he
  obtain ⟨i, j, hi, hj, hij⟩ := h A
  exact hij.ne (ha i j hi hj)

end MathEconLib.Probability.FinDist
