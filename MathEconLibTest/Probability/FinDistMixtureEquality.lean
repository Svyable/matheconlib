/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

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

/-! ### A different maximizing event for each pair is insufficient

A signal reveals one of two bits or their parity, chosen uniformly. Every distinct
pair of inputs differs on two of the three tests. Randomizing the second bit destroys
the advantage on the parity test, so only the direct first-bit report distinguishes
the groups. All distances below are L1.
-/

private def report (i : Bool × Bool) (k : Fin 3) : Bool :=
  if k = 0 then i.1 else if k = 1 then i.2 else xor i.1 i.2

private noncomputable def channel (i : Bool × Bool) : FinDist (Fin 3 × Bool) :=
  ⟨fun t => if report i t.1 = t.2 then 1 / 3 else 0, by
    constructor
    · intro t
      change 0 ≤ (if report i t.1 = t.2 then (1 : ℝ) / 3 else 0)
      split <;> norm_num
    · rw [Fintype.sum_prod_type]
      have h (k : Fin 3) :
          (∑ b : Bool, if report i k = b then (1 : ℝ) / 3 else 0) = 1 / 3 := by
        cases report i k <;> norm_num [Fintype.sum_bool]
      change (∑ k : Fin 3, ∑ b : Bool, if report i k = b then (1 : ℝ) / 3 else 0) = 1
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num⟩

private theorem channel_apply (i : Bool × Bool) (t : Fin 3 × Bool) :
    channel i t = if report i t.1 = t.2 then 1 / 3 else 0 := rfl

private noncomputable def groupLaw (b : Bool) : FinDist (Bool × Bool) :=
  mixture ⟨1 / 2, by constructor <;> norm_num⟩ (pure (b, true)) (pure (b, false))

private theorem row_distance (i j : Bool × Bool) (h : i ≠ j) :
    (∑ t, |(channel i).pmf t - (channel j).pmf t|) = 4 / 3 := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact (h rfl).elim |
      (simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
        pmf_eq_coe, channel_apply, report]
       norm_num)

private theorem channel_coefficient : dobrushin channel = 2 / 3 := by
  have h := isLeast_finMixture_lipschitz_rowDiameter channel
  apply le_antisymm
  · refine h.2 ⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound channel
      (by norm_num : (0 : ℝ) ≤ 2 / 3)).2 ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      norm_num
    · rw [row_distance i j hij]
      norm_num
  · have hb := (sum_abs_finMixture_sub_le_iff_row_pair_bound channel h.1.1).1 h.1.2
      (true, true) (false, false)
    rw [row_distance _ _ (by decide)] at hb
    linarith

example :
    (∑ t, |(finMixture (groupLaw true) channel).pmf t -
      (finMixture (groupLaw false) channel).pmf t|) <
        dobrushin channel * ∑ i, |(groupLaw true).pmf i - (groupLaw false).pmf i| := by
  rw [channel_coefficient]
  simp only [finMixture_pmf, groupLaw, mixture_pmf, pure_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ,
    pmf_eq_coe, channel_apply, report]
  norm_num

#print axioms sum_abs_finMixture_sub_eq_iff

end MathEconLib.Probability.FinDist
