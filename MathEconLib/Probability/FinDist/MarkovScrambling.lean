/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.MixtureOverlap

/-!
# Positive-path scrambling certificates

A finite Markov kernel is strictly contractive in Dobrushin's coefficient after
n transitions exactly when each pair of initial states has a common endpoint
reachable by positive-probability paths of length n. If every positive transition
has mass at least e>0, such synchronous paths give coefficient at most 1-e ^ n.

The kernel uses the existing iterated finite mixture, with no parallel distribution
or stochastic-matrix carrier. The overlap theorem is reused from MixtureOverlap.
Classical scrambling and ergodicity criteria, not a novelty claim.
-/

@[expose] public section

noncomputable section

open BigOperators Finset Function

namespace MathEconLib.Probability.FinDist

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Positive transition paths with an exact number of steps. -/
def PositivePath (P : S → FinDist S) : ℕ → S → S → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ t, PositivePath P n i t ∧ 0 < (P t).pmf j

/-- A positive coordinate of a finite mixture has a positive contributing row. -/
theorem finMixture_pmf_pos_iff (μ : FinDist S) (P : S → FinDist T) (j : T) :
    0 < (finMixture μ P).pmf j ↔ ∃ i, 0 < μ.pmf i ∧ 0 < (P i).pmf j := by
  classical
  rw [finMixture_pmf]
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ i, μ.pmf i * (P i).pmf j) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : 0 < μ.pmf i
      · have hp := hn i hi
        have he : (P i).pmf j = 0 := le_antisymm hp ((P i).nonneg j)
        rw [he, mul_zero]
      · have he : μ.pmf i = 0 := le_antisymm (le_of_not_gt hi) (μ.nonneg i)
        rw [he, zero_mul]
    linarith
  · rintro ⟨i, hi, hj⟩
    exact (mul_pos hi hj).trans_le (single_le_sum
      (fun x _ => mul_nonneg (μ.nonneg x) ((P x).nonneg j)) (mem_univ i))

/-- Iterated native mixture starting at a point mass. -/
def iterateRow [DecidableEq S] (P : S → FinDist S) (n : ℕ) (i : S) : FinDist S :=
  (fun μ => finMixture μ P)^[n] (pure i)

/-- Synchronized positive path existence is exactly positivity of the native endpoint law. -/
theorem iterateRow_pmf_pos_iff [DecidableEq S] (P : S → FinDist S)
    (n : ℕ) (i j : S) :
    0 < (iterateRow P n i).pmf j ↔ PositivePath P n i j := by
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [iterateRow, PositivePath, h]
  | succ n ih =>
    rw [iterateRow, Function.iterate_succ_apply', finMixture_pmf_pos_iff]
    change (∃ t, 0 < (iterateRow P n i).pmf t ∧ 0 < (P t).pmf j) ↔
      ∃ t, PositivePath P n i t ∧ 0 < (P t).pmf j
    simp only [ih]

/-- Positive paths carry at least the product of the lower step probabilities. -/
theorem pow_le_iterateRow_pmf_of_path [DecidableEq S] (P : S → FinDist S)
    {e : ℝ} (he : 0 ≤ e) (hstep : ∀ i j, 0 < (P i).pmf j → e ≤ (P i).pmf j)
    {n : ℕ} {i j : S} (hpath : PositivePath P n i j) :
    e ^ n ≤ (iterateRow P n i).pmf j := by
  induction n generalizing j with
  | zero =>
    change i = j at hpath
    subst j
    simp [iterateRow]
  | succ n ih =>
    obtain ⟨t, ht, hj⟩ := hpath
    rw [iterateRow, Function.iterate_succ_apply', finMixture_pmf]
    rw [pow_succ]
    exact (mul_le_mul (ih ht) (hstep t j hj) he
      ((iterateRow P n i).nonneg t)).trans
      (single_le_sum (fun x _ => mul_nonneg ((iterateRow P n i).nonneg x)
        ((P x).nonneg j)) (mem_univ t))

/-- The Dobrushin coefficient is strictly below one exactly when every pair
of source rows has a common positive coordinate. -/
theorem dobrushin_lt_one_iff_common_positive [Nonempty S] (P : S → FinDist T) :
    dobrushin P < 1 ↔ ∀ i j, ∃ t, 0 < (P i).pmf t ∧ 0 < (P j).pmf t := by
  classical
  constructor
  · intro h i j
    have hmin := (dobrushin_le_iff_overlap P _).mp le_rfl i j
    by_contra! hn
    have hz : (∑ t, min ((P i).pmf t) ((P j).pmf t)) = 0 := by
      apply sum_eq_zero
      intro t _
      by_cases hi : 0 < (P i).pmf t
      · have hj := le_antisymm (hn t hi) ((P j).nonneg t)
        rw [hj, min_eq_right ((P i).nonneg t)]
      · have he := le_antisymm (le_of_not_gt hi) ((P i).nonneg t)
        rw [he, min_eq_left ((P j).nonneg t)]
    linarith
  · intro h
    obtain ⟨i, j, hmax,_⟩ := exists_pure_finMixture_eq_dobrushin P
    rw [sum_abs_sub_eq_two_mul_one_sub_overlap] at hmax
    obtain ⟨t, ht, ht'⟩ := h i j
    have hpos : 0<∑ t, min ((P i).pmf t) ((P j).pmf t) :=
      (lt_min ht ht').trans_le (single_le_sum
        (fun t _ => le_min ((P i).nonneg t) ((P j).nonneg t)) (mem_univ t))
    linarith

/-- Exact synchronized-support criterion for a strict finite-horizon contraction. -/
theorem dobrushin_iterateRow_lt_one_iff [Nonempty S] [DecidableEq S]
    (P : S → FinDist S) (n : ℕ) :
    dobrushin (iterateRow P n) < 1 ↔
      ∀ i j, ∃ t, PositivePath P n i t ∧ PositivePath P n j t := by
  rw [dobrushin_lt_one_iff_common_positive]
  simp only [iterateRow_pmf_pos_iff]

/-- Once every pair has a common positive endpoint, this persists at the
next horizon because its outgoing row is normalized. -/
theorem common_path_succ (P : S → FinDist S) (n : ℕ)
    (h : ∀ i j, ∃ t, PositivePath P n i t ∧ PositivePath P n j t) :
    ∀ i j, ∃ t, PositivePath P (n+1) i t ∧ PositivePath P (n+1) j t := by
  intro i j
  obtain ⟨t, hi, hj⟩ := h i j
  obtain ⟨u, hu⟩ := (P t).exists_pmf_pos
  exact ⟨u,⟨t, hi, hu⟩,⟨t, hj, hu⟩⟩

/-- A common positive path endpoint gives a quantitative overlap lower bound
without requiring any one-step common coordinate. -/
theorem dobrushin_iterateRow_le_of_positive_paths [Nonempty S] [DecidableEq S]
    (P : S → FinDist S) (n : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hstep : ∀ i j, 0 < (P i).pmf j → e ≤ (P i).pmf j)
    (h : ∀ i j, ∃ t, PositivePath P n i t ∧ PositivePath P n j t) :
    dobrushin (iterateRow P n) ≤ 1-e ^ n := by
  rw [dobrushin_le_iff_overlap]
  intro i j
  obtain ⟨t, hi, hj⟩ := h i j
  have hl : e ^ n ≤ min ((iterateRow P n i).pmf t) ((iterateRow P n j).pmf t) :=
    le_min (pow_le_iterateRow_pmf_of_path P he hstep hi)
      (pow_le_iterateRow_pmf_of_path P he hstep hj)
  have hh := single_le_sum
    (fun z _ => le_min ((iterateRow P n i).nonneg z) ((iterateRow P n j).nonneg z))
    (mem_univ t)
  linarith [hl.trans hh]

/-- A pair of disjoint row supports exactly witnesses the maximal coefficient. -/
theorem dobrushin_eq_one_iff_disjoint_support [Nonempty S] (P : S → FinDist T) :
    dobrushin P = 1 ↔ ∃ i j, Disjoint (P i).support (P j).support := by
  classical
  have hle : dobrushin P ≤ 1 := by
    rw [dobrushin_le_iff_overlap]
    intro i j
    simp only [sub_self]
    exact sum_nonneg fun t _ => le_min ((P i).nonneg t) ((P j).nonneg t)
  constructor
  · intro heq
    have hn : ¬ ∀ i j, ∃ t, 0 < (P i).pmf t ∧ 0 < (P j).pmf t := by
      intro h
      have hh := (dobrushin_lt_one_iff_common_positive P).mpr h
      linarith
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨j, hj⟩ := not_forall.mp hi
    refine ⟨i, j, Finset.disjoint_left.mpr ?_⟩
    intro t ht ht'
    exact hj ⟨t, by simpa [support] using ht, by simpa [support] using ht'⟩
  · rintro ⟨i, j, hij⟩
    apply le_antisymm hle
    by_contra hn
    have hlt : dobrushin P < 1 := lt_of_not_ge hn
    obtain ⟨t, hi, hj⟩ := (dobrushin_lt_one_iff_common_positive P).mp hlt i j
    exact Finset.disjoint_left.mp hij (by simpa [support] using hi) (by simpa [support] using hj)

/-- Two distinct absorbing states obstruct strict contraction at every horizon,
even if all other states communicate. -/
theorem dobrushin_iterateRow_eq_one_of_two_absorbing [Nonempty S] [DecidableEq S]
    (P : S → FinDist S) {i j : S} (hne : i ≠ j)
    (hi : P i = pure i) (hj : P j = pure j) (n : ℕ) :
    dobrushin (iterateRow P n) = 1 := by
  have hfix (s : S) (hs : P s = pure s) (k : ℕ) : iterateRow P k s = pure s := by
    induction k with
    | zero => simp [iterateRow]
    | succ k ih =>
      rw [iterateRow, Function.iterate_succ_apply']
      change finMixture (iterateRow P k s) P = pure s
      rw [ih, finMixture_pure_left, hs]
  rw [dobrushin_eq_one_iff_disjoint_support]
  refine ⟨i, j,?_⟩
  rw [hfix i hi n, hfix j hj n, support_pure, support_pure]
  simpa using hne

end MathEconLib.Probability.FinDist
