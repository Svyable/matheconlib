/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Pigeonhole

/-!
# Optimal fixed designs after two sets of deletions

Two explanations of a data record can each discard at most `k` readings. To separate their
slopes one needs a pair of shared readings with sufficiently different settings. We optimize
the guaranteed distance over arbitrary fixed designs, allowing repeated settings.

For `n ≥ 2k + 2`, put `m = n - 2k - 1` and `q = ⌊(n - 1) / m⌋`. With settings in `[0,L]`,
the greatest guaranteed distance is `L/q`. The upper bound bins an arbitrary design into
half-open intervals. The construction puts at most `m` observations at each of `q + 1`
equally spaced levels. A remaining sample of at least `m + 1` must contain two levels.
-/

@[expose] public section

namespace RobustSlope

open Finset

variable {n k : ℕ} {w L : ℝ} {x : Fin n → ℝ}

/-- A distance guaranteed to remain after two explanations each discard at most `k` readings. -/
def Survives (x : Fin n → ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∀ U V : Finset (Fin n), U.card ≤ k → V.card ≤ k →
    ∃ i j, i ∉ U ∪ V ∧ j ∉ U ∪ V ∧ w ≤ x j - x i

/-- Number of increments in the optimal design; the formula is used for `2*k + 2 ≤ n`. -/
def steps (n k : ℕ) : ℕ := (n - 1) / (n - 2 * k - 1)

/-- Two deletion sets can cover the complement of any sample of size at least `n - 2*k`. -/
theorem Survives.pair_in (h : Survives x k w) (S : Finset (Fin n))
    (hS : n ≤ S.card + 2 * k) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ w ≤ x j - x i := by
  let D := univ \ S
  have hD : D.card ≤ 2 * k := by
    rw [show D = univ \ S from rfl, card_sdiff_of_subset (subset_univ S), card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (min_le_right k D.card)
  have hV : (D \ U).card ≤ k := by
    rw [card_sdiff_of_subset hU]
    omega
  obtain ⟨i, j, hi, hj, hdist⟩ := h U (D \ U) (by omega) hV
  have keep (a : Fin n) (ha : a ∉ U ∪ (D \ U)) : a ∈ S := by
    by_contra hnot
    have hout : a ∉ U := fun ht => ha (mem_union.mpr (.inl ht))
    exact ha (mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ a, hnot⟩, hout⟩)))
  exact ⟨i, j, keep i hi, keep j hj, hdist⟩

/-- Below the sample threshold the shared readings can be reduced to at most one. -/
theorem Survives.sample_size (h : Survives x k w) (hw : 0 < w) : 2 * k + 2 ≤ n := by
  by_contra hn
  obtain ⟨a, _, _⟩ := h ∅ ∅ (by simp) (by simp)
  obtain ⟨i, j, hi, hj, hd⟩ := h.pair_in {a} (by rw [card_singleton]; omega)
  rw [mem_singleton.mp hi, mem_singleton.mp hj, sub_self] at hd
  exact hw.not_ge hd

/-- A bin of width `w` with more than `n - 2*k - 1` readings contradicts survival.
No ordering of the settings is assumed. -/
theorem Survives.bound (h : Survives x k w) (hw : 0 < w) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) :
    (steps n k : ℝ) * w ≤ L := by
  apply le_of_not_gt
  intro hL
  let m := n - 2 * k - 1
  let bin (i : Fin n) := ⌊x i / w⌋₊
  have hn := h.sample_size hw
  have hbin (i : Fin n) (_ : i ∈ univ) : bin i ∈ range (steps n k) := by
    apply mem_range.mpr
    apply (Nat.floor_lt (div_nonneg (hx i).1 hw.le)).mpr
    exact (div_lt_iff₀ hw).mpr ((hx i).2.trans_lt hL)
  have hcount : (range (steps n k)).card * m < (univ : Finset (Fin n)).card := by
    rw [card_range, card_univ, Fintype.card_fin]
    exact (Nat.div_mul_le_self (n - 1) m).trans_lt (by omega)
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hbin hcount
  obtain ⟨i, j, hi, hj, hd⟩ :=
    h.pair_in (univ.filter fun a => bin a = b) (by omega)
  have hsame : ⌊x j / w⌋₊ = ⌊x i / w⌋₊ :=
    (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  have htop := Nat.lt_floor_add_one (x j / w)
  rw [hsame] at htop
  have hbot := Nat.floor_le (div_nonneg (hx i).1 hw.le)
  have hlt := (div_lt_iff₀ hw).mp (htop.trans_le (add_le_add hbot (le_refl 1)))
  rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul, add_comm] at hlt
  exact (lt_of_lt_of_le hlt (le_sub_iff_add_le.mp hd)).false

/-- Repeat each level `n - 2*k - 1` times, truncating the final block if necessary. -/
noncomputable def staircase (n k : ℕ) (w : ℝ) (i : Fin n) : ℝ :=
  ((i.val / (n - 2 * k - 1) : ℕ) : ℝ) * w

/-- The proposed design lies between zero and its final level. -/
theorem staircase_bounds (hw : 0 ≤ w) (i : Fin n) :
    0 ≤ staircase n k w i ∧ staircase n k w i ≤ (steps n k : ℝ) * w := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hw, mul_le_mul_of_nonneg_right ?_ hw⟩
  exact Nat.cast_le.mpr (Nat.div_le_div_right (show i.val ≤ n - 1 by omega))

/-- Two retained indices with the same remainder modulo the block size must lie at
different levels of the staircase. -/
theorem staircase_survives (hn : 2 * k + 2 ≤ n) (hw : 0 ≤ w) :
    Survives (staircase n k w) k w := by
  intro U V hU hV
  let m := n - 2 * k - 1
  have hm : 0 < m := by omega
  let S := univ \ (U ∪ V)
  have hcard : (range m).card < S.card := by
    have hUV := card_union_le U V
    rw [card_range, show S = univ \ (U ∪ V) from rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun a => a.val % m)
      (by intro a _; exact mem_range.mpr (Nat.mod_lt _ hm))
  have hne : i.val / m ≠ j.val / m := by
    intro hdiv
    apply hij
    apply Fin.ext
    calc
      i.val = i.val % m + m * (i.val / m) := (Nat.mod_add_div _ _).symm
      _ = j.val % m + m * (j.val / m) := by rw [heq, hdiv]
      _ = j.val := Nat.mod_add_div _ _
  have gap (a b : Fin n) (hab : a.val / m < b.val / m) :
      w ≤ staircase n k w b - staircase n k w a := by
    have hcast : (a.val / m : ℕ) + (1 : ℝ) ≤ (b.val / m : ℕ) := by exact_mod_cast hab
    have hmul := mul_le_mul_of_nonneg_right hcast hw
    rw [add_mul, one_mul, add_comm] at hmul
    exact le_sub_iff_add_le.mpr hmul
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, (mem_sdiff.mp hi).2, (mem_sdiff.mp hj).2, gap i j hlt⟩
  · exact ⟨j, i, (mem_sdiff.mp hj).2, (mem_sdiff.mp hi).2, gap j i hgt⟩

/-- Exact feasibility for every positive target distance in the identifiable regime. -/
theorem exists_survives_iff (hn : 2 * k + 2 ≤ n) (hw : 0 < w) :
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ L) ∧ Survives x k w) ↔
      (steps n k : ℝ) * w ≤ L := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact h.bound hw hx
  · intro h
    refine ⟨staircase n k w, fun i => ?_, staircase_survives hn hw.le⟩
    exact ⟨(staircase_bounds (k := k) hw.le i).1, (staircase_bounds hw.le i).2.trans h⟩

/-- There is at least one increment throughout the identifiable regime. -/
theorem steps_pos (hn : 2 * k + 2 ≤ n) : 0 < steps n k :=
  Nat.div_pos (show n - 2 * k - 1 ≤ n - 1 by omega) (by omega)

/-- Exact attained optimum, in units of the setting. -/
theorem isGreatest_survives (hn : 2 * k + 2 ≤ n) (hL : 0 < L) :
    IsGreatest {w : ℝ | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ L) ∧ Survives x k w}
      (L / steps n k) := by
  have hq : 0 < (steps n k : ℝ) := Nat.cast_pos.mpr (steps_pos hn)
  have hpos := div_pos hL hq
  constructor
  · apply (exists_survives_iff hn hpos).mpr
    rw [mul_div_cancel₀ _ hq.ne']
  · rintro w ⟨x, hx, h⟩
    rcases le_or_gt w 0 with hw | hw
    · exact hw.trans hpos.le
    · exact (le_div_iff₀' hq).mpr (h.bound hw hx)

/-- Full range is attainable precisely when each endpoint can be repeated `2*k+1` times. -/
theorem full_range_iff (n k : ℕ) (hL : 0 < L) :
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ L) ∧ Survives x k L) ↔
      4 * k + 2 ≤ n := by
  by_cases hn : 2 * k + 2 ≤ n
  · rw [exists_survives_iff hn hL]
    have hmul : (steps n k : ℝ) * L ≤ L ↔ steps n k ≤ 1 := by
      simpa using (mul_le_mul_iff_left₀ (b := (steps n k : ℝ)) (c := (1 : ℝ)) hL)
    rw [hmul, steps, ← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul (show 0 < n - 2 * k - 1 by omega)]
    omega
  · constructor
    · rintro ⟨_, _, h⟩
      exact (hn (h.sample_size hL)).elim
    · omega

end RobustSlope
