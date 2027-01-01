/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.ContaminatedSlopeRecovery
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal unit-interval designs against arbitrary reporting errors

A researcher chooses `n` first stages in the unit interval. Up to `f` of the reports
are unrestricted, with unknown locations. The other reports have a common deterministic
error radius `r`. The slope and intercept are unrestricted.

Write `d = n - 2f - 1 > 0` and `q = ⌊(n - 1) / d⌋`. The least possible uniform
absolute error over all designs and all decoders is exactly `2rq`. To attain it, use
the levels `0, 1/q, ..., 1` with up to `d` replicates at each level. For the converse,
one of `q` bins contains at least `d + 1` rows. Deleting the other rows costs at most
`2f` deletions, so the double-deletion criterion forces the claimed error.

For example, with one possible outlier the optimum falls from `6r` at four reports
to `4r` at five and `2r` at six. Replicating just the endpoints attains the last bound.

## Related work

See [Experiment design for bounded-error models](https://doi.org/10.1016/0378-4754(90)90013-9)
and [Robustness to outliers and experiment design](https://doi.org/10.1016/S1474-6670(17)52502-1).
The objective here is worst-case absolute error of the slope, with no error distribution.
-/

public section

namespace MathEconLib.Examples.Econometrics.AffineSlopeRecovery

variable {n f d q : ℕ} {r R : ℝ}

private theorem bin_exists (hq : 0 < q) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ k : ℕ, k < q ∧ (k : ℝ) ≤ q * u ∧ (q : ℝ) * u ≤ k + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 := mul_nonneg hq'.le hu
  by_cases h : (q : ℝ) * u < q
  · exact ⟨⌊(q : ℝ) * u⌋₊, (Nat.floor_lt h0).mpr h, Nat.floor_le h0,
      (Nat.lt_floor_add_one _).le⟩
  · have he : (q : ℝ) * u = q := le_antisymm
      ((mul_le_mul_of_nonneg_left hu' hq'.le).trans_eq (mul_one _)) (le_of_not_gt h)
    refine ⟨q - 1, by omega, ?_⟩
    rw [he, Nat.cast_sub hq, Nat.cast_one]
    constructor <;> linarith

private theorem cluster_after_deletions (hq : 0 < q) (hsize : n = 2 * f + d + 1)
    (hs : q * d < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ B : Finset (Fin n), B.card ≤ 2 * f ∧
      ∀ i ∉ B, ∀ j ∉ B, (q : ℝ) * (x j - x i) ≤ 1 := by
  choose bin hb hl hu using fun i ↦ bin_exists hq (x i) (hx i).1 (hx i).2
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin n)), bin i ∈ Finset.range q :=
    fun i _ ↦ Finset.mem_range.mpr (hb i)
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := d) hm (by simpa using hs)
  let C := Finset.univ.filter fun i ↦ bin i = k
  change d < C.card at hk
  have hc : ∀ i ∉ Finset.univ \ C, bin i = k := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hne (Finset.mem_filter.mp h).2⟩)
  refine ⟨Finset.univ \ C, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · intro i hi j hj
    have h₁ := hl i
    have h₂ := hu j
    rw [hc i hi] at h₁
    rw [hc j hj] at h₂
    linarith only [h₁, h₂]

private theorem separated_after_deletions (hd : 0 < d) (hsize : n = 2 * f + d + 1)
    (B : Finset (Fin n)) (hB : B.card ≤ 2 * f) :
    ∃ i ∉ B, ∃ j ∉ B, i.val / d < j.val / d := by
  have hc : (Finset.range d).card < (Finset.univ \ B).card := by
    rw [Finset.card_range, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun i : Fin n ↦ i.val % d) (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
  have hdiv : i.val / d ≠ j.val / d := by
    intro h
    apply hne
    apply Fin.ext
    calc
      i.val = i.val % d + d * (i.val / d) := (Nat.mod_add_div _ _).symm
      _ = j.val % d + d * (j.val / d) := by rw [he, h]
      _ = j.val := Nat.mod_add_div _ _
  have hi' := (Finset.mem_sdiff.mp hi).2
  have hj' := (Finset.mem_sdiff.mp hj).2
  rcases lt_or_gt_of_ne hdiv with h | h
  · exact ⟨i, hi', j, hj', h⟩
  · exact ⟨j, hj', i, hi', h⟩

/-- Too few reports preclude any finite error bound, even with noiseless reliable
rows and unconstrained choices of first stages. -/
theorem sample_size_of_decoder {x : Fin n → ℝ} {e : Fin n → ℝ}
    (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R)
    (h : ∃ δ : (Fin n → ℝ) → ℝ, ∀ (y : Fin n → ℝ) (a b : ℝ), ∀ B : Finset (Fin n),
      B.card ≤ f → (∀ i ∉ B, |y i - (a + b * x i)| ≤ e i) → |δ y - b| ≤ R) :
    2 * f + 2 ≤ n := by
  have hsize : min (2 * f) n ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact min_le_right _ _
  obtain ⟨B, -, hc⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨i, hi, j, hj, hij, -⟩ := (exists_decoder_with_outliers_iff (x := x) he hR f).mp
    h B (hc.le.trans (min_le_left _ _))
  have htwo : ¬ (Finset.univ \ B).card ≤ 1 := by
    intro hle
    have heq := Finset.card_le_one.mp hle i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    exact hij.ne (congrArg x heq)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hc] at htwo
  omega

/-- The exact cost of designing the first stages as well as the estimator. Natural
division in the bound gives the finite-sample jumps. Repeated first stages are allowed. -/
theorem exists_unit_design_iff (hr : 0 ≤ r) (hR : 0 ≤ R) :
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∃ δ : (Fin n → ℝ) → ℝ, ∀ (y : Fin n → ℝ) (a b : ℝ), ∀ B : Finset (Fin n),
        B.card ≤ f → (∀ i ∉ B, |y i - (a + b * x i)| ≤ r) → |δ y - b| ≤ R) ↔
    2 * f + 2 ≤ n ∧ 2 * r * (((n - 1) / (n - 2 * f - 1) : ℕ) : ℝ) ≤ R := by
  by_cases hn : 2 * f + 2 ≤ n
  case neg =>
    constructor
    · rintro ⟨x, -, h⟩
      exact (hn (sample_size_of_decoder (x := x) (e := fun _ ↦ r) (fun _ ↦ hr) hR h)).elim
    · rintro ⟨hc, -⟩
      exact (hn hc).elim
  rw [and_iff_right hn]
  let d := n - 2 * f - 1
  let q := (n - 1) / d
  have hd : 0 < d := by unfold d; omega
  have hsize : n = 2 * f + d + 1 := by unfold d; omega
  have hs : q * d < n := by
    have h : q * d ≤ n - 1 := Nat.div_mul_le_self _ _
    omega
  have ht : n ≤ (q + 1) * d := by
    rw [Nat.mul_comm]
    have h : n - 1 < d * (q + 1) := Nat.lt_mul_div_succ (n - 1) hd
    omega
  have hq : 0 < q := Nat.div_pos (show d ≤ n - 1 by omega) hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  change _ ↔ 2 * r * (q : ℝ) ≤ R
  constructor
  · rintro ⟨x, hx, δ, hδ⟩
    obtain ⟨B, hB, hcluster⟩ := cluster_after_deletions hq hsize hs x hx
    obtain ⟨i, hi, j, hj, -, hb⟩ := (exists_decoder_with_outliers_iff
      (x := x) (r := fun _ ↦ r) (fun _ ↦ hr) hR f).mp ⟨δ, hδ⟩ B hB
    have h₁ := mul_le_mul_of_nonneg_left hb hq'.le
    have h₂ := mul_le_mul_of_nonneg_left (hcluster i hi j hj) hR
    linarith only [h₁, h₂]
  · intro h
    let x (i : Fin n) : ℝ := ((i.val / d : ℕ) : ℝ) / q
    refine ⟨x, ?_, (exists_decoder_with_outliers_iff (r := fun _ ↦ r) (fun _ ↦ hr) hR f).mpr ?_⟩
    · intro i
      have hle : i.val / d ≤ q := Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul hd).mpr (i.isLt.trans_le ht))
      exact ⟨div_nonneg (Nat.cast_nonneg _) hq'.le,
        (div_le_one hq').mpr (by exact_mod_cast hle)⟩
    · intro B hB
      obtain ⟨i, hi, j, hj, hij⟩ := separated_after_deletions hd hsize B hB
      have hj' : ((i.val / d : ℕ) : ℝ) + 1 ≤ ((j.val / d : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hij
      have hgap : 1 ≤ (q : ℝ) * (x j - x i) := by
        unfold x
        rw [mul_sub, mul_div_cancel₀ _ hq'.ne', mul_div_cancel₀ _ hq'.ne']
        linarith only [hj']
      have hx : x i < x j := sub_pos.mp (pos_of_mul_pos_right
        (lt_of_lt_of_le zero_lt_one hgap) hq'.le)
      refine ⟨i, hi, j, hj, hx, ?_⟩
      have h₁ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx.le)
      have h₂ := mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
      linarith only [h₁, h₂]

end MathEconLib.Examples.Econometrics.AffineSlopeRecovery
