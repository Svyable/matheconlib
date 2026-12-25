/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.FairDivision.Indivisible.PrefixResidual

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted quantitative picking-sequence certificates

A signed prefix ledger controls the weighted envy bill against the evaluator's nonincreasing
suffix envelope. The early deletion count is exact in every prefix, and no distinct weighted
allocation or greedy trace model is needed.

The weighted one-removal prefix characterization is Theorem 3.1 of Mithun Chakraborty,
Ulrike Schmidt-Kraepelin and Warut Suksompong (2021), *Picking Sequences and Monotonicity in
Weighted Fair Division*, [arXiv:2104.14347](https://arxiv.org/abs/2104.14347).
This is a quantitative all-budget transport; no priority claim is made.
-/

@[expose] public section

namespace MathEconLib.FairDivision

private def finitePrefix {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (n : ℕ) :
    Finset (Fin m) :=
  Finset.univ.filter fun t ↦ (t : ℕ) < n ∧ p t

private theorem mem_finitePrefix {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (n : ℕ) (t : Fin m) : t ∈ finitePrefix p n ↔ (t : ℕ) < n ∧ p t := by
  change t ∈ Finset.univ.filter (fun u : Fin m ↦ (u : ℕ) < n ∧ p u) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem finitePrefix_succ {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (n : ℕ) (hn : n < m) :
    finitePrefix p (n + 1) =
      if p ⟨n, hn⟩ then insert ⟨n, hn⟩ (finitePrefix p n) else finitePrefix p n := by
  let t : Fin m := ⟨n, hn⟩
  by_cases h : p t
  · rw [ite_eq_left h]
    ext u
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hu
      by_cases he : (u : ℕ) = n
      · exact Or.inl (Fin.ext he)
      · exact Or.inr ⟨by omega, hu.2⟩
    · rintro (rfl | hu)
      · exact ⟨by simp, h⟩
      · exact ⟨by omega, hu.2⟩
  · rw [ite_eq_right h]
    ext u
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      have hne : (u : ℕ) ≠ n := by
        intro he
        have heq : u = t := Fin.ext he
        exact h (heq ▸ hu.2)
      exact ⟨by omega, hu.2⟩
    · intro hu
      exact ⟨by omega, hu.2⟩

private theorem card_finitePrefix_succ {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (n : ℕ) (hn : n < m) :
    (finitePrefix p (n + 1)).card = (finitePrefix p n).card +
      if p ⟨n, hn⟩ then 1 else 0 := by
  rw [finitePrefix_succ p n hn]
  by_cases hp : p ⟨n, hn⟩
  · simp only [ite_eq_left hp]
    apply Finset.card_insert_of_notMem
    simp [finitePrefix]
  · simp only [ite_eq_right hp, add_zero]

private def dropPred {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) (t : Fin m) : Prop :=
  turn t = j ∧ prefixTurnCount turn j ((t : ℕ) + 1) ≤ k

private instance {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) : DecidablePred (dropPred turn j k) :=
  fun t ↦ by unfold dropPred; infer_instance

private def earlyDrop {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) : Finset (Fin m) :=
  finitePrefix (dropPred turn j k) m

private theorem mem_earlyDrop {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) (t : Fin m) :
    t ∈ earlyDrop turn j k ↔ dropPred turn j k t := by
  simp [earlyDrop, finitePrefix]

private theorem dropPrefix_card {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) (n : ℕ) (hn : n ≤ m) :
    (finitePrefix (dropPred turn j k) n).card = min k (prefixTurnCount turn j n) := by
  induction n with
  | zero => simp [finitePrefix, prefixTurnCount]
  | succ n ih =>
    have hnm : n < m := by omega
    have hJ := card_finitePrefix_succ (fun t ↦ turn t = j) n hnm
    change prefixTurnCount turn j (n + 1) = prefixTurnCount turn j n +
      (if turn ⟨n, hnm⟩ = j then 1 else 0) at hJ
    rw [card_finitePrefix_succ _ n hnm, ih (by omega)]
    by_cases hj : turn ⟨n, hnm⟩ = j
    · simp only [ite_eq_left hj] at hJ
      have hD : dropPred turn j k ⟨n, hnm⟩ ↔ prefixTurnCount turn j n + 1 ≤ k := by
        change (turn ⟨n, hnm⟩ = j ∧ prefixTurnCount turn j (n + 1) ≤ k) ↔ _
        simp [hj, hJ]
      rw [hJ]
      by_cases hle : prefixTurnCount turn j n + 1 ≤ k
      · rw [ite_eq_left (hD.mpr hle)]
        omega
      · rw [ite_eq_right (fun hd ↦ hle (hD.mp hd))]
        omega
    · simp only [ite_eq_right hj, add_zero] at hJ
      have hnD : ¬ dropPred turn j k ⟨n, hnm⟩ := fun hd ↦ hj hd.1
      rw [ite_eq_right hnD, add_zero, hJ]

private theorem earlyDrop_card_le {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) :
    (earlyDrop turn j k).card ≤ k := by
  rw [earlyDrop, dropPrefix_card turn j k m le_rfl]
  exact min_le_left _ _

private theorem keepPrefix_card {m : ℕ} {I : Type*} [DecidableEq I]
    (turn : Fin m → I) (j : I) (k : ℕ) (n : ℕ) (hn : n ≤ m) :
    (finitePrefix (fun t ↦ turn t = j ∧ t ∉ earlyDrop turn j k) n).card =
      prefixTurnCount turn j n - k := by
  have hEq : finitePrefix (fun t ↦ turn t = j ∧ t ∉ earlyDrop turn j k) n =
      finitePrefix (fun t ↦ turn t = j) n \ finitePrefix (dropPred turn j k) n := by
    ext t
    rw [mem_finitePrefix, Finset.mem_sdiff, mem_finitePrefix, mem_finitePrefix, mem_earlyDrop]
    constructor
    · rintro ⟨ht, hj, hnD⟩
      exact ⟨⟨ht, hj⟩, fun hd ↦ hnD hd.2⟩
    · rintro ⟨⟨ht, hj⟩, hnD⟩
      exact ⟨ht, hj, fun hd ↦ hnD ⟨ht, hd⟩⟩
  have hSub : finitePrefix (dropPred turn j k) n ⊆ finitePrefix (fun t ↦ turn t = j) n := by
    intro t ht
    have ht' := (mem_finitePrefix _ _ _).mp ht
    exact (mem_finitePrefix _ _ _).mpr ⟨ht'.1, ht'.2.1⟩
  rw [hEq, Finset.card_sdiff_of_subset hSub, dropPrefix_card turn j k n hn]
  change prefixTurnCount turn j n - min k (prefixTurnCount turn j n) =
    prefixTurnCount turn j n - k
  omega

/-- Signed sum of the first n terms; n = 0 is the empty prefix. -/
def signedPrefix {m : ℕ} (c : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) < n), c t

private theorem signedPrefix_shift {m : ℕ} (c : Fin (m + 1) → ℝ) (n : ℕ) :
    signedPrefix c (n + 1) = c 0 + signedPrefix (fun t : Fin m ↦ c t.succ) n := by
  unfold signedPrefix
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.val_succ]

/-- A signed coefficient ledger with every prefix sum at most M has weighted sum at most
M times B against any nonincreasing nonnegative sequence bounded by B. The induction
separates the first coefficient and charges the tail at the first sequence value.
This is finite summation by parts with no positivity assumptions on the coefficients. -/
theorem sum_mul_le_of_signedPrefix {m : ℕ} (c y : Fin m → ℝ) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hy : Antitone y)
    (hBound : ∀ t, 0 ≤ y t ∧ y t ≤ B)
    (hc : ∀ n ≤ m, signedPrefix c n ≤ M) :
    (∑ t, c t * y t) ≤ M * B := by
  induction m generalizing M B with
  | zero =>
    simpa using mul_nonneg hM hB
  | succ m ih =>
    have hc₀ := hc 1 (by omega)
    rw [signedPrefix_shift c 0] at hc₀
    have hz : signedPrefix (fun t : Fin m ↦ c t.succ) 0 = 0 := by simp [signedPrefix]
    rw [hz, add_zero] at hc₀
    have ht : (∑ t : Fin m, c t.succ * y t.succ) ≤ (M - c 0) * y 0 := by
      apply ih (fun t ↦ c t.succ) (fun t ↦ y t.succ)
      · exact sub_nonneg.mpr hc₀
      · exact (hBound 0).1
      · intro a b hab
        exact hy (Fin.succ_le_succ_iff.mpr hab)
      · intro t
        exact ⟨(hBound t.succ).1, hy (Fin.zero_le _)⟩
      · intro n hn
        have h := hc (n + 1) (by omega)
        rw [signedPrefix_shift] at h
        linarith
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ c 0 * y 0 + (M - c 0) * y 0 := add_le_add le_rfl ht
      _ = M * y 0 := by ring
      _ ≤ M * B := mul_le_mul_of_nonneg_left (hBound 0).2 hM


variable {I Good : Type*} [DecidableEq I] [DecidableEq Good]
variable {G : Finset Good} {w : I → Good → ℝ} {turn : Fin G.card → I}

/-- Weighted prefix excess after the first k turns of j are removed. -/
noncomputable def weightedPrefixGap {m : ℕ} (turn : Fin m → I) (i j : I) (wi wj : ℝ)
    (k n : ℕ) : ℝ :=
  max 0 ((↑(prefixTurnCount turn j n - k) : ℝ) / wj - prefixTurnCount turn i n / wi)

/-- The maximum positive weighted prefix excess, including the empty prefix. -/
noncomputable def weightedPrefixResidual {m : ℕ} (turn : Fin m → I) (i j : I) (wi wj : ℝ)
    (k : ℕ) : ℝ := by
  classical
  exact ((Finset.range (m + 1)).image (weightedPrefixGap turn i j wi wj k)).max'
    (by exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩⟩)

/-- Each prefix excess is bounded by the maximal positive excess. -/
theorem weightedPrefixGap_le_residual {m : ℕ} (turn : Fin m → I) (i j : I) (wi wj : ℝ)
    (k n : ℕ) (hn : n ≤ m) : weightedPrefixGap turn i j wi wj k n ≤
      weightedPrefixResidual turn i j wi wj k := by
  classical
  unfold weightedPrefixResidual
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)

/-- A prefix attaining the maximum exists. -/
theorem exists_weightedPrefixResidual_eq {m : ℕ} (turn : Fin m → I) (i j : I) (wi wj : ℝ)
    (k : ℕ) : ∃ n ≤ m, weightedPrefixGap turn i j wi wj k n =
      weightedPrefixResidual turn i j wi wj k := by
  classical
  have hmem : weightedPrefixResidual turn i j wi wj k ∈
      (Finset.range (m + 1)).image (weightedPrefixGap turn i j wi wj k) := by
    unfold weightedPrefixResidual
    exact Finset.max'_mem _ _
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hmem
  exact ⟨n, by have := Finset.mem_range.mp hn; omega, he⟩

/-- Nonnegativity holds even when no goods have been picked. -/
theorem weightedPrefixResidual_nonneg {m : ℕ} (turn : Fin m → I) (i j : I) (wi wj : ℝ)
    (k : ℕ) : 0 ≤ weightedPrefixResidual turn i j wi wj k :=
  (le_max_left _ _).trans (weightedPrefixGap_le_residual turn i j wi wj k 0 (Nat.zero_le _))

/-- The weighted prefix residual bounds normalized envy for all greedy tie policies.
Delete the earliest k turns of j. The suffix envelope is exact at i-turns and dominates
the chosen goods' values at j-turns. Its nonincreasing values price the signed prefix ledger. -/
theorem GreedyTrace.exists_weighted_removal_residual_le (τ : GreedyTrace G w turn)
    (hw : NonnegOn G w) (hu : ∀ a g, g ∈ G → w a g ≤ 1)
    (i j : I) {wi wj : ℝ} (hwj : 0 < wj) (k : ℕ) :
    ∃ R ⊆ bundle τ.alloc j, R.card ≤ k ∧
      max 0 (bundleValue w i (bundle τ.alloc j \ R) / wj -
        bundleValue w i (bundle τ.alloc i) / wi) ≤ weightedPrefixResidual turn i j wi wj k := by
  classical
  let D := earlyDrop turn j k
  let picks (a : I) := Finset.univ.filter fun t ↦ turn t = a
  let J := picks j \ D
  let v := τ.pick.toEmbedding.trans (Function.Embedding.subtype (· ∈ G))
  let z (t : Fin G.card) := w i (τ.pick t)
  have hD : D ⊆ picks j := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_earlyDrop turn j k t).mp ht).1⟩
  have hDcard : D.card ≤ k := earlyDrop_card_le turn j k
  have hR : D.map v ⊆ bundle τ.alloc j := by
    rw [τ.bundle_alloc]
    exact Finset.map_subset_map.mpr hD
  have hMap : bundle τ.alloc j \ D.map v = J.map v := by
    rw [τ.bundle_alloc]
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_map]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hn⟩
      exact ⟨t, Finset.mem_sdiff.mpr ⟨ht, fun h ↦ hn ⟨t, h, rfl⟩⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' := Finset.mem_sdiff.mp ht
      refine ⟨⟨t, ht'.1, rfl⟩, ?_⟩
      rintro ⟨u, hu, he⟩
      exact ht'.2 ((v.injective he) ▸ hu)
  let later (t : Fin G.card) := (Finset.univ.filter fun u ↦ t ≤ u).image z
  have laterNonempty (t : Fin G.card) : (later t).Nonempty :=
    ⟨z t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
  let y (t : Fin G.card) := (later t).max' (laterNonempty t)
  have yMem (t : Fin G.card) : y t ∈ later t := Finset.max'_mem _ _
  have zLe (t : Fin G.card) : z t ≤ y t :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
  have yMono : Antitone y := by
    intro a b hab
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (yMem b)
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.trans (Finset.mem_filter.mp hu).2⟩, he⟩)
  have yBound (t : Fin G.card) : 0 ≤ y t ∧ y t ≤ 1 := by
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp (yMem t)
    exact ⟨(hw i _ (τ.pick t).2).trans (zLe t), he ▸ hu i _ (τ.pick u).2⟩
  have iExact (t : Fin G.card) (ht : turn t = i) : z t = y t := by
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (yMem t)
    apply le_antisymm (zLe t)
    rw [← he]
    dsimp [z]
    rw [← ht]
    exact τ.greedy (Finset.mem_filter.mp hu).2
  let c (t : Fin G.card) :=
    (if turn t = j ∧ t ∉ D then 1 / wj else 0) -
      (if turn t = i then 1 / wi else 0)
  have hc (n : ℕ) (hn : n ≤ G.card) :
      signedPrefix c n ≤ weightedPrefixResidual turn i j wi wj k := by
    let A := Finset.univ.filter fun t : Fin G.card ↦ (t : ℕ) < n
    have hJsum : (∑ t ∈ A, if turn t = j ∧ t ∉ D then 1 / wj else 0) =
        (↑(prefixTurnCount turn j n - k) : ℝ) / wj := by
      rw [← Finset.sum_filter]
      have he : A.filter (fun t ↦ turn t = j ∧ t ∉ D) =
          finitePrefix (fun t ↦ turn t = j ∧ t ∉ earlyDrop turn j k) n := by
        ext t
        simp [A, D, finitePrefix]
      rw [he, Finset.sum_const, keepPrefix_card turn j k n hn]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    have hIsum : (∑ t ∈ A, if turn t = i then 1 / wi else 0) =
        (↑(prefixTurnCount turn i n) : ℝ) / wi := by
      rw [← Finset.sum_filter, Finset.sum_const]
      rw [show (A.filter (fun t ↦ turn t = i)).card = prefixTurnCount turn i n by
        simp [A, prefixTurnCount, Finset.filter_filter]]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    change (∑ t ∈ A, c t) ≤ _
    simp only [c, Finset.sum_sub_distrib]
    rw [hJsum, hIsum]
    exact (le_max_right _ _).trans (weightedPrefixGap_le_residual turn i j wi wj k n hn)
  have hM := weightedPrefixResidual_nonneg turn i j wi wj k
  have hSum := sum_mul_le_of_signedPrefix c y hM zero_le_one yMono yBound hc
  rw [mul_one] at hSum
  have hJVal : bundleValue w i (bundle τ.alloc j \ D.map v) ≤ ∑ t ∈ J, y t := by
    rw [hMap, bundleValue, Finset.sum_map]
    exact Finset.sum_le_sum fun t _ ↦ zLe t
  have hIVal : bundleValue w i (bundle τ.alloc i) = ∑ t ∈ picks i, y t := by
    rw [τ.bundle_alloc, bundleValue, Finset.sum_map]
    exact Finset.sum_congr rfl (fun t ht ↦ iExact t (Finset.mem_filter.mp ht).2)
  have hCoeffJ : (∑ t : Fin G.card, (if turn t = j ∧ t ∉ D then 1 / wj else 0) * y t) =
      (∑ t ∈ J, y t) / wj := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun t ↦ turn t = j ∧ t ∉ D) = J := by
      ext t
      simp [J, picks]
    rw [he, ← Finset.mul_sum]
    ring
  have hCoeffI : (∑ t : Fin G.card, (if turn t = i then 1 / wi else 0) * y t) =
      (∑ t ∈ picks i, y t) / wi := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    change 1 / wi * (∑ t ∈ picks i, y t) = _
    ring
  simp only [c, sub_mul, Finset.sum_sub_distrib] at hSum
  rw [hCoeffJ, hCoeffI] at hSum
  refine ⟨D.map v, hR, by simpa using hDcard, max_le hM ?_⟩
  rw [hIVal]
  exact (sub_le_sub_right (div_le_div_of_nonneg_right hJVal hwj.le) _).trans hSum

/-- At a common binary valuation, every removal on every greedy trace retains at least
the weighted prefix excess at the chosen cutoff. -/
theorem GreedyTrace.marked_weighted_residual_ge (i j : I) {wi wj : ℝ}
    (hwj : 0 < wj) (k : ℕ) {H : Finset Good} (hH : H ⊆ G)
    (τ : GreedyTrace G (markedWeight (I := I) H) turn) {R : Finset Good}
    (hR : R ⊆ bundle τ.alloc j) (hk : R.card ≤ k) :
    weightedPrefixGap turn i j wi wj k H.card ≤
      max 0 (bundleValue (markedWeight H) i (bundle τ.alloc j \ R) / wj -
        bundleValue (markedWeight H) i (bundle τ.alloc i) / wi) := by
  have hs : bundleValue (markedWeight H) i (bundle τ.alloc j \ R) +
      bundleValue (markedWeight H) i R =
      bundleValue (markedWeight H) i (bundle τ.alloc j) := by
    unfold bundleValue
    exact Finset.sum_sdiff hR
  have hb : bundleValue (markedWeight H) i R ≤ (R.card : ℝ) := by
    unfold bundleValue
    calc
      _ ≤ ∑ _ ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun g _ ↦ by
        simp only [markedWeight]
        split <;> norm_num)
      _ = _ := by simp
  have hk' : (R.card : ℝ) ≤ k := by exact_mod_cast hk
  rw [τ.bundleValue_marked_eq_prefixTurnCount hH i j] at hs
  have hRemain : (↑(prefixTurnCount turn j H.card - k) : ℝ) ≤
      bundleValue (markedWeight H) i (bundle τ.alloc j \ R) := by
    by_cases h : prefixTurnCount turn j H.card ≤ k
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      unfold bundleValue
      exact Finset.sum_nonneg fun g _ ↦ by
        simp only [markedWeight]
        split <;> norm_num
    · rw [Nat.cast_sub (le_of_lt (lt_of_not_ge h))]
      linarith
  unfold weightedPrefixGap
  rw [τ.bundleValue_marked_eq_prefixTurnCount hH i i]
  exact max_le_max le_rfl (sub_le_sub_right (div_le_div_of_nonneg_right hRemain hwj.le) _)

/-- Exact weighted universal positive envy threshold for any deletion budget.
The upper certificate and common binary attaining valuations both quantify over
arbitrary greedy tie policies. The two entitlements are strictly positive. -/
theorem weightedPrefixResidual_le_iff_universal (i j : I) {wi wj : ℝ}
    (_hwi : 0 < wi) (hwj : 0 < wj) (k : ℕ) {q : ℝ} :
    weightedPrefixResidual turn i j wi wj k ≤ q ↔
      ∀ w : I → Good → ℝ, NonnegOn G w → (∀ a g, g ∈ G → w a g ≤ 1) →
        ∀ τ : GreedyTrace G w turn, ∃ R ⊆ bundle τ.alloc j, R.card ≤ k ∧
          max 0 (bundleValue w i (bundle τ.alloc j \ R) / wj -
            bundleValue w i (bundle τ.alloc i) / wi) ≤ q := by
  constructor
  · intro h w hw hu τ
    obtain ⟨R, hR, hk, hV⟩ := τ.exists_weighted_removal_residual_le hw hu i j hwj k
    exact ⟨R, hR, hk, hV.trans h⟩
  · intro h
    obtain ⟨t, ht, hmax⟩ := exists_weightedPrefixResidual_eq turn i j wi wj k
    obtain ⟨H, hHG, hHcard⟩ := Finset.exists_subset_card_eq ht
    have hNonneg : NonnegOn G (markedWeight (I := I) H) := by
      intro a g hg
      simp only [markedWeight]
      split <;> norm_num
    have hUpper : ∀ (a : I) g, g ∈ G → markedWeight H a g ≤ 1 := by
      intro a g hg
      simp only [markedWeight]
      split <;> norm_num
    obtain ⟨τ⟩ := nonempty_greedyTrace G (markedWeight (I := I) H) turn
    obtain ⟨R, hR, hk, hV⟩ := h _ hNonneg hUpper τ
    have hge := GreedyTrace.marked_weighted_residual_ge (wi := wi) i j hwj k hHG τ hR hk
    rw [hHcard, hmax] at hge
    exact hge.trans hV

omit [DecidableEq Good] in
/-- Equal unit entitlements recover the previously certified unweighted residual.
This is a composition of the two universal guarantees, not a new counting proof. -/
theorem weightedPrefixResidual_one (i j : I) (k : ℕ) :
    weightedPrefixResidual turn i j 1 1 k = (↑(prefixDeficit turn i j - k) : ℝ) := by
  classical
  apply le_antisymm
  · apply (weightedPrefixResidual_le_iff_universal (turn := turn) i j zero_lt_one zero_lt_one k).mpr
    intro w hw hu τ
    obtain ⟨R, hR, hk, hV⟩ := τ.exists_removal_residual_le hw hu i j k
    exact ⟨R, hR, hk, by simpa only [div_one] using hV⟩
  · apply (prefixResidual_le_iff_universal (turn := turn) i j k).mpr
    intro w hw hu τ
    obtain ⟨R, hR, hk, hV⟩ := τ.exists_weighted_removal_residual_le
      hw hu i j (wi := 1) (wj := 1) zero_lt_one k
    exact ⟨R, hR, hk, by simpa only [div_one] using hV⟩

end MathEconLib.FairDivision
