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

private theorem finitePrefix_succ {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (n : ℕ) (hn : n < m) :
    finitePrefix p (n + 1) =
      if p ⟨n, hn⟩ then insert ⟨n, hn⟩ (finitePrefix p n) else finitePrefix p n := by
  let t : Fin m := ⟨n, hn⟩
  by_cases h : p t
  · rw [show p ⟨n,hn⟩ from h, ite_true] -- replaced below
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
      have hne : (u : ℕ) ≠ n := fun he ↦ h (Fin.ext he ▸ hu.2)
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
  simp [earlyDrop, finitePrefix, t.isLt]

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
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      mem_earlyDrop, dropPred]
    constructor
    · rintro ⟨ht, hj, hnD⟩
      exact ⟨⟨ht, hj⟩, fun hd ↦ hnD hd.2⟩
    · rintro ⟨⟨ht, hj⟩, hnD⟩
      exact ⟨ht, hj, fun hd ↦ hnD ⟨ht, hd⟩⟩
  have hSub : finitePrefix (dropPred turn j k) n ⊆ finitePrefix (fun t ↦ turn t = j) n := by
    intro t ht
    simp only [finitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, dropPred] at ht ⊢
    exact ⟨ht.1, ht.2.1⟩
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
      _ ≤ c 0 * y 0 + (M - c 0) * y 0 := add_le_add_left ht _
      _ = M * y 0 := by ring
      _ ≤ M * B := mul_le_mul_of_nonneg_left (hBound 0).2 hM

end MathEconLib.FairDivision
