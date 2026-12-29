/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalDP
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact interval compression by greedy decision and parametric search

A block can be extended as long as its peak is acceptable. Every shorter
first block leaves a harder suffix. To test whether a candidate cost c is
at most the unknown optimum, ask whether a complete report can have loss
strictly below c, then negate the answer. This needs neither a mesh of
strikes nor a list of all block costs.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP
open Finset MathEconLib.Probability
variable {S B α : Type*}

/-- The block cost is monotone under arbitrary inclusion, even though the
strike at which it is attained changes. -/
theorem quote_mono [Fintype S] (x : S → ℝ) (p : FinDist S)
    {s t : Finset S} (h : s ⊆ t) : (quote x p.pmf s).1 ≤ (quote x p.pmf t).1 := by
  rw [← (peak x p s).1]
  apply le_trans _ ((peak x p t).2 _)
  generalize (quote x p.pmf s).2 = K
  have up := sum_le_sum_of_subset_of_nonneg h (f := fun i => p.pmf i * max 0 (x i - K))
    (fun i _ _ => mul_nonneg (p.nonneg i) (le_max_left _ _))
  have down := sum_le_sum_of_subset_of_nonneg h
    (f := fun i => p.pmf i * max 0 (x i - K) - p.pmf i * (x i - K))
    (fun i _ _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (p.nonneg i)))
  rw [sum_sub_distrib, sum_sub_distrib] at down
  simp only [gap, max_def]
  split_ifs <;> linarith

/-- Search a sorted list for the final passing pivot. Each recursive
step evaluates the predicate once and discards at least half the list. -/
def seek (ok : S → Bool) : ℕ → List S → Option S
  | 0, _ => none
  | d + 1, l =>
    let mid := l.length / 2
    match l.drop mid with
    | [] => none
    | i :: r =>
      if ok i then some ((seek ok d r).getD i) else seek ok d (l.take mid)

section Order
variable [LinearOrder α] (x : S → α)

private theorem seek_spec (ok : S → Bool) (down : ∀ i j, x i ≤ x j → ok j → ok i)
    (d : ℕ) (l : List S) (ord : l.Pairwise fun i j => x i ≤ x j)
    (len : l.length < 2 ^ d) :
    match seek ok d l with
    | none => ∀ i ∈ l, ¬ ok i
    | some j => j ∈ l ∧ ok j ∧ ∀ i ∈ l, ok i → x i ≤ x j := by
  induction d generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    simp [e, seek]
  | succ d ih =>
    rw [pow_succ] at len
    let m := l.length / 2
    have cut := List.take_append_drop m l
    simp only [seek]
    cases e : l.drop m with
    | nil =>
      have h := congrArg List.length e
      simp only [List.length_drop, List.length_nil, m] at h
      have z : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [z]
    | cons j r =>
      rw [e] at cut
      have hr := congrArg List.length e
      simp only [List.length_drop, List.length_cons, m] at hr
      have pa : (l.take m ++ j :: r).Pairwise fun a b => x a ≤ x b := by
        rw [cut]
        exact ord
      have pair := List.pairwise_append.mp pa
      have right := List.pairwise_cons.mp pair.2.1
      have left (i : S) (hi : i ∈ l.take m) : x i ≤ x j :=
        pair.2.2 i hi j (List.mem_cons_self ..)
      have mem (i : S) (hi : i ∈ l) : i ∈ l.take m ∨ i = j ∨ i ∈ r := by
        have h : i ∈ l.take m ++ j :: r := by rw [cut]; exact hi
        simpa only [List.mem_append, List.mem_cons] using h
      have back (i : S) (h : i ∈ l.take m ∨ i = j ∨ i ∈ r) : i ∈ l := by
        have a : i ∈ l.take m ++ j :: r := by
          simpa only [List.mem_append, List.mem_cons] using h
        rw [cut] at a
        exact a
      by_cases pass : ok j
      · have h := ih r right.2 (by omega)
        cases f : seek ok d r with
        | none =>
          rw [f] at h
          simp only [pass, ite_true, f, Option.getD]
          refine ⟨back j (Or.inr (Or.inl rfl)), pass, fun i hi hp => ?_⟩
          rcases mem i hi with a | rfl | a
          · exact left i a
          · exact le_rfl
          exact (h i a hp).elim
        | some b =>
          rw [f] at h
          have jb : x j ≤ x b := right.1 b h.1
          simp only [pass, ite_true, f, Option.getD]
          refine ⟨back b (Or.inr (Or.inr h.1)), h.2.1, fun i hi hp => ?_⟩
          rcases mem i hi with a | rfl | a
          · exact (left _ a).trans jb
          · exact jb
          exact h.2.2 i a hp
      have h := ih (l.take m) pair.1 (by rw [List.length_take]; unfold m; omega)
      have early (i : S) (hi : i ∈ l) (hp : ok i) : i ∈ l.take m := by
        rcases mem i hi with a | rfl | a
        · exact a
        · contradiction
        exact (pass (down j i (right.1 i a) hp)).elim
      simp only [ite_eq_right pass]
      cases f : seek ok d (l.take m) <;> rw [f] at h
      · exact fun i hi hp => h i (early i hi hp) hp
      exact ⟨back _ (Or.inl h.1), h.2.1, fun i hi hp => h.2.2 i (early i hi hp) hp⟩

variable (block : Finset S → α × α) (l : List S)

/-- Take the longest passing initial block, then recurse on the strict
suffix. With one label left, pool and expose the actual cost. -/
def greedy (ok : α → Bool) : (k : ℕ) → Finset S → Plan S α k
  | 0, s => pool block 0 s
  | k + 1, s =>
    match seek (fun i => ok (block (through x s i)).1) (l.length.log2 + 1) l with
    | none => pool block (k + 1) s
    | some i => prepend x block s i (greedy ok k (after x s i))

/-- Every run is a valid interval plan with a witnessing cell, even if
the requested error tolerance is infeasible. -/
theorem greedy_realizes (mono : Monotone fun s => (block s).1)
    (ok : α → Bool) (k : ℕ) (s : Finset S) :
    realizes x block s (greedy x block l ok k s) := by
  have h0 (t : Finset S) := mono (empty_subset t)
  induction k generalizing s with
  | zero => exact pooled x block h0 s _
  | succ k ih =>
    rw [greedy]
    split
    · exact pooled x block h0 s _
    exact join x block s s _ Subset.rfl (fun _ hj _ => hj) _ (ih _)

end Order

end MathEconLib.Examples.CompressedCall.IntervalDP
