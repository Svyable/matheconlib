/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalRounding
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Interval compression of a fixed call surface

The gap of a single cell peaks at its weighted mean. Distinct interval cells
cannot both straddle one strike, so combining consecutive blocks takes a maximum.
The table below stores a report and a worst strike along with the value.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP
open Finset MathEconLib.Probability

variable {S B α : Type*}

/-- A plan with at most k+1 labels, including a candidate worst strike. -/
structure Plan (S α : Type*) (k : ℕ) where
  value : α
  strike : α
  report : S → Fin (k + 1)

section Algorithm
variable [LinearOrder α] (x : S → α) (block : Finset S → α × α)

/-- A table state immediately after a price. The strict cut preserves ties. -/
def after (all : Finset S) (i : S) := all.filter fun j => x i < x j

/-- The first block of the current suffix, including the pivot. -/
def through (s : Finset S) (i : S) := s.filter fun j => x j ≤ x i

/-- The single-cell alternative also handles the empty suffix. -/
def pool (k : ℕ) (s : Finset S) : Plan S α k :=
  let z := block s
  ⟨z.1, z.2, fun _ => 0⟩

/-- Extend a suffix solution and keep the strike of the more expensive part. -/
def prepend {k : ℕ} (s : Finset S) (i : S) (tail : Plan S α k) : Plan S α (k + 1) :=
  let z := block (through x s i)
  ⟨max z.1 tail.value, if tail.value ≤ z.1 then z.2 else tail.strike,
    fun j => if x j ≤ x i then 0 else (tail.report j).succ⟩

/-- Minimize over one row of candidate cuts. Ties keep the incumbent. -/
def best {k : ℕ} (seed : Plan S α k) : List (Plan S α k) → Plan S α k
  | [] => seed
  | a :: l =>
    let b := best seed l
    if a.value < b.value then a else b

/-- The Bellman table. The previous row is evaluated once on every strict
suffix before the next row is queried. Supply the list of all states.
The block oracle returns the one-cell error and a maximizing strike. -/
def table [DecidableEq S] (all : Finset S) (states : List S) : (k : ℕ) → Finset S → Plan S α k
  | 0 => pool block 0
  | k + 1 =>
    let prev := table all states k
    let row := states.map fun i => (i, prev (after x all i))
    fun s => best (pool block (k + 1) s)
      ((row.filter fun z => decide (z.1 ∈ s)).map fun z => prepend x block s z.1 z.2)
end Algorithm

section TableProof
variable [LinearOrder α] (x : S → α) (block : Finset S → α × α)

private theorem best_spec {k : ℕ} (seed : Plan S α k) (l : List (Plan S α k)) :
    (best seed l = seed ∨ best seed l ∈ l) ∧ (best seed l).value ≤ seed.value ∧
    ∀ a ∈ l, (best seed l).value ≤ a.value := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    rw [best]
    dsimp only
    split
    · rename_i h
      refine ⟨Or.inr (List.mem_cons_self ..), h.le.trans ih.2.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      exact h.le.trans (ih.2.2 b hb)
    rename_i h
    refine ⟨ih.1.imp_right (List.mem_cons_of_mem _), ih.2.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_of_not_gt h
    exact ih.2.2 b hb

/-- An interval partition of prices, with arbitrary names for the cells. -/
def intervals (r : S → B) : Prop :=
  ∀ i j l, x i ≤ x j → x j ≤ x l → r i = r l → r i = r j

/-- A certificate in terms of the individual blocks. -/
def realizes {k : ℕ} (s : Finset S) (a : Plan S α k) : Prop :=
  intervals x a.report ∧
  (∀ b, (block (s.filter fun j => a.report j = b)).1 ≤ a.value) ∧
    ∃ b, block (s.filter fun j => a.report j = b) = (a.value, a.strike)

private theorem pooled (h0 : ∀ s, (block ∅).1 ≤ (block s).1) (s : Finset S) (k : ℕ) :
    realizes x block s (pool block k s) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun b => ?_, 0, ?_⟩
  · by_cases e : (0 : Fin (k + 1)) = b
    · simp [pool, e]
    simpa [pool, e] using h0 s
  simp [pool]

private theorem join {k : ℕ} (all s : Finset S) (i : S)
    (hs : s ⊆ all) (up : ∀ j ∈ all, x i < x j → j ∈ s) (a : Plan S α k)
    (ha : realizes x block (after x all i) a) :
    realizes x block s (prepend x block s i a) := by
  let t := prepend x block s i a
  have first : (s.filter fun j => t.report j = 0) = through x s i := by
    ext j
    simp [t, prepend, through]
  have rest (b : Fin (k + 1)) : (s.filter fun j => t.report j = b.succ) =
      ((after x all i).filter fun j => a.report j = b) := by
    ext j
    simp only [mem_filter, t, prepend, after]
    split <;> simp <;> grind
  change intervals x t.report ∧ (∀ b, (block (s.filter fun j => t.report j = b)).1 ≤ t.value) ∧
    ∃ b, block (s.filter fun j => t.report j = b) = (t.value, t.strike)
  refine ⟨?_, ?_, ?_⟩
  · intro l j m lj jm e
    have h := ha.1 l j m lj jm
    simp only [t, prepend] at e ⊢
    split_ifs at * <;> simp_all <;> grind
  · intro b
    cases b using Fin.cases with
    | zero => rw [first]; exact le_max_left _ _
    | succ b => rw [rest]; exact (ha.2.1 b).trans (le_max_right _ _)
  by_cases h : a.value ≤ (block (through x s i)).1
  · exact ⟨0, by rw [first]; simp [t, prepend, h, max_eq_left h]⟩
  obtain ⟨b, hb⟩ := ha.2.2
  exact ⟨b.succ, by rw [rest, hb]; simp [t, prepend, h, max_eq_right (le_of_not_ge h)]⟩

variable [DecidableEq S] (all : Finset S) (states : List S)

/-- A query is a suffix of the full price order. -/
def suffix (s : Finset S) : Prop :=
  s ⊆ all ∧ ∀ i ∈ s, ∀ j ∈ all, x i < x j → j ∈ s

private theorem next_suffix (i : S) : suffix x all (after x all i) :=
  ⟨filter_subset _ _, fun _ hj _ hl h =>
    mem_filter.mpr ⟨hl, lt_trans (mem_filter.mp hj).2 h⟩⟩

private theorem step (cover : ∀ i ∈ all, i ∈ states) (k : ℕ) (s : Finset S) (hs : s ⊆ all) :
    let ans := table x block all states (k + 1) s
    let optionAt := fun i => prepend x block s i (table x block all states k (after x all i))
    (ans = pool block (k + 1) s ∨ ∃ i ∈ s, ans = optionAt i) ∧
    ans.value ≤ (block s).1 ∧ ∀ i ∈ s, ans.value ≤ (optionAt i).value := by
  let row := states.map fun i => (i, table x block all states k (after x all i))
  let l := (row.filter fun z => decide (z.1 ∈ s)).map fun z => prepend x block s z.1 z.2
  have mem (a : Plan S α (k + 1)) : a ∈ l ↔
      ∃ i ∈ s, a = prepend x block s i (table x block all states k (after x all i)) := by
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      obtain ⟨hz', hi⟩ := List.mem_filter.mp hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz'
      exact ⟨i, of_decide_eq_true hi, rfl⟩
    rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨(i, table x block all states k (after x all i)),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, cover _ (hs hi), rfl⟩, decide_eq_true hi⟩, rfl⟩
  have h := best_spec (pool block (k + 1) s) l
  exact ⟨h.1.imp_right (mem _).mp, h.2.1, fun i hi => h.2.2 _ ((mem _).mpr ⟨i, hi, rfl⟩)⟩

/-- The chosen value and strike come from the same returned cell. -/
theorem table_realizes (cover : ∀ i ∈ all, i ∈ states)
    (h0 : ∀ s, (block ∅).1 ≤ (block s).1) (k : ℕ) (s : Finset S) (hs : suffix x all s) :
    realizes x block s (table x block all states k s) := by
  induction k generalizing s with
  | zero => exact pooled x block h0 s 0
  | succ k ih =>
    rcases (step x block all states cover k s hs.1).1 with h | ⟨i, hi, h⟩
    · rw [h]
      exact pooled x block h0 s _
    rw [h]
    exact join x block all s i hs.1 (hs.2 i hi) _ (ih _ (next_suffix x all i))

end TableProof

end MathEconLib.Examples.CompressedCall.IntervalDP
