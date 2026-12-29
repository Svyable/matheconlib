/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.GreedyCall
import Mathlib.Tactic.Linarith

/-!
# Indexed interval compression

Prices are supplied in nondecreasing order on Fin n. Build cumulative mass
and first moment once. All block endpoints are half-open indices. Binary
search finds both the last passing pivot and the first price strictly above
a strike. No sublist or filtered finite set is constructed by the solver.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP.Indexed
open Finset MathEconLib.Probability
variable {n : ℕ}

/-- A binary search on the implicit index range. The final two arguments
are the starting index and number of remaining candidates. -/
def probe (ok : Fin n → Bool) : ℕ → ℕ → ℕ → Option (Fin n)
  | 0, _, _ => none
  | d + 1, a, len =>
    let m := len / 2
    if len = 0 then none
    else if h : a + m < n then
      let i : Fin n := ⟨a + m, h⟩
      if ok i then some ((probe ok d (a + (m + 1)) (len - (m + 1))).getD i)
      else probe ok d a m
    else none

private theorem probe_list (ok : Fin n → Bool) (d a : ℕ) (l : List (Fin n))
    (idx : ∀ j (h : j < l.length), (l[j]).val = a + j) :
    probe ok d a l.length = seek ok d l := by
  induction d generalizing a l with
  | zero => rfl
  | succ d ih =>
    by_cases z : l.length = 0
    · rw [List.length_eq_zero_iff.mp z]
      simp [probe, seek]
    let m := l.length / 2
    have hm : m < l.length := by unfold m; omega
    have hn : a + m < n := (idx m hm) ▸ l[m].isLt
    have mid : (⟨a + m, hn⟩ : Fin n) = l[m] := Fin.ext (idx m hm).symm
    have left := ih a (l.take m) (by
      intro j hj
      rw [List.getElem_take]
      exact idx _ _)
    have right := ih (a + (m + 1)) (l.drop (m + 1)) (by
      intro j hj
      rw [List.getElem_drop, idx]
      omega)
    rw [List.length_take, min_eq_left hm.le] at left
    rw [List.length_drop] at right
    simp only [probe, seek, ite_eq_right z, dite_eq_left hn, mid,
      List.drop_eq_getElem_cons hm, left, right]

/-- Same branch and tie choices as binary search on the full ordered list. -/
theorem probe_eq (ok : Fin n → Bool) :
    probe ok (n.log2 + 1) 0 n = seek ok (n.log2 + 1) (List.finRange n) := by
  have h := probe_list ok (n.log2 + 1) 0 (List.finRange n) (by simp)
  simpa only [List.length_finRange] using h

variable (x w : Fin n → ℚ)

/-- Half-open endpoint after all occurrences of a price. -/
def upper (t : ℚ) : ℕ :=
  match probe (fun i => decide (x i ≤ t)) (n.log2 + 1) 0 n with
  | none => 0
  | some i => i.val + 1

theorem upper_le (t : ℚ) : upper x t ≤ n := by
  unfold upper
  split
  · exact Nat.zero_le _
  · exact Fin.isLt _

private theorem ordered : (List.finRange n).Pairwise fun i j => i ≤ j := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.le_def, Fin.val_cast]
  exact hij.le

/-- The lookup includes every tie and excludes every strictly higher price. -/
theorem upper_spec (hx : Monotone x) (t : ℚ) (i : Fin n) : i.val < upper x t ↔ x i ≤ t := by
  let ok := fun j => decide (x j ≤ t)
  have down (a b : Fin n) (h : a ≤ b) (hb : ok b) : ok a :=
    decide_eq_true ((hx h).trans (of_decide_eq_true hb))
  have hs := seek_spec id ok down (n.log2 + 1) (List.finRange n) ordered
    (by rw [List.length_finRange]; exact Nat.lt_log2_self)
  unfold upper
  rw [probe_eq]
  cases e : seek ok (n.log2 + 1) (List.finRange n) <;> rw [e] at hs
  · exact ⟨fun h => (Nat.not_lt_zero _ h).elim,
      fun h => (hs i (by simp) (decide_eq_true h)).elim⟩
  · rename_i j
    exact ⟨fun h => (hx (show i ≤ j from Nat.le_of_lt_succ h)).trans (of_decide_eq_true hs.2.1),
      fun h => Nat.lt_succ_of_le (hs.2.2 i (by simp) (decide_eq_true h))⟩

private def extend (f : Fin n → ℚ) (z : Array ℚ) (i : ℕ) : Array ℚ :=
  z.push (z[i]?.getD 0 + if h : i < n then f ⟨i, h⟩ else 0)

/-- Linear accumulation, including the zero at index zero. -/
def sums (f : Fin n → ℚ) : Array ℚ := (List.range n).foldl (extend f) #[0]

private theorem invariant (f : Fin n → ℚ) (m : ℕ) (hm : m ≤ n) :
    let z := (List.range m).foldl (extend f) #[0]
    z.size = m + 1 ∧ ∀ j ≤ m, z[j]? = some (∑ i : Fin n with i.val < j, f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨sz, entries⟩ := ih (by omega)
    let z := (List.range m).foldl (extend f) #[0]
    have hi : m < n := hm
    let a : Fin n := ⟨m, hi⟩
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, extend, Array.size_push, sz,
      Array.getElem?_push, entries m le_rfl, Option.getD, dite_eq_left hi]
    refine ⟨rfl, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst j
      have eq : (univ.filter fun i : Fin n => i.val < m + 1) =
          insert a (univ.filter fun i => i.val < m) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a]
        omega
      rw [ite_eq_left rfl, eq, sum_insert (by simp [a]), add_comm]
    rw [ite_eq_right e]
    exact entries j (by omega)

theorem sums_eq (f : Fin n → ℚ) {j : ℕ} (hj : j ≤ n) :
    (sums f)[j]?.getD 0 = ∑ i : Fin n with i.val < j, f i := by
  unfold sums
  rw [(invariant f n le_rfl).2 j hj]
  rfl

end MathEconLib.Examples.CompressedCall.IntervalDP.Indexed
