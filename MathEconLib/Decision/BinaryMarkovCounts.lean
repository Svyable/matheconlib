/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Attainable binary Markov transition counts

A path starts at state 0 (false) and has n transitions. Its four counts
(a,b,c,d) record 00,01,10,11 by counting adjacent pairs in the actual path.
The number of possible vectors is exactly 1 + n(n+1)/2.

The zero-switch path is one exceptional vector. For m>0 switches, b and c
are forced by alternation and there are n-m+1 choices of d. The construction
places all 00 self-loops before the first switch and all 11 self-loops
immediately afterward; the remaining switches alternate.

This is a combinatorial support result, not an IID histogram or a statistical
sufficiency theorem. Under strictly positive homogeneous Markov rows each
path represented here has positive probability, so these are also exactly
the supported transition-count vectors. No independence of transitions is
assumed.

## References

Peter Whittle (1955), *Some Distribution and Moment Formulae for the Markov
Chain*, Journal of the Royal Statistical Society Series B 17(2), 235–242,
DOI 10.1111/j.2517-6161.1955.tb00197.x.
Patrick Billingsley (1961), *Statistical Inference for Markov Processes*,
University of Chicago Press.
This elementary binary fixed-start specialization is not a priority claim.
-/

@[expose] public section

open BigOperators
namespace MathEconLib.Decision.BinaryMarkovCounts

/-- The actual ordered adjacent pairs, including the given starting state. -/
def transitionPairs : Bool → List Bool → List (Bool × Bool)
  | _, [] => []
  | s, t :: ts => (s,t) :: transitionPairs t ts

/-- Count a designated ordered transition via native `List.count`. -/
def transitionCount (s : Bool) (path : List Bool) (a b : Bool) : ℕ :=
  (transitionPairs s path).count (a,b)

@[simp] theorem transitionCount_nil (s a b : Bool) :
    transitionCount s [] a b = 0 := rfl

@[simp] theorem transitionCount_cons (s t a b : Bool) (path : List Bool) :
    transitionCount s (t :: path) a b =
      transitionCount t path a b + (if (s,t) == (a,b) then 1 else 0) := by
  simp only [transitionCount, transitionPairs, List.count_cons]

/-- Counts exhaust all transitions, including self-loops. -/
theorem transition_total (s : Bool) (path : List Bool) :
    transitionCount s path false false + transitionCount s path false true +
      transitionCount s path true false + transitionCount s path true true = path.length := by
  induction path generalizing s with
  | nil => simp
  | cons t ts ih =>
    have h := ih t
    cases s <;> cases t <;> simp at h ⊢ <;> omega

/-- The upward-downward count difference is determined by the endpoints. -/
theorem transition_balance (s : Bool) (path : List Bool) :
    transitionCount s path false true + s.toNat =
      transitionCount s path true false + (path.foldl (fun _ t ↦ t) s).toNat := by
  induction path generalizing s with
  | nil => cases s <;> rfl
  | cons t ts ih =>
    have h := ih t
    cases s <;> cases t <;> simp at h ⊢ <;> omega

/-- Without an upward switch, a path starting at zero cannot visit one. -/
theorem no_upward_no_one_loops (path : List Bool)
    (h : transitionCount false path false true = 0) :
    transitionCount false path true true = 0 := by
  induction path with
  | nil => simp
  | cons t ts ih =>
    cases t
    · simp only [transitionCount_cons, beq_iff_eq, Prod.mk.injEq, Bool.false_eq_true,
        and_self, ↓reduceIte, add_zero] at h ⊢
      exact ih h
    · simp at h

/-- A prefix of r stays adds r exactly to its own self-loop counter. -/
theorem count_replicate_append (s a b : Bool) (r : ℕ) (path : List Bool) :
    transitionCount s (List.replicate r s ++ path) a b =
      transitionCount s path a b + (if (s,s) == (a,b) then r else 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, transitionCount_cons, ih]
    split_ifs <;> omega

/-- The path of m alternating switches, with no self-loops. -/
def alternating (s : Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => (!s) :: alternating (!s) m

@[simp] theorem alternating_length (s : Bool) (m : ℕ) :
    (alternating s m).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [alternating, ih]

/-- Exact counts of a switch-only path for either initial state. -/
theorem alternating_counts (s : Bool) (m : ℕ) :
    transitionCount s (alternating s m) false false = 0 ∧
    transitionCount s (alternating s m) true true = 0 ∧
    transitionCount s (alternating s m) false true =
      (if s then m / 2 else (m + 1) / 2) ∧
    transitionCount s (alternating s m) true false =
      (if s then (m + 1) / 2 else m / 2) := by
  induction m generalizing s with
  | zero => cases s <;> decide
  | succ m ih =>
    obtain ⟨h0,h1,hb,hc⟩ := ih (!s)
    cases s <;> simp [alternating] at h0 h1 hb hc ⊢ <;> omega

/-- The four-count vector for a path starting at zero, in order 00,01,10,11. -/
def counts (path : List Bool) : ℕ × ℕ × ℕ × ℕ :=
  (transitionCount false path false false, transitionCount false path false true,
   transitionCount false path true false, transitionCount false path true true)

/-- A concrete positive-switch path for any distribution of the self-loops. -/
def realize (a d m : ℕ) : List Bool :=
  List.replicate a false ++ true :: (List.replicate d true ++ alternating true (m - 1))

theorem realize_length (a d m : ℕ) (hm : 0 < m) :
    (realize a d m).length = a + d + m := by
  simp [realize]
  omega

/-- Every nonzero switch count and every allocation of self-loops is attained. -/
theorem realize_counts (a d m : ℕ) (hm : 0 < m) :
    counts (realize a d m) = (a,(m + 1) / 2,m / 2,d) := by
  obtain ⟨h0,h1,hb,hc⟩ := alternating_counts true (m - 1)
  unfold counts realize
  simp only [count_replicate_append, transitionCount_cons]
  simp only [beq_iff_eq, Prod.mk.injEq, Bool.true_eq_false, and_self, ↓reduceIte,
    add_zero, and_false, BEq.rfl, and_true, Bool.false_eq_true, Nat.add_eq_right] at h0 h1 hb hc ⊢
  rw [h0,h1,hb,hc]
  omega

/-- Characterization of all feasible transition count vectors for n steps.
The m=0 case cannot allocate any 11 loops; in every other case m=b + c is
positive and there is no further obstruction. -/
theorem attainable_iff (n a b c d : ℕ) :
    (∃ path : List Bool, path.length = n ∧ counts path = (a,b,c,d)) ↔
    (a = n ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (0 < b + c ∧ a + b + c + d = n ∧ b = (b + c + 1) / 2 ∧ c = (b + c) / 2) := by
  constructor
  · rintro ⟨path,hn,hcount⟩
    have ht := transition_total false path
    have hb := transition_balance false path
    have h00 : transitionCount false path false false = a := congrArg Prod.fst hcount
    have h01 : transitionCount false path false true = b := congrArg (fun v ↦ v.2.1) hcount
    have h10 : transitionCount false path true false = c := congrArg (fun v ↦ v.2.2.1) hcount
    have h11 : transitionCount false path true true = d := congrArg (fun v ↦ v.2.2.2) hcount
    rw [h00,h01,h10,h11,hn] at ht
    rw [h01,h10] at hb
    by_cases hz : b + c = 0
    · left
      have hB : b = 0 := by omega
      have hD := no_upward_no_one_loops path (h01.trans hB)
      rw [h11] at hD
      omega
    · right
      cases hlast : path.foldl (fun _ t ↦ t) false <;> simp_all <;> omega
  · rintro (⟨ha,hb,hc,hd⟩ | ⟨hm,ht,hb,hc⟩)
    · subst a b c d
      refine ⟨List.replicate n false, by simp, ?_⟩
      unfold counts
      have h (x y : Bool) := count_replicate_append false x y n []
      have h00 := h false false
      have h01 := h false true
      have h10 := h true false
      have h11 := h true true
      have h00' : transitionCount false (List.replicate n false) false false = n := by
        simpa using h00
      have h01' : transitionCount false (List.replicate n false) false true = 0 := by
        simpa using h01
      have h10' : transitionCount false (List.replicate n false) true false = 0 := by
        simpa using h10
      have h11' : transitionCount false (List.replicate n false) true true = 0 := by
        simpa using h11
      rw [h00',h01',h10',h11']
    · refine ⟨realize a d (b + c), ?_, ?_⟩
      · rw [realize_length _ _ _ hm]
        omega
      · rw [realize_counts _ _ _ hm, ← hb, ← hc]

/-- A zero-switch marker or a triangular pair of indices. At some (i,j),
the switch count is n + 1 - i (positive) and the 11 count is j<i. -/
abbrev CountCode (n : ℕ) := Option (Σ i : Fin (n + 1), Fin i.val)

/-- Decode a triangular certificate into its four transition counters. -/
def decode (n : ℕ) : CountCode n → ℕ × ℕ × ℕ × ℕ
  | none => (n,0,0,0)
  | some ⟨i,j⟩ =>
    let m := n + 1 - i.val
    (n - m - j.val,(m + 1) / 2,m / 2,j.val)

/-- The triangular code is injective: the two directed switch counts
recover i, and the 11 count recovers j. -/
theorem decode_injective (n : ℕ) : Function.Injective (decode n) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some q =>
      rcases q with ⟨i,j⟩
      have hs := congrArg (fun v : ℕ × ℕ × ℕ × ℕ ↦ v.2.1 + v.2.2.1) h
      simp [decode] at hs
      have hi := i.isLt
      omega
  | some p =>
    rcases p with ⟨i,j⟩
    cases y with
    | none =>
      have hs := congrArg (fun v : ℕ × ℕ × ℕ × ℕ ↦ v.2.1 + v.2.2.1) h
      simp [decode] at hs
      have hiBound := i.isLt
      omega
    | some q =>
      rcases q with ⟨i',j'⟩
      have hs := congrArg (fun v : ℕ × ℕ × ℕ × ℕ ↦ v.2.1 + v.2.2.1) h
      have hd := congrArg (fun v : ℕ × ℕ × ℕ × ℕ ↦ v.2.2.2) h
      change (n + 1 - i.val + 1) / 2 + (n + 1 - i.val) / 2 =
        (n + 1 - i'.val + 1) / 2 + (n + 1 - i'.val) / 2 at hs
      change j.val = j'.val at hd
      have hiBound := i.isLt
      have hiBound' := i'.isLt
      have hi : i = i' := Fin.ext (by omega)
      subst i'
      have hj : j = j' := Fin.ext hd
      subst j'
      rfl

/-- Explicit finite set of attainable transition count vectors. -/
def attainableVectors (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.univ.image (decode n)

/-- The finite code enumerates exactly the four counts of actual paths of length n. -/
theorem mem_attainableVectors_iff (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :
    v ∈ attainableVectors n ↔ ∃ path : List Bool, path.length = n ∧ counts path = v := by
  constructor
  · intro h
    obtain ⟨code,_,rfl⟩ := Finset.mem_image.mp h
    cases code with
    | none =>
      exact (attainable_iff n n 0 0 0).2 (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
    | some q =>
      rcases q with ⟨i,j⟩
      let m := n + 1 - i.val
      have hiBound := i.isLt
      have hm : 0 < m := by dsimp [m]; omega
      have hj : j.val < i.val := j.isLt
      refine ⟨realize (n - m - j.val) j.val m, ?_, ?_⟩
      · rw [realize_length _ _ _ hm]
        dsimp [m]
        omega
      · exact realize_counts _ _ _ hm
  · rintro ⟨path,hn,rfl⟩
    let a := transitionCount false path false false
    let b := transitionCount false path false true
    let c := transitionCount false path true false
    let d := transitionCount false path true true
    have h := (attainable_iff n a b c d).1 ⟨path,hn,rfl⟩
    rcases h with ⟨ha,hb,hc,hd⟩ | ⟨hm,ht,hb,hc⟩
    · apply Finset.mem_image.mpr
      refine ⟨none,Finset.mem_univ _,?_⟩
      change (n,0,0,0) = (a,b,c,d)
      rw [ha,hb,hc,hd]
    · let i : Fin (n + 1) := ⟨n + 1 - (b + c),by omega⟩
      let j : Fin i.val := ⟨d,by dsimp [i]; omega⟩
      apply Finset.mem_image.mpr
      refine ⟨some ⟨i,j⟩,Finset.mem_univ _,?_⟩
      change (n - (n + 1 - i.val) - j.val, (n + 1 - i.val + 1) / 2,
        (n + 1 - i.val) / 2, j.val) = (a,b,c,d)
      simp only [i,j]
      congr <;> omega

/-- Exact cardinality, including n=0: one exceptional vector plus the
triangular sum of positive-switch self-loop allocations. -/
theorem card_attainableVectors (n : ℕ) :
    (attainableVectors n).card = 1 + n * (n + 1) / 2 := by
  rw [attainableVectors,Finset.card_image_of_injective _ (decode_injective n),
    Finset.card_univ,Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ i : Fin (n + 1), i.val) =
      ∑ i ∈ Finset.range (n + 1), i := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (n + 1)
  rw [hsum, Finset.sum_range_id]
  simp [Nat.add_comm, Nat.mul_comm]

/-- In particular, a single switch cannot be downward from initial zero. -/
theorem impossible_one_step_down :
    ¬ ∃ path : List Bool, path.length = 1 ∧ counts path = (0,0,1,0) := by
  rw [attainable_iff]
  decide

/-- A disconnected 11 loop is excluded despite all counts summing to one. -/
theorem impossible_one_step_11 :
    ¬ ∃ path : List Bool, path.length = 1 ∧ counts path = (0,0,0,1) := by
  rw [attainable_iff]
  decide

/-- A short actual path realizes one copy of each transition. -/
theorem actual_four_transition_control :
    counts [false,true,true,false] = (1,1,1,1) := by decide

end MathEconLib.Decision.BinaryMarkovCounts
