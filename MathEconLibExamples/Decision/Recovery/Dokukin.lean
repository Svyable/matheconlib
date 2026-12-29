/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.SharedGate
public import Mathlib.Data.Fintype.Powerset

/-!
A finite-sample extension of the anchored rectangles in A. A. Dokukin (2006),
pp. 756–757, Theorem 1, citing his 2003 paper. The height criterion links
to Yu. I. Zhuravlev and I. V. Isaev (1979), pp. 728–730.

We keep the strict distance tests and the closed rectangles separate.
Only preservation on the given table is claimed. A generating set consists
of entire rows, with no coordinate labels. Closing the empty set keeps the
origin. For distances this is forced by strict positivity of all tolerances.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Dokukin

variable {I J A : Type}

def strictBox (x : I → J → ℝ) (t : J → ℝ) (i : I) : Prop :=
  ∀ j, x i j < t j

def weakBox (x : I → J → ℝ) (t : J → ℝ) (i : I) : Prop :=
  ∀ j, x i j ≤ t j

theorem weak_eq_gate (x : I → J → ℝ) (t : J → ℝ) :
    weakBox x t = SharedGate.gate (fun i j => -x i j) (fun j => -t j) := by
  ext i
  simp [weakBox, SharedGate.gate]

/-- The sample trace of the smallest closed anchored box containing the generators. -/
def hull (x : I → J → ℝ) (s : Finset I) (i : I) : Prop :=
  ∀ j, x i j ≤ 0 ∨ ∃ k ∈ s, x i j ≤ x k j

theorem self_mem (x : I → J → ℝ) {s : Finset I} {i : I} (hi : i ∈ s) :
    hull x s i := fun _ => Or.inr ⟨i, hi, le_rfl⟩

/-- Ties and empty supports need no arbitrary perturbation. -/
theorem realize_weak (x : I → J → ℝ) (s : Finset I) :
    ∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧ weakBox x t = hull x s := by
  classical
  let u (j : J) := insert (0 : ℝ) (s.image fun i => x i j)
  have h (j : J) : 0 ∈ u j := mem_insert_self _ _
  let t (j : J) := (u j).max' ⟨0,h j⟩
  have h0 (j : J) : 0 ≤ t j := le_max' _ _ (h j)
  refine ⟨t, h0, funext fun i => propext ⟨fun hi j => ?_, fun hi j => ?_⟩⟩
  · have hj : t j ∈ u j := max'_mem _ _
    rcases mem_insert.mp hj with he | he
    · exact Or.inl ((hi j).trans_eq he)
    obtain ⟨k, hk, heq⟩ := mem_image.mp he
    exact Or.inr ⟨k, hk, (hi j).trans_eq heq.symm⟩
  · rcases hi j with hle | ⟨k, hk, hle⟩
    · exact hle.trans (h0 j)
    exact hle.trans (le_max' (u j) _ (mem_insert_of_mem
      (mem_image_of_mem (fun r => x r j) hk)))

/-- A coordinate extremizer per column suffices. -/
theorem thin [Fintype J] (x : I → J → ℝ) (s : Finset I) :
    ∃ w : Finset I, w ⊆ s ∧ w.card ≤ Fintype.card J ∧ hull x w = hull x s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, Subset.rfl, by simp, rfl⟩
  choose f hf hm using fun j => s.exists_max_image (fun i => x i j) hs
  let w := univ.image f
  have hw : w ⊆ s := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact hf j
  refine ⟨w, hw, card_image_le.trans_eq card_univ, ?_⟩
  ext i
  constructor
  · intro hi j
    rcases hi j with he | ⟨k,hk,he⟩
    · exact Or.inl he
    exact Or.inr ⟨k,hw hk,he⟩
  · intro hi j
    rcases hi j with he | ⟨k,hk,he⟩
    · exact Or.inl he
    exact Or.inr ⟨f j, mem_image_of_mem f (mem_univ _), he.trans (hm j k hk)⟩

/-- Unit vectors require all d rows, even with the forced origin. -/
theorem sharp [Fintype J] [DecidableEq J] (s : Finset J)
    (h : ∀ i, hull (fun k j : J => if k = j then 1 else 0) s i) :
    s.card = Fintype.card J := by
  have hu : s = univ := by
    apply eq_univ_of_forall
    intro i
    rcases h i i with he | ⟨k,hk,he⟩
    · simp only [ite_eq_left (rfl : i = i)] at he
      exact (zero_lt_one.not_ge he).elim
    by_cases e : k = i
    · exact e ▸ hk
    simp only [ite_eq_left (rfl : i = i), ite_eq_right e] at he
    exact (zero_lt_one.not_ge he).elim
  rw [hu, card_univ]


/-- Use the first excluded observation as the strict cutoff, or go beyond
the weak cutoff when no observation is excluded. -/
theorem open_up [Finite I] (x : I → J → ℝ) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∃ u : J → ℝ, (∀ j, 0 < u j) ∧ strictBox x u = weakBox x t := by
  classical
  let := Fintype.ofFinite I
  have col (j : J) : ∃ b : ℝ, 0 < b ∧ ∀ i, x i j < b ↔ x i j ≤ t j := by
    let r := univ.filter fun i => t j < x i j
    by_cases hr : r.Nonempty
    · obtain ⟨k, hk, hm⟩ := r.exists_min_image (fun i => x i j) hr
      have he := (mem_filter.mp hk).2
      refine ⟨x k j, (ht j).trans_lt he, fun i => ⟨fun hi => ?_, fun h => h.trans_lt he⟩⟩
      exact le_of_not_gt fun hh => hi.not_ge (hm i (mem_filter.mpr ⟨mem_univ _, hh⟩))
    · refine ⟨t j + 1, (ht j).trans_lt (lt_add_one _), fun i => ⟨fun _ => ?_,
        fun h => h.trans_lt (lt_add_one _)⟩⟩
      exact le_of_not_gt fun hh => hr ⟨i, mem_filter.mpr ⟨mem_univ _, hh⟩⟩
  choose u hu hc using col
  exact ⟨u, hu, funext fun i => propext (forall_congr' fun j => hc j i)⟩

theorem realize [Finite I] (x : I → J → ℝ) (s : Finset I) :
    ∃ t : J → ℝ, (∀ j, 0 < t j) ∧ strictBox x t = hull x s := by
  obtain ⟨u, hu, he⟩ := realize_weak x s
  obtain ⟨t, ht, h⟩ := open_up x u hu
  exact ⟨t, ht, h.trans he⟩

variable [Fintype J]

/-- With any chosen priority rows, retain every accepted priority row and
introduce no new acceptance, using only accepted priority rows as witnesses. -/
theorem compress [Finite I] (x : I → J → ℝ) (priority : I → Prop)
    (t : J → ℝ) (ht : ∀ j, 0 < t j) :
    ∃ w : Finset I, w.card ≤ Fintype.card J ∧
      (∀ i ∈ w, priority i ∧ strictBox x t i) ∧
      (∀ i, hull x w i → strictBox x t i) ∧
      (∀ i, priority i → strictBox x t i → hull x w i) := by
  classical
  let := Fintype.ofFinite I
  let s := univ.filter fun i => priority i ∧ strictBox x t i
  obtain ⟨w, hw, hc, he⟩ := thin x s
  refine ⟨w, hc, fun _ hi => (mem_filter.mp (hw hi)).2, ?_, ?_⟩
  · intro i hi j
    rcases hi j with h | ⟨k,hk,h⟩
    · exact h.trans_lt (ht j)
    exact h.trans_lt ((mem_filter.mp (hw hk)).2.2 j)
  · intro i hp hi
    rw [he]
    exact self_mem x (mem_filter.mpr ⟨mem_univ _, hp, hi⟩)

/-- All traces arise from the same bounded menu for either endpoint convention. -/
theorem traces [Finite I] (x : I → J → ℝ) (p : I → Prop) :
    ((∃ t : J → ℝ, (∀ j, 0 < t j) ∧ strictBox x t = p) ↔
      ∃ w : Finset I, w.card ≤ Fintype.card J ∧ hull x w = p) ∧
    ((∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧ weakBox x t = p) ↔
      ∃ w : Finset I, w.card ≤ Fintype.card J ∧ hull x w = p) := by
  have fwd (t : J → ℝ) (ht : ∀ j, 0 < t j) (he : strictBox x t = p) :
      ∃ w : Finset I, w.card ≤ Fintype.card J ∧ hull x w = p := by
    obtain ⟨w, hw, _, sub, sup⟩ := compress x (fun _ => True) t ht
    exact ⟨w, hw, (funext fun i => propext ⟨sub i, sup i trivial⟩).trans he⟩
  constructor
  · constructor
    · rintro ⟨t, ht, he⟩
      exact fwd t ht he
    · rintro ⟨w, _, rfl⟩
      exact realize x w
  · constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨u, hu, h⟩ := open_up x t ht
      exact fwd u hu (h.trans he)
    · rintro ⟨w, _, rfl⟩
      exact realize_weak x w

end Dokukin

namespace Dokukin
variable {I J A : Type}


/-- Exact feasibility of a partially specified pattern. The least completion
contains all forced rows. Pruning is sound precisely when it hits a forbidden row. -/
theorem feasible [Finite I] (x : I → J → ℝ) (must : Finset I) (ban : I → Prop) :
    (∃ t : J → ℝ, (∀ j, 0 < t j) ∧ (∀ i ∈ must, strictBox x t i) ∧
      ∀ i, ban i → ¬ strictBox x t i) ↔
    ∀ i, ban i → ¬ hull x must i := by
  constructor
  · rintro ⟨t, ht, yes, no⟩ i hb hi
    apply no i hb
    intro j
    rcases hi j with h | ⟨k,hk,h⟩
    · exact h.trans_lt (ht j)
    exact h.trans_lt (yes k hk j)
  · intro h
    obtain ⟨t, ht, he⟩ := realize x must
    exact ⟨t, ht, by rw [he]; exact fun _ hk => self_mem _ hk, by rw [he]; exact h⟩

/-- Infeasibility of an exact mask does not persist under adding rows.
The distant point alone is impossible, both points together are possible. -/
theorem false_pruning :
    let x := fun i : Bool => fun _ : Unit => if i then (2 : ℝ) else 1
    (¬ ∃ t, strictBox x t = (fun i => i = true)) ∧
      (∃ t : Unit → ℝ, (∀ j, 0 < t j) ∧ strictBox x t = (fun _ => True)) := by
  intro x
  constructor
  · rintro ⟨t, ht⟩
    have hi : strictBox x t true := (congrFun ht true).mpr rfl
    have hf : strictBox x t false := fun j => lt_trans one_lt_two (hi j)
    rw [ht] at hf
    contradiction
  · refine ⟨fun _ => 2 + 1, fun _ => add_pos zero_lt_two zero_lt_one, ?_⟩
    ext i
    refine iff_true_intro (fun j => ?_)
    cases i
    · exact one_lt_two.trans (lt_add_one _)
    · exact lt_add_one _

variable [Fintype J]

/-- Joint optimization on a finite menu of generator sets and actions.
Dropping only nonpriority rows must weakly improve the objective. -/
theorem optimum [Finite I] [Finite A] [Nonempty A] (x : I → J → ℝ)
    (priority : A → I → Prop) (value : (I → Prop) → A → ℝ)
    (better : ∀ (a : A) (p q : I → Prop), (∀ i, q i → p i) → (∀ i, priority a i → p i → q i) →
      value p a ≤ value q a) :
    ∃ (a : A) (w : Finset I) (t : J → ℝ),
      w.card ≤ Fintype.card J ∧ (∀ i ∈ w, priority a i) ∧
      (∀ j, 0 < t j) ∧ strictBox x t = hull x w ∧
      ∀ b u, (∀ j, 0 < u j) → value (strictBox x u) b ≤ value (strictBox x t) a := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A
  let menu := univ.filter fun z : A × Finset I =>
    z.2.card ≤ Fintype.card J ∧ ∀ i ∈ z.2, priority z.1 i
  have hn : menu.Nonempty := ⟨(Classical.arbitrary A, ∅), by simp [menu]⟩
  obtain ⟨⟨a,w⟩, hw, hm⟩ :=
    menu.exists_max_image (fun z => value (hull x z.2) z.1) hn
  obtain ⟨hc,hp⟩ := (mem_filter.mp hw).2
  obtain ⟨t,ht,he⟩ := realize x w
  refine ⟨a,w,t,hc,hp,ht,he,fun b u hu => ?_⟩
  obtain ⟨v,hv,hp',sub,sup⟩ := compress x (priority b) u hu
  rw [he]
  apply (better b _ _ sub sup).trans
  exact hm (b,v) (mem_filter.mpr ⟨mem_univ _, hv, fun i hi => (hp' i hi).1⟩)

/-- The action pair is optimized jointly with the report. Only rows strictly
benefiting from the positive report need be stored, including under ties. -/
theorem screening [Fintype I] [Finite A] [Nonempty A] (μ : FinDist I)
    (x : I → J → ℝ) (u : I → A → ℝ) :
    ∃ (d : Bool → A) (w : Finset I) (t : J → ℝ),
      w.card ≤ Fintype.card J ∧ (∀ i ∈ w, u i (d false) < u i (d true)) ∧
      (∀ j, 0 < t j) ∧ strictBox x t = hull x w ∧
      ∀ e v, (∀ j, 0 < v j) →
        SharedGate.welfare μ u (strictBox x v) e ≤ SharedGate.welfare μ u (strictBox x t) d := by
  classical
  refine optimum x (fun (d : Bool → A) i => u i (d false) < u i (d true))
    (SharedGate.welfare μ u) ?_
  intro d p q sub sup
  unfold SharedGate.welfare
  apply μ.expect_mono
  intro i
  by_cases hq : q i
  · simp [hq, sub i hq]
  by_cases hp : p i
  · have hv : u i (d true) ≤ u i (d false) :=
      le_of_not_gt fun hi => hq (sup i hi hp)
    simpa [hp,hq] using hv
  simp [hp,hq]

end Dokukin

namespace Dokukin
variable {I J C D : Type} [Fintype I] [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

/-- Each row may contribute a different amount to each class score. -/
noncomputable def score (w : I → ℝ) (p : I → Prop) : ℝ := by
  classical
  exact ∑ i, if p i then w i else 0

/-- Minimum correct score minus maximum incorrect score. -/
noncomputable def height (good : C → I → ℝ) (bad : D → I → ℝ) (p : I → Prop) : ℝ :=
  (univ.image fun c => score (good c) p).min' (univ_nonempty.image _) -
    (univ.image fun d => score (bad d) p).max' (univ_nonempty.image _)

/-- For each fixed system of scores, contracting around the rows which
can improve height can never decrease it. Negative coefficients are allowed. -/
theorem height_mono (good : C → I → ℝ) (bad : D → I → ℝ)
    (p q : I → Prop) (sub : ∀ i, q i → p i)
    (keep : ∀ i, ((∃ c, 0 < good c i) ∨ (∃ d, bad d i < 0)) → p i → q i) :
    height good bad p ≤ height good bad q := by
  classical
  unfold height
  apply sub_le_sub
  · obtain ⟨c, hc, he⟩ := mem_image.mp (min'_mem (univ.image fun c => score (good c) q)
      (univ_nonempty.image _))
    rw [← he]
    apply (min'_le _ _ (mem_image_of_mem (fun c => score (good c) p) hc)).trans
    unfold score
    apply sum_le_sum
    intro i _
    by_cases h : q i
    · simp [h, sub i h]
    by_cases hp : p i
    · have hle : good c i ≤ 0 := le_of_not_gt fun hi => h (keep i (.inl ⟨c,hi⟩) hp)
      simpa [h,hp] using hle
    simp [h,hp]
  · obtain ⟨d, hd, he⟩ := mem_image.mp (max'_mem (univ.image fun d => score (bad d) q)
      (univ_nonempty.image _))
    rw [← he]
    apply le_trans _ (le_max' _ _ (mem_image_of_mem (fun d => score (bad d) p) hd))
    unfold score
    apply sum_le_sum
    intro i _
    by_cases h : q i
    · simp [h, sub i h]
    by_cases hp : p i
    · have hle : 0 ≤ bad d i := le_of_not_gt fun hi => h (keep i (.inr ⟨d,hi⟩) hp)
      simpa [h,hp] using hle
    simp [h,hp]

/-- A sharp bound on generators for an attained maximum of height. With
nonnegative weights only rows helping some correct score can be generators. -/
theorem best_height [Fintype J] (x : I → J → ℝ) (good : C → I → ℝ) (bad : D → I → ℝ) :
    ∃ (w : Finset I) (t : J → ℝ), w.card ≤ Fintype.card J ∧
      (∀ i ∈ w, (∃ c, 0 < good c i) ∨ (∃ d, bad d i < 0)) ∧
      (∀ j, 0 < t j) ∧ strictBox x t = hull x w ∧
      ∀ u, (∀ j, 0 < u j) → height good bad (strictBox x u) ≤ height good bad (strictBox x t) := by
  obtain ⟨a,w,t,hc,hp,ht,he,hm⟩ := optimum x
    (fun (_ : Unit) i => (∃ c, 0 < good c i) ∨ (∃ d, bad d i < 0))
    (fun p _ => height good bad p) (fun _ => height_mono good bad)
  exact ⟨w,t,hc,hp,ht,he,hm a⟩

end Dokukin
