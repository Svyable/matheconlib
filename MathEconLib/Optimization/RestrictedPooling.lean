/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.SupportedCoupling
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial resource pooling under a permitted-access relation

Supplies and demands are nonnegative actual quantities, not probability
laws. A partial flow respects both families of caps and uses permitted
pairs only. For each target cut, the excess demand over neighboring
supply cannot be served. The worst such cut is the exact obstruction:
a flow attaining that bound exists.

For sufficiency add an unused-supply target and an unmet-demand source.
Prohibit the pair of dummy vertices. Normalize the common total and
apply Tetsuya Kaji's finite supported-coupling theorem, which implements
the classical Strassen subset criterion. Denormalization recovers
exactly the desired served amount. No indivisibility, edge capacities,
transport cost, or network path claims are made.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.RestrictedPooling

open Finset Probability
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A partial allocation with nonnegative permitted flows and supply
and demand caps. -/
def Feasible (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop)
    (f : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ (∀ i j, ¬ R i j → f i j = 0) ∧
    (∀ i, (∑ j, f i j) ≤ p i) ∧ ∀ j, (∑ i, f i j) ≤ q j

/-- Physical units served. -/
def served (f : I → J → ℝ) : ℝ := ∑ i, ∑ j, f i j

open Classical in
/-- Supply vertices that can serve at least one member of a target cut. -/
def neighbors (R : I → J → Prop) (B : Finset J) : Finset I :=
  univ.filter fun i ↦ ∃ j ∈ B, R i j

private theorem mem_neighbors (R : I → J → Prop) (B : Finset J) (i : I) :
    i ∈ neighbors R B ↔ ∃ j ∈ B, R i j := by
  classical
  simp [neighbors]

/-- Target demand that cannot be supplied from its accessible sources. -/
def cutDeficit (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) (B : Finset J) : ℝ :=
  (∑ j ∈ B, q j) - ∑ i ∈ neighbors R B, p i

open Classical in
/-- The largest cut deficit, including the empty cut of value zero. -/
def worstDeficit (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) : ℝ :=
  (univ : Finset (Finset J)).sup' univ_nonempty (cutDeficit p q R)

theorem cut_le_worst (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) (B : Finset J) :
    cutDeficit p q R B ≤ worstDeficit p q R := by
  classical
  exact le_sup' (cutDeficit p q R) (mem_univ B)

theorem exists_worst_cut (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) :
    ∃ B, cutDeficit p q R B = worstDeficit p q R := by
  classical
  obtain ⟨B, _, he⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Finset J)).Nonempty)
    (cutDeficit p q R)
  exact ⟨B, he.symm⟩

theorem worst_nonneg (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) :
    0 ≤ worstDeficit p q R := by
  simpa [cutDeficit, neighbors] using cut_le_worst p q R ∅

/-- A checkable cut upper bound on served mass, independent of the
attainment argument. -/
theorem served_le_cut {p : I → ℝ} {q : J → ℝ} {R : I → J → Prop}
    {f : I → J → ℝ} (hf : Feasible p q R f) (B : Finset J) :
    served f ≤ (∑ j, q j) - cutDeficit p q R B := by
  classical
  have hs : (∑ j ∈ B, ∑ i, f i j) ≤ ∑ i ∈ neighbors R B, p i := by
    rw [sum_comm, neighbors, sum_filter]
    apply sum_le_sum
    intro i _
    by_cases hi : ∃ j ∈ B, R i j
    · rw [if_pos hi]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun j _ _ ↦ hf.1 i j)).trans (hf.2.2.1 i)
    · rw [if_neg hi]
      exact le_of_eq (sum_eq_zero fun j hj ↦ hf.2.1 i j (fun h ↦ hi ⟨j, hj, h⟩))
  let C := univ.filter fun j : J ↦ j ∉ B
  have hC : (∑ j ∈ C, ∑ i, f i j) ≤ ∑ j ∈ C, q j :=
    sum_le_sum fun j _ ↦ hf.2.2.2 j
  have he {g : J → ℝ} : (∑ j ∈ B, g j) + ∑ j ∈ C, g j = ∑ j, g j := by
    simpa [C] using
      (sum_filter_add_sum_filter_not univ (fun j : J ↦ j ∈ B) g)
  rw [served, sum_comm, ← he (g := fun j ↦ ∑ i, f i j), ← he (g := q), cutDeficit]
  linarith

private def addDummy {X : Type*} (v : X → ℝ) (d : ℝ) : Option X → ℝ :=
  fun a ↦ a.elim d v

private def dummyRel (R : I → J → Prop) : Option I → Option J → Prop
  | some i, some j => R i j
  | none, none => False
  | _, _ => True

omit [Fintype I] [Fintype J] in
private theorem dummyRel_none (R : I → J → Prop) (C : Finset (Option J)) :
    (∃ b ∈ C, dummyRel R none b) ↔ ∃ j, some j ∈ C := by
  constructor
  · rintro ⟨(_ | j), hj, hr⟩
    · exact False.elim hr
    · exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨some j, hj, trivial⟩

omit [Fintype I] [Fintype J] in
private theorem dummyRel_some (R : I → J → Prop) (i : I) (C : Finset (Option J)) :
    (∃ b ∈ C, dummyRel R (some i) b) ↔ none ∈ C ∨ ∃ j, some j ∈ C ∧ R i j := by
  constructor
  · rintro ⟨(_ | j), hj, hr⟩
    · exact Or.inl hj
    · exact Or.inr ⟨j, hj, hr⟩
  · rintro (h | ⟨j, hj, hr⟩)
    · exact ⟨none, h, trivial⟩
    · exact ⟨some j, hj, hr⟩

open Classical in
/-- Raw cut inequalities after adding unused-supply and unmet-demand
vertices. This includes cuts containing only the dummy target. -/
private theorem augmented_hall (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) (m : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hm0 : 0 ≤ m) (hmP : m ≤ ∑ i, p i) (hmQ : m ≤ ∑ j, q j)
    (hcut : ∀ B : Finset J, cutDeficit p q R B ≤ (∑ j, q j) - m)
    (C : Finset (Option J)) :
    (∑ b ∈ C, addDummy q ((∑ i, p i) - m) b) ≤
      ∑ a with ∃ b ∈ C, dummyRel R a b, addDummy p ((∑ j, q j) - m) a := by
  classical
  let B : Finset J := univ.filter fun j ↦ some j ∈ C
  have hB (j : J) : j ∈ B ↔ some j ∈ C := by simp [B]
  have hne : (∃ j, some j ∈ C) ↔ B.Nonempty := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, (hB j).mpr hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (hB j).mp hj⟩
  have ht :
      (∑ b ∈ C, addDummy q ((∑ i, p i) - m) b) =
        (if none ∈ C then (∑ i, p i) - m else 0) + ∑ j ∈ B, q j := by
    have he : (∑ b ∈ C, addDummy q ((∑ i, p i) - m) b) =
        ∑ b, if b ∈ C then addDummy q ((∑ i, p i) - m) b else 0 := by
      simp
    rw [he, Fintype.sum_option]
    simp only [addDummy, Option.elim_none, Option.elim_some, B, sum_filter]
  have hs : (∑ a with ∃ b ∈ C, dummyRel R a b, addDummy p ((∑ j, q j) - m) a) =
      (if B.Nonempty then (∑ j, q j) - m else 0) +
        ∑ i, if none ∈ C ∨ ∃ j ∈ B, R i j then p i else 0 := by
    rw [sum_filter, Fintype.sum_option]
    simp only [dummyRel_none, dummyRel_some, hne, ← hB, addDummy, Option.elim_none,
      Option.elim_some]
  rw [ht, hs]
  have hqb : (∑ j ∈ B, q j) ≤ ∑ j, q j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) fun j _ _ ↦ hq j
  by_cases hn : none ∈ C
  · simp only [hn, ite_true, true_or]
    by_cases hb : B.Nonempty
    · rw [if_pos hb]
      linarith
    · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hb
      rw [if_neg hb, he, sum_empty, zero_add, add_zero]
      linarith
  · simp only [hn, ite_false, false_or, zero_add]
    by_cases hb : B.Nonempty
    · rw [if_pos hb, ← sum_filter]
      change (∑ j ∈ B, q j) ≤ (∑ j, q j) - m + ∑ i ∈ neighbors R B, p i
      exact sub_le_iff_le_add.mp (hcut B)
    · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hb
      rw [if_neg hb, he]
      simp

private def normalized {X : Type*} [Fintype X] (v : X → ℝ) (W : ℝ)
    (hW : 0 < W) (hv : ∀ x, 0 ≤ v x) (hs : ∑ x, v x = W) : FinDist X :=
  ⟨fun x ↦ v x / W, fun x ↦ div_nonneg (hv x) hW.le, by
    rw [← sum_div, hs, div_self hW.ne']⟩

private theorem row_mass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (d : FinDist (X × Y)) (x : X) : d.map Prod.fst x = ∑ y, d (x, y) := by
  classical
  rw [FinDist.map_apply, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp

private theorem col_mass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (d : FinDist (X × Y)) (y : Y) : d.map Prod.snd y = ∑ x, d (x, y) := by
  classical
  simp [FinDist.map_apply, sum_filter, Fintype.sum_prod_type]

/-- Every proposed amount satisfying global caps and all cut deficits
is attained. The construction normalizes an augmented supported
coupling, except in the explicitly zero-total case. -/
theorem exists_flow_of_cuts (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop) (m : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hm0 : 0 ≤ m) (hmP : m ≤ ∑ i, p i) (hmQ : m ≤ ∑ j, q j)
    (hcut : ∀ B : Finset J, cutDeficit p q R B ≤ (∑ j, q j) - m) :
    ∃ f, Feasible p q R f ∧ served f = m := by
  classical
  let P := ∑ i, p i
  let Q := ∑ j, q j
  let W := P + Q - m
  have hW0 : 0 ≤ W := by dsimp [W, P, Q]; linarith
  rcases hW0.eq_or_lt with hW | hW
  · have hm : m = 0 := by dsimp [W, P, Q] at hW; linarith
    refine ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, ?_, ?_⟩, ?_⟩
    · simpa using hp
    · simpa using hq
    · simp [served, hm]
  have hp' (a : Option I) : 0 ≤ addDummy p (Q - m) a := by
    cases a with
    | none => exact sub_nonneg.mpr hmQ
    | some i => exact hp i
  have hq' (b : Option J) : 0 ≤ addDummy q (P - m) b := by
    cases b with
    | none => exact sub_nonneg.mpr hmP
    | some j => exact hq j
  have hs : ∑ a, addDummy p (Q - m) a = W := by
    rw [Fintype.sum_option]
    simp only [addDummy, Option.elim_none, Option.elim_some]
    dsimp [W, P]
    ring
  have ht : ∑ b, addDummy q (P - m) b = W := by
    rw [Fintype.sum_option]
    simp only [addDummy, Option.elim_none, Option.elim_some]
    dsimp [W, Q]
    ring
  let μ := normalized (addDummy p (Q - m)) W hW hp' hs
  let ν := normalized (addDummy q (P - m)) W hW hq' ht
  have hall (C : Finset (Option J)) :
      ∑ b ∈ C, ν b ≤ ∑ a with ∃ b ∈ C, dummyRel R a b, μ a := by
    change (∑ b ∈ C, addDummy q (P - m) b / W) ≤
      ∑ a with ∃ b ∈ C, dummyRel R a b, addDummy p (Q - m) a / W
    rw [← sum_div, ← sum_div]
    exact div_le_div_of_nonneg_right (augmented_hall p q R m hp hq hm0 hmP hmQ hcut C) hW.le
  obtain ⟨γ, hμ, hν, hR⟩ :=
    (FinDist.exists_supported_coupling_iff_sum_le (R := dummyRel R) (μ := μ) (ν := ν)).mpr hall
  have hr (a : Option I) : W * (∑ b : Option J, γ (a, b)) = addDummy p (Q - m) a := by
    rw [← row_mass, hμ]
    change W * (addDummy p (Q - m) a / W) = _
    rw [mul_comm, div_mul_cancel₀ _ hW.ne']
  have hc (b : Option J) : W * (∑ a : Option I, γ (a, b)) = addDummy q (P - m) b := by
    rw [← col_mass, hν]
    change W * (addDummy q (P - m) b / W) = _
    rw [mul_comm, div_mul_cancel₀ _ hW.ne']
  have hz : γ (none, none) = 0 := by
    refine le_antisymm (not_lt.mp ?_) (γ.nonneg _)
    exact fun h ↦ hR none none h
  let f : I → J → ℝ := fun i j ↦ W * γ (some i, some j)
  have hrow (i : I) : W * γ (some i, none) + ∑ j, f i j = p i := by
    dsimp [f]
    rw [← mul_sum, ← mul_add]
    have he := hr (some i)
    rw [Fintype.sum_option] at he
    exact he
  have hcol (j : J) : W * γ (none, some j) + ∑ i, f i j = q j := by
    dsimp [f]
    rw [← mul_sum, ← mul_add]
    have he := hc (some j)
    rw [Fintype.sum_option] at he
    exact he
  have hdummy : W * (∑ i : I, γ (some i, none)) = P - m := by
    have he := hc none
    rw [Fintype.sum_option, hz, zero_add] at he
    exact he
  refine ⟨f, ⟨fun i j ↦ mul_nonneg hW.le (γ.nonneg _), ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have he : γ (some i, some j) = 0 := by
      refine le_antisymm (not_lt.mp ?_) (γ.nonneg _)
      exact fun h ↦ hij (hR (some i) (some j) h)
    simp [f, he]
  · intro i
    exact (le_add_of_nonneg_left (mul_nonneg hW.le (γ.nonneg (some i, none)))).trans_eq
      (hrow i)
  · intro j
    exact (le_add_of_nonneg_left (mul_nonneg hW.le (γ.nonneg (none, some j)))).trans_eq
      (hcol j)
  have hsum : (∑ i, (W * γ (some i, none) + ∑ j, f i j)) = ∑ i, p i :=
    sum_congr rfl fun i _ ↦ hrow i
  rw [sum_add_distrib, ← mul_sum] at hsum
  change W * (∑ i, γ (some i, none)) + served f = P at hsum
  linarith

/-- Exact maximal served quantity, with an attaining flow and a
maximizing cut. This is the capacitated-by-vertices partial Hall
certificate on arbitrary nonnegative real supplies and demands. -/
theorem max_served (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    IsGreatest {t : ℝ | ∃ f, Feasible p q R f ∧ served f = t}
      ((∑ j, q j) - worstDeficit p q R) := by
  classical
  let m := (∑ j, q j) - worstDeficit p q R
  have hd0 : 0 ≤ worstDeficit p q R := worst_nonneg p q R
  have hdQ : worstDeficit p q R ≤ ∑ j, q j := by
    obtain ⟨B, hB⟩ := exists_worst_cut p q R
    rw [← hB, cutDeficit]
    have hb := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _ ↦ hq j)
    have hn := sum_nonneg (s := neighbors R B) (fun i _ ↦ hp i)
    linarith
  have hmP : m ≤ ∑ i, p i := by
    have he := cut_le_worst p q R univ
    have hn := sum_le_sum_of_subset_of_nonneg (subset_univ (neighbors R univ))
      (fun i _ _ ↦ hp i)
    dsimp [m]
    unfold cutDeficit at he
    linarith
  obtain ⟨f, hf, he⟩ := exists_flow_of_cuts p q R m hp hq (sub_nonneg.mpr hdQ) hmP
    (by dsimp [m]; linarith) (fun B ↦ by dsimp [m]; linarith [cut_le_worst p q R B])
  refine ⟨⟨f, hf, he⟩, ?_⟩
  rintro t ⟨g, hg, rfl⟩
  obtain ⟨B, hB⟩ := exists_worst_cut p q R
  rw [← hB]
  exact served_le_cut hg B

/-- Unrestricted complete pooling serves the smaller of the two total
quantities, including empty sides and zero stocks. -/
theorem complete_pooling (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) :
    IsGreatest {t : ℝ | ∃ f, Feasible p q (fun _ _ ↦ True) f ∧ served f = t}
      (min (∑ i, p i) (∑ j, q j)) := by
  classical
  let m := min (∑ i, p i) (∑ j, q j)
  have hm0 : 0 ≤ m := le_min (sum_nonneg fun i _ ↦ hp i) (sum_nonneg fun j _ ↦ hq j)
  have hcut (B : Finset J) : cutDeficit p q (fun _ _ ↦ True) B ≤ (∑ j, q j) - m := by
    by_cases hB : B.Nonempty
    · have he : neighbors (I := I) (fun _ _ ↦ True) B = univ := by
        ext i
        constructor
        · intro _
          exact mem_univ _
        · intro _
          obtain ⟨j, hj⟩ := hB
          exact (mem_neighbors _ _ _).mpr ⟨j, hj, trivial⟩
      rw [cutDeficit, he]
      have hb := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _ ↦ hq j)
      linarith [min_le_left (∑ i, p i) (∑ j, q j)]
    · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hB
      have he' : neighbors (I := I) (fun _ (_ : J) ↦ True) ∅ = ∅ := by
        ext i
        rw [mem_neighbors]
        simp
      rw [he, cutDeficit, he', sum_empty, sum_empty, sub_zero]
      exact sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨f, hf, he⟩ := exists_flow_of_cuts p q (fun _ _ ↦ True) m hp hq hm0
    (min_le_left _ _) (min_le_right _ _) hcut
  refine ⟨⟨f, hf, he⟩, ?_⟩
  rintro t ⟨g, hg, rfl⟩
  apply le_min
  · exact sum_le_sum fun i _ ↦ hg.2.2.1 i
  · rw [served, sum_comm]
    exact sum_le_sum fun j _ ↦ hg.2.2.2 j

/-- No access means that every feasible allocation delivers zero. -/
theorem no_access (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) :
    IsGreatest {t : ℝ | ∃ f, Feasible p q (fun _ _ ↦ False) f ∧ served f = t} 0 := by
  refine ⟨⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, ?_, ?_⟩, by simp [served]⟩, ?_⟩
  · simpa using hp
  · simpa using hq
  · rintro t ⟨f, hf, rfl⟩
    have he (i : I) (j : J) : f i j = 0 := hf.2.1 i j (by simp)
    simp [served, he]

end MathEconLib.Optimization.RestrictedPooling
