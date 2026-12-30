/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.BillingRadius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairwise user-sharing and centroid-rooted cut certificates

For pairwise sharing the equal-share coalition slack is exactly half the
weight of the positive-cost user cut. A rooted cut certificate consists of
smaller deletion sides, parent edges and decreasing depths. It certifies the
edge-local sharp radius, without assuming a physical distribution network is
a tree. Construction of a centroid certificate from an arbitrary acyclic
simple graph is a separate interface.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset

variable {I B E : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] (users : E → Finset I) (c : E → ℝ)

/-- The positive-cost components with exactly two users. -/
noncomputable def pairEdges : Finset E := by
  classical
  exact univ.filter fun e => 0 < c e ∧ (users e).card = 2

/-- A positive-cost component crosses a coalition's boundary. -/
noncomputable def cutEdges (S : Finset I) : Finset E := by
  classical
  exact univ.filter fun e => 0 < c e ∧ (S ∩ users e).Nonempty ∧
    ((univ \ S) ∩ users e).Nonempty

omit [Fintype I] [DecidableEq I] in
private theorem mem_pairEdges_iff (e : E) :
    e ∈ pairEdges users c ↔ 0 < c e ∧ (users e).card = 2 := by
  classical
  simp [pairEdges]

private theorem mem_cutEdges_iff (S : Finset I) (e : E) :
    e ∈ cutEdges users c S ↔ 0 < c e ∧ (S ∩ users e).Nonempty ∧
      ((univ \ S) ∩ users e).Nonempty := by
  classical
  simp [cutEdges]

private theorem card_split (S U : Finset I) :
    (S ∩ U).card + ((univ \ S) ∩ U).card = U.card := by
  have hd : Disjoint (S ∩ U) ((univ \ S) ∩ U) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp (mem_inter.mp hj).1).2 (mem_inter.mp hi).1
  have hu : (S ∩ U) ∪ ((univ \ S) ∩ U) = U := by
    ext i
    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [← card_union_of_disjoint hd, hu]

/-- In a pairwise sharing system all positive-cost crossing components have
exactly two users. Singleton and unused components never cross. -/
theorem cut_subset_pairEdges (hpair : ∀ e, 0 < c e → (users e).card ≤ 2) (S : Finset I) :
    cutEdges users c S ⊆ pairEdges users c := by
  intro e he
  obtain ⟨hp, ha, hd⟩ := (mem_cutEdges_iff users c S e).1 he
  have h := card_split S (users e)
  have h₁ := card_pos.mpr ha
  have h₂ := card_pos.mpr hd
  have hle := hpair e hp
  exact (mem_pairEdges_iff users c e).2 ⟨hp, by omega⟩

/-- The exact equal-share slack in a pairwise-user system is half the positive
cut weight. No graph acyclicity is needed for this identity. -/
theorem pairwise_slack (hc : ∀ e, 0 ≤ c e)
    (hpair : ∀ e, 0 < c e → (users e).card ≤ 2) (S : Finset I) :
    slack users c S = ∑ e ∈ cutEdges users c S, c e / 2 := by
  classical
  unfold slack
  rw [savings users c (subset_univ S)]
  unfold cutEdges
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rw [univ_inter]
  by_cases hz : c e = 0
  · simp [hz]
  have hp : 0 < c e := lt_of_le_of_ne (hc e) (Ne.symm hz)
  by_cases hs : (S ∩ users e).Nonempty
  · by_cases ht : ((univ \ S) ∩ users e).Nonempty
    · have hsum := card_split S (users e)
      have hs' := card_pos.mpr hs
      have ht' := card_pos.mpr ht
      have hle := hpair e hp
      have ha : (S ∩ users e).card = 1 := by omega
      have hu : (users e).card = 2 := by omega
      rw [ite_eq_left ⟨hp, hs, ht⟩, ha, hu]
      norm_num
      ring
    · have hsum := card_split S (users e)
      rw [not_nonempty_iff_eq_empty.mp ht, card_empty, add_zero] at hsum
      simp [ht, hsum]
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- Districts on the opposite side of their component root. -/
noncomputable def opposite (tag : I → B) (root : B → I) (S : Finset I) : Finset I := by
  classical
  exact univ.filter fun i => (i ∈ S ∧ root (tag i) ∉ S) ∨ (i ∉ S ∧ root (tag i) ∈ S)

omit [Fintype B] [DecidableEq B] in
private theorem mem_opposite_iff (tag : I → B) (root : B → I) (S : Finset I) (i : I) :
    i ∈ opposite tag root S ↔
      (i ∈ S ∧ root (tag i) ∉ S) ∨ (i ∉ S ∧ root (tag i) ∈ S) := by
  classical
  simp [opposite]

/-- Whatever root is chosen, the smaller component side is no larger than
the component side opposite that root. -/
theorem tariff_le_opposite_card (tag : I → B) (root : B → I) (S : Finset I) :
    tariff tag S ≤ (opposite tag root S).card := by
  classical
  have hsum := sum_card_fiberwise_eq_card_filter (opposite tag root S) (univ : Finset B) tag
  have hsum' : ∑ k, (fiber tag (opposite tag root S) k).card =
      (opposite tag root S).card := by
    simpa [fiber] using hsum
  rw [← hsum']
  unfold tariff
  apply sum_le_sum
  intro k _
  by_cases hr : root k ∈ S
  · have heq : fiber tag (opposite tag root S) k = fiber tag (univ \ S) k := by
      ext i
      simp only [fiber, mem_filter, mem_opposite_iff, mem_sdiff, mem_univ, true_and]
      by_cases ht : tag i = k
      · simp [ht, hr]
      · simp [ht]
    rw [heq]
    exact min_le_right _ _
  · have heq : fiber tag (opposite tag root S) k = fiber tag S k := by
      ext i
      simp only [fiber, mem_filter, mem_opposite_iff]
      by_cases ht : tag i = k
      · simp [ht, hr]
      · simp [ht]
    rw [heq]
    exact min_le_left _ _

/-- If one side of a cut lies entirely within a component and is no larger
than the other component side, its tariff equals its own cardinality. -/
theorem tariff_small_side (tag : I → B) (S : Finset I) (k : B)
    (hlabel : ∀ i ∈ S, tag i = k)
    (hsmall : S.card ≤ (fiber tag (univ \ S) k).card) :
    tariff tag S = S.card := by
  have hf : fiber tag S k = S := by
    ext i
    simp only [fiber, mem_filter]
    exact ⟨And.left, fun hi => ⟨hi, hlabel i hi⟩⟩
  have ho (l : B) (hl : l ≠ k) : fiber tag S l = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i, hi⟩
    have hi' := mem_filter.mp hi
    exact hl (hi'.2.symm.trans (hlabel i hi'.1))
  unfold tariff
  rw [sum_eq_single k]
  · rw [hf, min_eq_left hsmall]
  · intro l _ hl
    simp [ho l hl]
  · simp

/-- A centroid-rooted certificate for the pairwise user graph. The root
and parent edges certify paths by strictly decreasing natural depths. Each
positive two-user edge has a smaller deletion side and is the only positive
edge crossing that side. Private and zero-cost components are harmless. -/
structure CentroidCertificate (tag : I → B) where
  root : B → I
  parent : I → I
  edge : I → E
  depth : I → ℕ
  side : E → Finset I
  parent_edge : ∀ v, v ≠ root (tag v) →
    tag (parent v) = tag v ∧ depth (parent v) < depth v ∧
      0 < c (edge v) ∧ v ∈ users (edge v) ∧ parent v ∈ users (edge v)
  contains_child : ∀ v, v ≠ root (tag v) → v ∈ side (edge v)
  downward : ∀ e v, v ≠ root (tag v) → parent v ∈ side e → v ∈ side e
  cut_single : ∀ e ∈ pairEdges users c, cutEdges users c (side e) = {e}
  small_side : ∀ e ∈ pairEdges users c,
    ∃ k : B, (∀ i ∈ side e, tag i = k) ∧
      (side e).card ≤ (fiber tag (univ \ side e) k).card
  side_nonempty : ∀ e ∈ pairEdges users c, (side e).Nonempty

omit [Fintype B] in
/-- The rooted boundary sides cover every district opposite its component
root. The proof follows parent edges by strong induction on depth. -/
theorem CentroidCertificate.opposite_covered {tag : I → B}
    (C : CentroidCertificate users c tag) (S : Finset I) :
    opposite tag C.root S ⊆ (cutEdges users c S).biUnion C.side := by
  classical
  have H : ∀ n : ℕ, ∀ v : I, C.depth v = n →
      v ∈ opposite tag C.root S → v ∈ (cutEdges users c S).biUnion C.side := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hvn hv
      have hv' := (mem_opposite_iff tag C.root S v).1 hv
      have hn : v ≠ C.root (tag v) := by
        intro heq
        rw [← heq] at hv'
        tauto
      obtain ⟨htag, hdep, hp, hvuser, hparuser⟩ := C.parent_edge v hn
      rw [hvn] at hdep
      by_cases hpar : C.parent v ∈ opposite tag C.root S
      · obtain ⟨e, he, hs⟩ := mem_biUnion.mp (ih _ hdep _ rfl hpar)
        exact mem_biUnion.mpr ⟨e, he, C.downward e v hn hs⟩
      · have hpar' := fun h => hpar ((mem_opposite_iff tag C.root S (C.parent v)).2 h)
        rw [htag] at hpar'
        have hcross : (v ∈ S ∧ C.parent v ∉ S) ∨ (C.parent v ∈ S ∧ v ∉ S) := by
          tauto
        have he : C.edge v ∈ cutEdges users c S := by
          apply (mem_cutEdges_iff users c S _).2
          refine ⟨hp, ?_, ?_⟩
          · rcases hcross with h | h
            · exact ⟨v, mem_inter.mpr ⟨h.1, hvuser⟩⟩
            · exact ⟨C.parent v, mem_inter.mpr ⟨h.1, hparuser⟩⟩
          · rcases hcross with h | h
            · exact ⟨C.parent v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h.2⟩, hparuser⟩⟩
            · exact ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h.2⟩, hvuser⟩⟩
        exact mem_biUnion.mpr ⟨C.edge v, he, C.contains_child v hn⟩
  intro v hv
  exact H _ _ rfl hv

/-- Smaller-side cardinalities of boundary edges dominate the coalition
tariff. This is the central cut-cover inequality. -/
theorem CentroidCertificate.tariff_le_cut {tag : I → B}
    (C : CentroidCertificate users c tag) (S : Finset I) :
    tariff tag S ≤ ∑ e ∈ cutEdges users c S, (C.side e).card :=
  (tariff_le_opposite_card tag C.root S).trans
    ((card_le_card (CentroidCertificate.opposite_covered users c C S)).trans card_biUnion_le)

omit [Fintype B] in
/-- Exact edge test for the common radius, given a centroid-rooted user-forest
certificate. The necessity uses each individual edge's smaller deletion side. -/
theorem CentroidCertificate.safe_iff_edges [Finite B] (hc : ∀ e, 0 ≤ c e)
    (hpair : ∀ e, 0 < c e → (users e).card ≤ 2) {tag : I → B}
    (C : CentroidCertificate users c tag) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe users c tag ε ↔ ∀ e ∈ pairEdges users c, ε * ((C.side e).card : ℝ) ≤ c e / 2 := by
  let := Fintype.ofFinite B
  rw [safe_iff users c tag hε]
  constructor
  · intro H e he
    obtain ⟨k, hk, hs⟩ := C.small_side e he
    have h := H (C.side e)
    rwa [tariff_small_side tag _ k hk hs, pairwise_slack users c hc hpair, C.cut_single e he,
      sum_singleton] at h
  · intro H S
    calc
      _ ≤ ε * ((∑ e ∈ cutEdges users c S, (C.side e).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (CentroidCertificate.tariff_le_cut users c C S)) hε
      _ = ∑ e ∈ cutEdges users c S, ε * ((C.side e).card : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ e ∈ cutEdges users c S, c e / 2 :=
        sum_le_sum fun e he => H e (cut_subset_pairEdges users c hpair S he)
      _ = _ := (pairwise_slack users c hc hpair S).symm

omit [Fintype B] in
/-- The sharp positive radius is the attained minimum edge weight divided by
twice the smaller deletion-side size. For an acyclic user graph represented by
the certificate, this is an edge-local exact answer, not a coalition search. -/
theorem CentroidCertificate.sharp_edge_radius [Finite B] (hc : ∀ e, 0 ≤ c e)
    (hpair : ∀ e, 0 < c e → (users e).card ≤ 2) {tag : I → B}
    (C : CentroidCertificate users c tag) (hne : (pairEdges users c).Nonempty) :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe users c tag ε ↔ ε ≤ r)) ∧
      ∃ e ∈ pairEdges users c, r = c e / (2 * ((C.side e).card : ℝ)) := by
  classical
  let f : E → ℝ := fun e => c e / (2 * ((C.side e).card : ℝ))
  let vals := (pairEdges users c).image f
  have hv : vals.Nonempty := hne.image f
  let r := vals.min' hv
  obtain ⟨e, he, hr⟩ := mem_image.mp (min'_mem vals hv)
  change f e = r at hr
  have hcard (e : E) (he : e ∈ pairEdges users c) : 0 < ((C.side e).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (C.side_nonempty e he))
  have hp : 0 < r := hr ▸ div_pos ((mem_pairEdges_iff users c e).1 he).1
    (mul_pos two_pos (hcard e he))
  have hmin (d : E) (hd : d ∈ pairEdges users c) : r ≤ f d :=
    min'_le vals _ (mem_image.mpr ⟨d, hd, rfl⟩)
  have hid (d : E) :
      f d = (c d / 2) / ((C.side d).card : ℝ) := by
    dsimp [f]
    rw [div_div]
  refine ⟨r, hp, ?_, e, he, hr.symm⟩
  intro ε hε
  rw [CentroidCertificate.safe_iff_edges users c hc hpair C hε]
  constructor
  · intro H
    rw [← hr, hid e]
    exact (le_div_iff₀ (hcard e he)).2 (H e he)
  · intro H d hd
    have h := H.trans (hmin d hd)
    rw [hid d] at h
    exact (le_div_iff₀ (hcard d hd)).1 h

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
