/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.GraphRadius

/-!
# Bonds in a connected graph with at most one independent cycle

If a connected simple user graph has no more edges than vertices, every
nontrivial connected bipartition cuts either one or two positive shared edges.
The inequality uses connectedness on each side; arbitrary cuts need not obey
this bound.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
  [Fintype G.edgeSet] (c : G.edgeSet → ℝ)

/-- The original edges whose two users both lie inside the side. -/
def internalEdges (S : Finset I) : Finset G.edgeSet := by
  classical
  exact univ.filter fun e => graphUsers G e ⊆ S

omit [Fintype I] in
private theorem mem_internal (S : Finset I) (e : G.edgeSet) :
    e ∈ internalEdges G S ↔ graphUsers G e ⊆ S := by
  classical
  simp [internalEdges]

omit [Fintype I] [DecidableEq I] [Fintype G.edgeSet] in
private theorem side_reachable_mem (S : Finset I) {x y : I}
    (hx : x ∈ S) (h : (sideGraph G S).Reachable x y) : y ∈ S := by
  have h' := ((sideGraph G S).reachable_iff_reflTransGen x y).mp h
  clear h
  induction h' with
  | refl => exact hx
  | @tail a b _ hadj _ => exact hadj.2.2

omit [Fintype I] in
/-- A nonempty connected side has at least its number of vertices minus one
original internal edges. This is the connected graph edge-count inequality
transported through the actual vertex and unordered-edge subtypes. -/
theorem side_card_le_internal_add_one [Finite I] (S : Finset I) (hne : S.Nonempty)
    (hconn : SideConnected G S) : S.card ≤ (internalEdges G S).card + 1 := by
  classical
  obtain ⟨x, hx⟩ := hne
  let H := sideGraph G S
  let C := H.connectedComponentMk x
  have hCs : ∀ y : I, y ∈ C.supp ↔ y ∈ S := by
    intro y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => side_reachable_mem G S hx h.symm, fun hy => hconn y hy x hx⟩
  have hsupp : C.supp = (↑S : Set I) := Set.ext hCs
  have hcard : Nat.card C = S.card := by
    rw [← ConnectedComponent.ncard_supp, hsupp]
    simp
  let K := C.toSimpleGraph
  let f : K.edgeSet → internalEdges G S := fun e =>
    ⟨⟨Sym2.map Subtype.val e.val, by
      have he : K.Adj e.val.out.1 e.val.out.2 :=
        K.mem_edgeSet.mp (by
          rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]
          exact e.property)
      have he' : H.Adj e.val.out.1.val e.val.out.2.val := he
      rw [← e.val.out_eq, Sym2.map_mk]
      exact G.mem_edgeSet.mpr he'.1⟩, by
      apply (mem_internal G S _).2
      intro y hy
      obtain ⟨z, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hy)
      exact (hCs z.val).mp z.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (Sym2.map.injective Subtype.val_injective)
      (congrArg (fun z : internalEdges G S => z.val.val) h)
  let := Fintype.ofFinite K.edgeSet
  have hle : Nat.card K.edgeSet ≤ (internalEdges G S).card := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective f hf
  have hh := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [hcard] at hh
  exact hh.trans (Nat.add_le_add_right hle 1)

/-- Every positive shared edge is internal to one side or crosses the cut,
and these are three mutually disjoint cases. -/
theorem internal_cut_partition (hc : ∀ e, 0 < c e) (S : Finset I) :
    (internalEdges G S).card + (internalEdges G (univ \ S)).card +
      (cutEdges (graphUsers G) c S).card = Fintype.card G.edgeSet := by
  classical
  let A := internalEdges G S
  let D := internalEdges G (univ \ S)
  let B := cutEdges (graphUsers G) c S
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro e ha hd
    have hm : e.val.out.1 ∈ graphUsers G e := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _)
    exact (mem_sdiff.mp ((mem_internal G _ e).mp hd hm)).2 ((mem_internal G _ e).mp ha hm)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e ha hb
    change e ∈ cutEdges (graphUsers G) c S at hb
    unfold cutEdges at hb
    obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp hb
    exact (mem_sdiff.mp (mem_inter.mp hy).1).2 ((mem_internal G _ e).mp ha (mem_inter.mp hy).2)
  have hDB : Disjoint D B := by
    rw [Finset.disjoint_left]
    intro e hd hb
    change e ∈ cutEdges (graphUsers G) c S at hb
    unfold cutEdges at hb
    obtain ⟨_, _, ⟨y, hy⟩, _⟩ := mem_filter.mp hb
    exact (mem_sdiff.mp ((mem_internal G _ e).mp hd (mem_inter.mp hy).2)).2 (mem_inter.mp hy).1
  have hUnion : A ∪ D ∪ B = univ := by
    ext e
    simp only [mem_union, mem_univ, iff_true]
    by_cases ha : e ∈ A
    · exact Or.inl (Or.inl ha)
    by_cases hd : e ∈ D
    · exact Or.inl (Or.inr hd)
    apply Or.inr
    have hna : ¬ graphUsers G e ⊆ S := fun h => ha ((mem_internal G _ e).mpr h)
    have hnd : ¬ graphUsers G e ⊆ univ \ S := fun h => hd ((mem_internal G _ e).mpr h)
    have hx : ∃ x ∈ graphUsers G e, x ∉ S := by
      by_contra! H
      exact hna H
    have hy : ∃ y ∈ graphUsers G e, y ∈ S := by
      by_contra! H
      exact hnd (fun y hy => mem_sdiff.mpr ⟨mem_univ _, H y hy⟩)
    obtain ⟨x, hx, hxs⟩ := hx
    obtain ⟨y, hy, hys⟩ := hy
    exact mem_filter.mpr ⟨mem_univ _, hc e, ⟨y, mem_inter.mpr ⟨hys, hy⟩⟩,
      ⟨x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxs⟩, hx⟩⟩⟩
  have hU := card_union_of_disjoint (disjoint_union_left.mpr ⟨hAB, hDB⟩)
  rw [hUnion, card_univ, card_union_of_disjoint hAD] at hU
  exact hU.symm

omit [Fintype I] [DecidableEq I] [Fintype G.edgeSet] in
private theorem exists_crossing {u v : I} (p : G.Walk u v) (S : Finset I)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
  classical
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons u b v h p ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨u, b, h, hu, hb⟩

/-- In a positive connected graph with at most as many edges as vertices,
a connected nontrivial bipartition cuts one or two edges. This applies in
particular to every bond of a finite connected unicyclic graph. -/
theorem bond_cross_count_le_two (hc : ∀ e, 0 < c e) (hG : G.Connected)
    (he : Fintype.card G.edgeSet ≤ Fintype.card I) (S : Finset I)
    (hs : S.Nonempty) (ht : (univ \ S).Nonempty)
    (hS : SideConnected G S) (hT : SideConnected G (univ \ S)) :
    (cutEdges (graphUsers G) c S).card = 1 ∨ (cutEdges (graphUsers G) c S).card = 2 := by
  classical
  have h1 := side_card_le_internal_add_one G S hs hS
  have h2 := side_card_le_internal_add_one G (univ \ S) ht hT
  have hsum := internal_cut_partition G c hc S
  have hcard : S.card + (univ \ S).card = Fintype.card I := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    exact Nat.add_sub_of_le (card_le_univ S)
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  have hxy := hG.preconnected x y
  obtain ⟨p⟩ := hxy
  obtain ⟨a,b,hab,ha,hb⟩ := exists_crossing G p S hx (mem_sdiff.mp hy).2
  let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
  have hm : e ∈ cutEdges (graphUsers G) c S := by
    rw [cutEdges, mem_filter]
    exact ⟨mem_univ _, hc e, ⟨a, mem_inter.mpr ⟨ha, by simp [graphUsers,e,Sym2.toFinset_mk_eq]⟩⟩,
      ⟨b, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hb⟩,
        by simp [graphUsers,e,Sym2.toFinset_mk_eq]⟩⟩⟩
  have hpos := card_pos.mpr (show (cutEdges (graphUsers G) c S).Nonempty from ⟨e,hm⟩)
  omega

/-! ## Bridge certificates and attainment -/

private theorem crossing_edge_mem (hc : ∀ e, 0 < c e) (S : Finset I)
    {a b : I} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    (⟨s(a, b), G.mem_edgeSet.mpr hab⟩ : G.edgeSet) ∈ cutEdges (graphUsers G) c S := by
  classical
  rw [cutEdges, mem_filter]
  refine ⟨mem_univ _, hc _, ?_, ?_⟩
  · exact ⟨a, mem_inter.mpr ⟨ha, by simp [graphUsers, Sym2.toFinset_mk_eq]⟩⟩
  · exact ⟨b, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hb⟩,
      by simp [graphUsers, Sym2.toFinset_mk_eq]⟩⟩

private theorem crossing_edge_orientation (S : Finset I) (e : G.edgeSet)
    (he : e ∈ cutEdges (graphUsers G) c S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e.val = s(x, y) := by
  classical
  unfold cutEdges at he
  obtain ⟨_, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_filter.mp he
  have hxS := (mem_inter.mp hx).1
  have hyS := (mem_sdiff.mp (mem_inter.mp hy).1).2
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)
  have heq : e.val = s(x,y) :=
    (Sym2.mem_and_mem_iff hxy).mp ⟨Sym2.mem_toFinset.mp (mem_inter.mp hx).2,
      Sym2.mem_toFinset.mp (mem_inter.mp hy).2⟩
  refine ⟨x, hxS, y, hyS, ?_, heq⟩
  apply G.mem_edgeSet.mp
  rw [← heq]
  exact e.property

omit [Fintype I] [DecidableEq I] [Fintype G.edgeSet] in
private theorem reachable_mem_of_adj_closed (H : SimpleGraph I) (S : Finset I)
    (hp : ∀ x y, H.Adj x y → x ∈ S → y ∈ S) {a b : I}
    (ha : a ∈ S) (hr : H.Reachable a b) : b ∈ S := by
  have hh := (H.reachable_iff_reflTransGen a b).1 hr
  clear hr
  induction hh with
  | refl => exact ha
  | @tail x y _ hxy ih => exact hp x y hxy ih

/-- A crossing edge is the only crossing edge of a connected bipartition
exactly when it is a bridge. No cycle-count hypothesis is needed. -/
theorem bond_single_iff_bridge (hc : ∀ e, 0 < c e) (S : Finset I)
    (hS : SideConnected G S) (hT : SideConnected G (univ \ S))
    {a b : I} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    cutEdges (graphUsers G) c S = {⟨s(a,b), G.mem_edgeSet.mpr hab⟩} ↔ G.IsBridge s(a,b) := by
  classical
  rw [isBridge_iff]
  let e : G.edgeSet := ⟨s(a,b), G.mem_edgeSet.mpr hab⟩
  let H := G.deleteEdges {s(a,b)}
  constructor
  · intro hs hr
    have hp : ∀ x y, H.Adj x y → x ∈ S → y ∈ S := by
      intro x y hxy hx
      by_contra hy
      obtain ⟨hadj, hdel⟩ := deleteEdges_adj.mp hxy
      have hm := crossing_edge_mem G c hc S hadj hx hy
      rw [hs, mem_singleton] at hm
      have heq : s(x,y) = s(a,b) := congrArg Subtype.val hm
      exact hdel (by simp [heq])
    exact hb (reachable_mem_of_adj_closed H S hp ha hr)
  · intro hbridge
    have hSle : sideGraph G S ≤ H := by
      intro x y h
      refine deleteEdges_adj.mpr ⟨h.1, ?_⟩
      intro hm
      have heq : s(x,y) = s(a,b) := by simpa using hm
      rcases Sym2.eq_iff.mp heq with h' | h'
      · exact hb (h'.2 ▸ h.2.2)
      · exact hb (h'.1 ▸ h.2.1)
    have hTle : sideGraph G (univ \ S) ≤ H := by
      intro x y h
      refine deleteEdges_adj.mpr ⟨h.1, ?_⟩
      intro hm
      have heq : s(x,y) = s(a,b) := by simpa using hm
      rcases Sym2.eq_iff.mp heq with h' | h'
      · exact (mem_sdiff.mp h.2.1).2 (h'.1.symm ▸ ha)
      · exact (mem_sdiff.mp h.2.2).2 (h'.2.symm ▸ ha)
    ext f
    constructor
    · intro hf
      by_contra hn
      obtain ⟨x,hx,y,hy,hxy,heq⟩ := crossing_edge_orientation G c S f hf
      have hne : s(x,y) ≠ s(a,b) := by
        intro h
        exact hn (mem_singleton.mpr (Subtype.ext (heq.trans h)))
      have hdel : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
      have hax := (hS a ha x hx).mono hSle
      have hyb := (hT y (mem_sdiff.mpr ⟨mem_univ _,hy⟩) b
        (mem_sdiff.mpr ⟨mem_univ _,hb⟩)).mono hTle
      exact hbridge (hax.trans (hdel.reachable.trans hyb))
    · intro hf
      obtain rfl := mem_singleton.mp hf
      exact crossing_edge_mem G c hc S hab ha hb

/-- In a connected graph with at most one independent cycle, the exact
positive radius is attained by a connected bipartition with one or two
crossing edges. A one-edge candidate is exactly a bridge by
`bond_single_iff_bridge`. -/
theorem graph_sharp_one_two_cut_radius (hc : ∀ e, 0 < c e) (hG : G.Connected)
    (he : Fintype.card G.edgeSet ≤ Fintype.card I) [Nonempty G.edgeSet] :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe (graphUsers G) c (component (graphUsers G) c) ε ↔ ε ≤ r)) ∧
      ∃ S : Finset I, S.Nonempty ∧ (univ \ S).Nonempty ∧
        SideConnected G S ∧ SideConnected G (univ \ S) ∧
        ((cutEdges (graphUsers G) c S).card = 1 ∨
          (cutEdges (graphUsers G) c S).card = 2) ∧
        r = graphCutCost G c S / (min S.card (univ \ S).card : ℕ) := by
  classical
  obtain ⟨r, hr, hsafe, k, S, hlabel, hS, hT, hsize, hr'⟩ := graph_sharp_bond_radius G c hc
  have hs : S.Nonempty := card_pos.mp (hsize.trans_le (min_le_left _ _))
  obtain ⟨x, hx⟩ := hs
  have hall (y : I) : component (graphUsers G) c y = k :=
    ((graph_component_eq_iff G c hc y x).2 (hG.preconnected y x)).trans (hlabel x hx)
  have hf : fiber (component (graphUsers G) c) (univ \ S) k = univ \ S := by
    ext y
    simp [fiber, hall]
  have ht : (univ \ S).Nonempty := by
    unfold componentCutSize at hsize
    rw [hf] at hsize
    exact card_pos.mp (hsize.trans_le (min_le_right _ _))
  rw [hf] at hT
  unfold componentCutSize at hr'
  rw [hf] at hr'
  exact ⟨r, hr, hsafe, S, ⟨x, hx⟩, ht, hS, hT,
    bond_cross_count_le_two G c hc hG he S ⟨x, hx⟩ ht hS hT, hr'⟩

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
