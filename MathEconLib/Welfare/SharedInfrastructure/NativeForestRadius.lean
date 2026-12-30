/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.PathPairing
import Mathlib.Tactic.Ring

/-!
# Exact common billing radius of a finite user forest

A positive-cost simple graph represents the users of shared lines, not
the geography of lines. Each edge is one positive shared cost. Parallel
costs must be aggregated before applying this representation, and zero
costs must be excluded from the graph. Disconnected and isolated service
districts are allowed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)

/-- The two users of a native graph edge. -/
def graphUsers (e : G.edgeSet) : Finset I := e.val.toFinset

/-- One deletion side of the edge joining a and b. -/
def deletionSide (a b : I) : Finset I := by
  classical
  exact univ.filter fun x => (G.deleteEdges {s(a, b)}).Reachable a x

omit [DecidableEq I] in
private theorem mem_deletionSide (a b x : I) :
    x ∈ deletionSide G a b ↔ (G.deleteEdges {s(a, b)}).Reachable a x := by
  classical
  simp [deletionSide]

/-- Smaller deletion-side cardinality, independent of endpoint orientation. -/
def edgeSize (e : G.edgeSet) : ℕ :=
  min (deletionSide G e.val.out.1 e.val.out.2).card
    (deletionSide G e.val.out.2 e.val.out.1).card

omit [Fintype I] [DecidableEq I] in
private theorem edge_out (e : G.edgeSet) :
    s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq

omit [Fintype I] [DecidableEq I] in
private theorem edge_adj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 :=
  G.mem_edgeSet.mp (by rw [edge_out G e]; exact e.property)

omit [DecidableEq I] in
private theorem edgeSize_pos (e : G.edgeSet) : 0 < edgeSize G e := by
  apply lt_min (card_pos.mpr ?_) (card_pos.mpr ?_)
  · exact ⟨_, (mem_deletionSide G _ _ _).2 (SimpleGraph.Reachable.refl _)⟩
  · exact ⟨_, (mem_deletionSide G _ _ _).2 (SimpleGraph.Reachable.refl _)⟩

variable [Fintype G.edgeSet] (c : G.edgeSet → ℝ)

omit [Fintype G.edgeSet] in
/-- Positive pairwise user components coincide with native graph reachability. -/
theorem graph_component_eq_iff (hc : ∀ e, 0 < c e) (i j : I) :
    component (graphUsers G) c i = component (graphUsers G) c j ↔ G.Reachable i j := by
  rw [component_eq_iff]
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨e, _, hx, hy⟩ := h
      by_cases hxy : x = y
      · subst y
        exact SimpleGraph.Reachable.refl _
      · have he : e.val = s(x, y) :=
          (Sym2.mem_and_mem_iff hxy).mp ⟨Sym2.mem_toFinset.mp hx, Sym2.mem_toFinset.mp hy⟩
        exact (G.mem_edgeSet.mp (by rw [← he]; exact e.property)).reachable
    | refl x => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have hr := (G.reachable_iff_reflTransGen i j).1 h
    clear h
    induction hr with
    | refl => exact Relation.EqvGen.refl _
    | @tail a b _ hab ih =>
      let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel a b ⟨e, hc e, by simp [graphUsers, e, Sym2.toFinset_mk_eq],
          by simp [graphUsers, e, Sym2.toFinset_mk_eq]⟩)

omit [Fintype I] [Fintype G.edgeSet] in
private theorem graph_pair (e : G.edgeSet) : (graphUsers G e).card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)

private theorem graph_cut_mem (hc : ∀ e, 0 < c e) (S : Finset I)
    {a b : I} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    (⟨s(a, b), G.mem_edgeSet.mpr hab⟩ : G.edgeSet) ∈ cutEdges (graphUsers G) c S := by
  classical
  rw [cutEdges, mem_filter]
  refine ⟨mem_univ _, hc _, ?_, ?_⟩
  · exact ⟨a, mem_inter.mpr ⟨ha, by simp [graphUsers, Sym2.toFinset_mk_eq]⟩⟩
  · exact ⟨b, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hb⟩,
      by simp [graphUsers, Sym2.toFinset_mk_eq]⟩⟩

/-- The native forest crossing-edge sides dominate the exact economic tariff. -/
theorem graph_tariff_le_cut (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic) (S : Finset I) :
    tariff (component (graphUsers G) c) S ≤
      ∑ e ∈ cutEdges (graphUsers G) c S, edgeSize G e := by
  classical
  apply tariff_le_pair_separation _ _ _
    (fun e : G.edgeSet => deletionSide G e.val.out.1 e.val.out.2)
    (fun e : G.edgeSet => deletionSide G e.val.out.2 e.val.out.1)
  intro i hi j hj hij
  have hre := (graph_component_eq_iff G c hc i j).1 hij
  obtain ⟨a, b, hab, ha, hb, hs⟩ := forest_crossing_separates G hG hre S hi hj
  let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
  refine ⟨e, graph_cut_mem G c hc S hab ha hb, ?_⟩
  have he : s(e.val.out.1, e.val.out.2) = s(a, b) := edge_out G e
  have hau : G.Reachable a i := by
    by_contra h
    apply hs
    obtain ⟨p⟩ := hre
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p, ?_⟩
    intro hm
    exact h (p.takeUntil a (p.fst_mem_support_of_mem_edges hm)).reachable.symm
  have hsep := forest_delete_opposite G hau hre hs
  rcases Sym2.eq_iff.mp he with h | h
  · rw [h.1, h.2]
    simpa only [mem_deletionSide, Sym2.eq_swap (a := b) (b := a), and_comm, or_comm] using hsep
  · rw [h.1, h.2]
    simpa only [mem_deletionSide, Sym2.eq_swap (a := b) (b := a), and_comm, or_comm] using hsep

private theorem deletion_only_cut (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic)
    {a b : I} (hab : G.Adj a b) :
    cutEdges (graphUsers G) c (deletionSide G a b) = {⟨s(a, b), G.mem_edgeSet.mpr hab⟩} := by
  classical
  have hsep : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hG) hab)
  ext e
  constructor
  · intro he
    unfold cutEdges at he
    obtain ⟨_, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_filter.mp he
    have hxs := (mem_deletionSide G _ _ _).1 (mem_inter.mp hx).1
    have hyn := fun h => (mem_sdiff.mp (mem_inter.mp hy).1).2
      ((mem_deletionSide G _ _ _).2 h)
    have hxy : x ≠ y := fun h => hyn (h ▸ hxs)
    have heq : e.val = s(x, y) :=
      (Sym2.mem_and_mem_iff hxy).mp ⟨Sym2.mem_toFinset.mp (mem_inter.mp hx).2,
        Sym2.mem_toFinset.mp (mem_inter.mp hy).2⟩
    by_contra hn
    have hn' : s(x, y) ≠ s(a, b) := by
      intro h
      apply hn
      exact mem_singleton.mpr (Subtype.ext (heq.trans h))
    have hadj : G.Adj x y := G.mem_edgeSet.mp (by rw [← heq]; exact e.property)
    have hd : (G.deleteEdges {s(a, b)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hadj, by simpa using hn'⟩
    exact hyn (hxs.trans hd.reachable)
  · intro he
    obtain rfl := mem_singleton.mp he
    exact graph_cut_mem G c hc _ hab ((mem_deletionSide G _ _ _).2
      (SimpleGraph.Reachable.refl _)) (fun hn => hsep ((mem_deletionSide G _ _ _).1 hn))

omit [Fintype G.edgeSet] in
private theorem deletion_fiber (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic)
    {a b : I} (hab : G.Adj a b) :
    fiber (component (graphUsers G) c) (univ \ deletionSide G a b)
      (component (graphUsers G) c a) = deletionSide G b a := by
  classical
  have hsep : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hG) hab)
  ext x
  simp only [fiber, mem_filter, mem_sdiff, mem_univ, true_and, mem_deletionSide]
  rw [graph_component_eq_iff G c hc, Sym2.eq_swap (a := b) (b := a)]
  constructor
  · intro ⟨hn, hr⟩
    exact (reachable_delete_either G (v := b) hr.symm).resolve_left hn
  · intro hr
    refine ⟨fun ha => hsep (ha.trans hr.symm), ?_⟩
    exact (hr.mono (deleteEdges_le _)).symm.trans hab.reachable.symm

omit [Fintype G.edgeSet] in
private theorem deletion_tariff (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic)
    {a b : I} (hab : G.Adj a b)
    (hsmall : (deletionSide G a b).card ≤ (deletionSide G b a).card) :
    tariff (component (graphUsers G) c) (deletionSide G a b) = (deletionSide G a b).card := by
  apply tariff_small_side _ _ (component (graphUsers G) c a)
  · intro i hi
    exact (graph_component_eq_iff G c hc i a).2
      (((mem_deletionSide G _ _ _).1 hi).mono (deleteEdges_le _)).symm
  · rw [deletion_fiber G c hc hG hab]
    exact hsmall

/-- Exact edge-local robustness test for an arbitrary finite graph forest with
strictly positive weights, including disconnected and isolated districts. -/
theorem graph_safe_iff_edges (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe (graphUsers G) c (component (graphUsers G) c) ε ↔
      ∀ e : G.edgeSet, ε * (edgeSize G e : ℝ) ≤ c e / 2 := by
  classical
  have hpair : ∀ e : G.edgeSet, 0 < c e → (graphUsers G e).card ≤ 2 :=
    fun e _ => (graph_pair G e).le
  rw [safe_iff _ _ _ hε]
  constructor
  · intro H e
    let a := e.val.out.1
    let b := e.val.out.2
    have hab : G.Adj a b := edge_adj G e
    have he : (⟨s(a, b), G.mem_edgeSet.mpr hab⟩ : G.edgeSet) = e :=
      Subtype.ext (edge_out G e)
    have he' : (⟨s(b, a), G.mem_edgeSet.mpr hab.symm⟩ : G.edgeSet) = e :=
      Subtype.ext (Sym2.eq_swap.trans (edge_out G e))
    change ε * (min (deletionSide G a b).card (deletionSide G b a).card : ℕ) ≤ c e / 2
    rcases le_total (deletionSide G a b).card (deletionSide G b a).card with h | h
    · have hh := H (deletionSide G a b)
      rwa [deletion_tariff G c hc hG hab h, pairwise_slack _ _ (fun d => (hc d).le) hpair,
        deletion_only_cut G c hc hG hab, sum_singleton, he, ← min_eq_left h] at hh
    · have hh := H (deletionSide G b a)
      rwa [deletion_tariff G c hc hG hab.symm h, pairwise_slack _ _ (fun d => (hc d).le) hpair,
        deletion_only_cut G c hc hG hab.symm, sum_singleton, he', ← min_eq_right h] at hh
  · intro H S
    calc
      _ ≤ ε * ((∑ e ∈ cutEdges (graphUsers G) c S, edgeSize G e : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (graph_tariff_le_cut G c hc hG S)) hε
      _ = ∑ e ∈ cutEdges (graphUsers G) c S, ε * (edgeSize G e : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ e ∈ cutEdges (graphUsers G) c S, c e / 2 := sum_le_sum fun e _ => H e
      _ = _ := (pairwise_slack _ _ (fun e => (hc e).le) hpair S).symm

/-- The sharp positive radius is attained at one native edge. -/
theorem graph_sharp_radius (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic) [Nonempty G.edgeSet] :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe (graphUsers G) c (component (graphUsers G) c) ε ↔ ε ≤ r)) ∧
      ∃ e : G.edgeSet, r = c e / (2 * (edgeSize G e : ℝ)) := by
  classical
  let f : G.edgeSet → ℝ := fun e => c e / (2 * (edgeSize G e : ℝ))
  let vals := univ.image f
  have hv : vals.Nonempty := univ_nonempty.image f
  let r := vals.min' hv
  obtain ⟨e, _, hr⟩ := mem_image.mp (min'_mem vals hv)
  change f e = r at hr
  have hp (d : G.edgeSet) : 0 < (edgeSize G d : ℝ) := Nat.cast_pos.mpr (edgeSize_pos G d)
  have hmin (d : G.edgeSet) : r ≤ f d := min'_le vals _ (mem_image.mpr ⟨d, mem_univ _, rfl⟩)
  have hid (d : G.edgeSet) : f d = (c d / 2) / (edgeSize G d : ℝ) := by
    dsimp [f]
    rw [div_div]
  refine ⟨r, hr ▸ div_pos (hc e) (mul_pos two_pos (hp e)), ?_, e, hr.symm⟩
  intro ε hε
  rw [graph_safe_iff_edges G c hc hG hε]
  constructor
  · intro H
    rw [← hr, hid e]
    exact (le_div_iff₀ (hp e)).2 (H e)
  · intro H d
    have h := H.trans (hmin d)
    rw [hid d] at h
    exact (le_div_iff₀ (hp d)).1 h

/-- With no shared positive edge the permissible radius is unbounded. -/
theorem graph_safe_edgeless (hc : ∀ e, 0 < c e) (hG : G.IsAcyclic)
    [IsEmpty G.edgeSet] {ε : ℝ} (hε : 0 ≤ ε) :
    Safe (graphUsers G) c (component (graphUsers G) c) ε :=
  (graph_safe_iff_edges G c hc hG hε).2 (fun e => isEmptyElim e)

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
