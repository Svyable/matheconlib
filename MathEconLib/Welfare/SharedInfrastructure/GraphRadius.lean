/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.NativeForestRadius
import Mathlib.Tactic.Linarith

/-!
# Cut certificates for arbitrary finite positive user graphs

The positive shared-cost graph can have cycles and disconnected components.
Each edge represents one aggregated positive pairwise sharing cost, not a
physical distribution network. Zero-cost and private charges are excluded
from this representation. No acyclicity hypothesis is needed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
  [Fintype G.edgeSet] (c : G.edgeSet → ℝ)

/-- The weighted boundary half-cost of a coalition. -/
def graphCutCost (S : Finset I) : ℝ :=
  ∑ e ∈ cutEdges (graphUsers G) c S, c e / 2

/-- Number of perturbation pairs available inside one component. -/
def componentCutSize (tag : I → Finset I) (k S : Finset I) : ℕ :=
  min S.card (fiber tag (univ \ S) k).card

omit [Fintype I] [Fintype G.edgeSet] in
private theorem graphUsers_endpoints (e : G.edgeSet) :
    graphUsers G e = {e.val.out.1, e.val.out.2} := by
  calc
    graphUsers G e = e.val.toFinset := rfl
    _ = s(e.val.out.1, e.val.out.2).toFinset := congrArg Sym2.toFinset e.val.out_eq.symm
    _ = _ := Sym2.toFinset_mk_eq

private theorem cut_mem_endpoints (hc : ∀ e, 0 < c e) (S : Finset I) (e : G.edgeSet) :
    e ∈ cutEdges (graphUsers G) c S ↔
      (e.val.out.1 ∈ S ∧ e.val.out.2 ∉ S) ∨
      (e.val.out.2 ∈ S ∧ e.val.out.1 ∉ S) := by
  classical
  rw [cutEdges, mem_filter, graphUsers_endpoints]
  constructor
  · rintro ⟨_, _, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxs := (mem_inter.mp hx).1
    have hys := (mem_sdiff.mp (mem_inter.mp hy).1).2
    have hx' := mem_insert.mp (mem_inter.mp hx).2
    have hy' := mem_insert.mp (mem_inter.mp hy).2
    rcases hx' with h | h
    · subst x
      rcases hy' with h | h
      · subst y
        exact False.elim (hys hxs)
      · obtain rfl := mem_singleton.mp h
        exact Or.inl ⟨hxs, hys⟩
    · obtain rfl := mem_singleton.mp h
      rcases hy' with h | h
      · subst y
        exact Or.inr ⟨hxs, hys⟩
      · obtain rfl := mem_singleton.mp h
        exact False.elim (hys hxs)
  · intro h
    refine ⟨mem_univ _, hc e, ?_, ?_⟩
    · rcases h with h | h
      · exact ⟨_, mem_inter.mpr ⟨h.1, mem_insert_self _ _⟩⟩
      · exact ⟨_, mem_inter.mpr ⟨h.1, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    · rcases h with h | h
      · exact ⟨_, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h.2⟩,
          mem_insert_of_mem (mem_singleton_self _)⟩⟩
      · exact ⟨_, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h.2⟩, mem_insert_self _ _⟩⟩

omit [Fintype G.edgeSet] in
private theorem edge_component_eq (hc : ∀ e, 0 < c e) (e : G.edgeSet) :
    component (graphUsers G) c e.val.out.1 = component (graphUsers G) c e.val.out.2 := by
  apply (graph_component_eq_iff G c hc _ _).2
  apply SimpleGraph.Adj.reachable
  apply G.mem_edgeSet.mp
  rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]
  exact e.property

/-- Each crossing edge belongs to exactly one component's crossing cut. -/
theorem graph_cut_component_fiber (hc : ∀ e, 0 < c e) (S k : Finset I) :
    cutEdges (graphUsers G) c (fiber (component (graphUsers G) c) S k) =
      (cutEdges (graphUsers G) c S).filter
        (fun e => component (graphUsers G) c e.val.out.1 = k) := by
  classical
  ext e
  rw [mem_filter, cut_mem_endpoints G c hc, cut_mem_endpoints G c hc]
  simp only [fiber, mem_filter]
  rw [← edge_component_eq G c hc e]
  tauto

/-- Boundary half-costs add across the genuine positive-cost components. -/
theorem graph_cutCost_fiberwise (hc : ∀ e, 0 < c e) (S : Finset I) :
    ∑ k : Finset I, graphCutCost G c (fiber (component (graphUsers G) c) S k) =
      graphCutCost G c S := by
  unfold graphCutCost
  simp_rw [graph_cut_component_fiber G c hc S]
  exact Finset.sum_fiberwise (cutEdges (graphUsers G) c S)
    (fun e => component (graphUsers G) c e.val.out.1) (fun e => c e / 2)

omit [Fintype G.edgeSet] in
private theorem tariff_one_component (tag : I → Finset I) (k S : Finset I)
    (hS : ∀ x ∈ S, tag x = k) :
    tariff tag S = componentCutSize tag k S := by
  have hf : fiber tag S k = S := by
    ext x
    simp only [fiber, mem_filter]
    exact ⟨And.left, fun hx => ⟨hx, hS x hx⟩⟩
  have ho (l : Finset I) (hl : l ≠ k) : fiber tag S l = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    have hx' := mem_filter.mp hx
    exact hl (hx'.2.symm.trans (hS x hx'.1))
  unfold tariff componentCutSize
  rw [sum_eq_single k]
  · rw [hf]
  · intro l _ hl
    simp [ho l hl]
  · simp

omit [Fintype G.edgeSet] in
private theorem complement_fiber (tag : I → Finset I) (S k : Finset I) :
    fiber tag (univ \ fiber tag S k) k = fiber tag (univ \ S) k := by
  ext i
  simp only [fiber, mem_filter, mem_sdiff, mem_univ, true_and]
  tauto

omit [Fintype G.edgeSet] in
private theorem tariff_fiberwise (tag : I → Finset I) (S : Finset I) :
    tariff tag S = ∑ k, componentCutSize tag k (fiber tag S k) := by
  unfold tariff componentCutSize
  simp_rw [complement_fiber]

private theorem pairwise_graph_slack (hc : ∀ e, 0 < c e) (S : Finset I) :
    slack (graphUsers G) c S = graphCutCost G c S :=
  pairwise_slack _ _ (fun e => (hc e).le)
    (fun e _ => (Sym2.card_toFinset_of_not_isDiag e.val
      (G.not_isDiag_of_mem_edgeSet e.property)).le) S

/-- The universal billing test reduces exactly to individual genuine components;
coalitions combining disconnected components cannot tighten the radius. -/
theorem graph_safe_iff_component_cuts (hc : ∀ e, 0 < c e) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe (graphUsers G) c (component (graphUsers G) c) ε ↔
      ∀ k S : Finset I, (∀ x ∈ S, component (graphUsers G) c x = k) →
        ε * (componentCutSize (component (graphUsers G) c) k S : ℝ) ≤ graphCutCost G c S := by
  rw [safe_iff _ _ _ hε]
  constructor
  · intro H k S hS
    rw [← tariff_one_component _ _ _ hS, ← pairwise_graph_slack G c hc]
    exact H S
  · intro H S
    rw [tariff_fiberwise, Nat.cast_sum, mul_sum, pairwise_graph_slack G c hc,
      ← graph_cutCost_fiberwise G c hc S]
    exact sum_le_sum fun k _ => H k _ fun x hx => (mem_filter.mp hx).2

/-- Some component admits a nontrivial cut whenever the positive graph has an
edge, and the sharp positive radius is attained on one such component. -/
theorem graph_sharp_component_radius (hc : ∀ e, 0 < c e) [Nonempty G.edgeSet] :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe (graphUsers G) c (component (graphUsers G) c) ε ↔ ε ≤ r)) ∧
      ∃ k S : Finset I, (∀ x ∈ S, component (graphUsers G) c x = k) ∧
        0 < componentCutSize (component (graphUsers G) c) k S ∧
        r = graphCutCost G c S / (componentCutSize (component (graphUsers G) c) k S : ℝ) := by
  classical
  let tag := component (graphUsers G) c
  let f : Finset I × Finset I → ℝ := fun p =>
    graphCutCost G c p.2 / (componentCutSize tag p.1 p.2 : ℝ)
  let cs : Finset (Finset I × Finset I) := univ.filter fun p =>
    (∀ i ∈ p.2, tag i = p.1) ∧ 0 < componentCutSize tag p.1 p.2
  let vals := cs.image f
  have hv : vals.Nonempty := by
    obtain ⟨e⟩ := ‹Nonempty G.edgeSet›
    let a := e.val.out.1
    let b := e.val.out.2
    have hab : G.Adj a b :=
      G.mem_edgeSet.mp (by
        change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
        rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]
        exact e.property)
    have heq : tag a = tag b := edge_component_eq G c hc e
    have hb : b ∈ fiber tag (univ \ {a}) (tag a) := by
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simpa using hab.ne.symm⟩, heq.symm⟩
    have hp : 0 < componentCutSize tag (tag a) {a} := by
      exact lt_min (card_pos.mpr ⟨a, mem_singleton_self _⟩) (card_pos.mpr ⟨b, hb⟩)
    refine ⟨f (tag a, {a}), mem_image.mpr ⟨(tag a, {a}), ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, ⟨by simp, hp⟩⟩
  let r := vals.min' hv
  obtain ⟨p, hp, hr⟩ := mem_image.mp (min'_mem vals hv)
  have hP := (mem_filter.mp hp).2
  change f p = r at hr
  have hpos : 0 < (componentCutSize tag p.1 p.2 : ℝ) := Nat.cast_pos.mpr hP.2
  have hslack : 0 < graphCutCost G c p.2 := by
    rw [← pairwise_graph_slack G c hc]
    apply slack_pos_of_tariff_pos _ _ (fun e => (hc e).le)
    rw [tariff_one_component tag p.1 p.2 hP.1]
    exact hP.2
  refine ⟨r, hr ▸ div_pos hslack hpos, ?_, p.1, p.2, hP.1, hP.2, hr.symm⟩
  intro ε hε
  rw [graph_safe_iff_component_cuts G c hc hε]
  constructor
  · intro H
    rw [← hr]
    exact (le_div_iff₀ hpos).2 (H p.1 p.2 hP.1)
  · intro H k S hk
    by_cases hz : componentCutSize tag k S = 0
    · change ε * (componentCutSize tag k S : ℝ) ≤ graphCutCost G c S
      rw [hz, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun e _ => div_nonneg (hc e).le two_pos.le
    · have hs := Nat.pos_of_ne_zero hz
      have hmin : r ≤ f (k, S) :=
        min'_le vals _ (mem_image.mpr ⟨(k,S), mem_filter.mpr ⟨mem_univ _, hk, hs⟩, rfl⟩)
      exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).1 (H.trans hmin)

/-! ## Connected coalitions and bond reduction -/

/-- The spanning graph that keeps precisely the edges internal to a side. -/
def sideGraph (S : Finset I) : SimpleGraph I where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Any two districts in a side have a path staying in that side. -/
def SideConnected (S : Finset I) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (sideGraph G S).Reachable x y

private theorem graph_cut_partition {B : Type*} [Fintype B] [DecidableEq B]
    (hc : ∀ e, 0 < c e) (S : Finset I) (tag : I → B)
    (ht : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → tag x = tag y)
    {M : Type*} [AddCommMonoid M] (f : G.edgeSet → M) :
    ∑ k, ∑ e ∈ cutEdges (graphUsers G) c (fiber tag S k), f e =
      ∑ e ∈ cutEdges (graphUsers G) c S, f e := by
  classical
  let owner : G.edgeSet → B := fun e => if e.val.out.1 ∈ S then tag e.val.out.1 else tag e.val.out.2
  have hpart (k : B) :
      cutEdges (graphUsers G) c (fiber tag S k) =
        (cutEdges (graphUsers G) c S).filter (fun e => owner e = k) := by
    ext e
    rw [mem_filter, cut_mem_endpoints G c hc, cut_mem_endpoints G c hc]
    simp only [fiber, mem_filter, owner]
    by_cases ha : e.val.out.1 ∈ S <;> by_cases hb : e.val.out.2 ∈ S
    · have he := ht _ ha _ hb (G.mem_edgeSet.mp (by
        rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]; exact e.property))
      simp [ha, hb, he]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp_rw [hpart]
  exact Finset.sum_fiberwise (cutEdges (graphUsers G) c S) owner f

private theorem min_sum_le_sum_min {B : Type*} (T : Finset B) (a : B → ℕ) (b : ℕ) :
    min (∑ i ∈ T, a i) b ≤ ∑ i ∈ T, min (a i) b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

omit [Fintype G.edgeSet] in
private theorem component_complement (tag : I → Finset I) (k S : Finset I)
    (hS : ∀ x ∈ S, tag x = k) :
    fiber tag (univ \ fiber tag (univ \ S) k) k = S := by
  ext x
  simp only [fiber, mem_filter, mem_sdiff, mem_univ, true_and]
  by_cases h : x ∈ S
  · simp [h, hS x h]
  · simp [h]

private theorem cut_complement_component (hc : ∀ e, 0 < c e) (k S : Finset I)
    (hS : ∀ x ∈ S, component (graphUsers G) c x = k) :
    cutEdges (graphUsers G) c
      (fiber (component (graphUsers G) c) (univ \ S) k) =
      cutEdges (graphUsers G) c S := by
  classical
  ext e
  rw [cut_mem_endpoints G c hc, cut_mem_endpoints G c hc]
  simp only [fiber, mem_filter, mem_sdiff, mem_univ, true_and]
  have he := edge_component_eq G c hc e
  rw [← he]
  by_cases h : component (graphUsers G) c e.val.out.1 = k
  · simp [h, and_comm, or_comm]
  · have ha : e.val.out.1 ∉ S := fun hm => h (hS _ hm)
    have hb : e.val.out.2 ∉ S := fun hm => h (he.trans (hS _ hm))
    simp [h, ha, hb]

private theorem cut_count_pos (hc : ∀ e, 0 < c e) (k S : Finset I)
    (hS : ∀ x ∈ S, component (graphUsers G) c x = k)
    (hp : 0 < componentCutSize (component (graphUsers G) c) k S) :
    0 < (cutEdges (graphUsers G) c S).card := by
  have hs := slack_pos_of_tariff_pos (graphUsers G) c (fun e => (hc e).le) S
    (by rwa [tariff_one_component _ _ _ hS])
  rw [pairwise_graph_slack G c hc, graphCutCost] at hs
  by_contra! h
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty] at hs
  exact lt_irrefl _ hs

/-- If one side is disconnected, cutting its induced components suffices. Each
nonempty part has strictly fewer boundary edges; their smaller-side sizes
together dominate the original cut size. -/
private theorem cut_split_step (hc : ∀ e, 0 < c e) {ε : ℝ} (hε : 0 ≤ ε)
    (k S : Finset I) (hS : ∀ x ∈ S, component (graphUsers G) c x = k)
    (hp : 0 < componentCutSize (component (graphUsers G) c) k S)
    (hnot : ¬ SideConnected G S)
    (hrec : ∀ T : Finset I, (∀ x ∈ T, component (graphUsers G) c x = k) →
      (cutEdges (graphUsers G) c T).card < (cutEdges (graphUsers G) c S).card →
      ε * (componentCutSize (component (graphUsers G) c) k T : ℝ) ≤ graphCutCost G c T) :
    ε * (componentCutSize (component (graphUsers G) c) k S : ℝ) ≤ graphCutCost G c S := by
  classical
  let H := sideGraph G S
  let := Fintype.ofFinite H.ConnectedComponent
  let tag := H.connectedComponentMk
  let P : H.ConnectedComponent → Finset I := fun j => fiber tag S j
  let C := component (graphUsers G) c
  let U := fiber C (univ \ S) k
  have hP (j : H.ConnectedComponent) : P j ⊆ S := fun _ hi => (mem_filter.mp hi).1
  have hlabel (j : H.ConnectedComponent) : ∀ i ∈ P j, C i = k := fun i hi => hS i (hP j hi)
  have hU : 0 < U.card := hp.trans_le (min_le_right _ _)
  have hcomp (j : H.ConnectedComponent) : U ⊆ fiber C (univ \ P j) k := by
    intro x hx
    obtain ⟨hx', ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hx').2 (hP j h)⟩, ht⟩
  have hsize (j : H.ConnectedComponent) :
      min (P j).card U.card ≤ componentCutSize C k (P j) :=
    min_le_min_left _ (card_le_card (hcomp j))
  have ht : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → tag x = tag y :=
    fun _ hx _ hy hadj => ConnectedComponent.sound
      ((show H.Adj _ _ from ⟨hadj, hx, hy⟩).reachable)
  have hcount : ∑ j, (cutEdges (graphUsers G) c (P j)).card =
      (cutEdges (graphUsers G) c S).card := by
    simpa [P] using graph_cut_partition G c hc S tag ht (fun _ => (1 : ℕ))
  have hcost : ∑ j, graphCutCost G c (P j) = graphCutCost G c S := by
    exact graph_cut_partition G c hc S tag ht (fun e => c e / 2)
  have hcards : ∑ j, (P j).card = S.card := by
    simpa [P, fiber] using
      sum_card_fiberwise_eq_card_filter S (univ : Finset H.ConnectedComponent) tag
  have hden : componentCutSize C k S ≤ ∑ j, componentCutSize C k (P j) := calc
    _ = min (∑ j, (P j).card) U.card := by rw [hcards]; rfl
    _ ≤ ∑ j, min (P j).card U.card := min_sum_le_sum_min univ _ _
    _ ≤ _ := sum_le_sum fun j _ => hsize j
  have hpos (j : H.ConnectedComponent) (hj : (P j).Nonempty) :
      0 < (cutEdges (graphUsers G) c (P j)).card :=
    cut_count_pos G c hc k (P j) (hlabel j)
      ((lt_min (card_pos.mpr hj) hU).trans_le (hsize j))
  have hnot' : ∃ x ∈ S, ∃ y ∈ S, tag x ≠ tag y := by
    by_contra! hn
    apply hnot
    intro x hx y hy
    exact ConnectedComponent.exact (hn x hx y hy)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot'
  have hlt (j : H.ConnectedComponent) : (cutEdges (graphUsers G) c (P j)).card <
      (cutEdges (graphUsers G) c S).card := by
    have hother : ∃ l : H.ConnectedComponent, l ≠ j ∧ (P l).Nonempty := by
      by_cases h : tag x = j
      · exact ⟨tag y, fun hyj => hxy (h.trans hyj.symm), ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩⟩
      · exact ⟨tag x, h, ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    obtain ⟨l, hlj, hl⟩ := hother
    have hle := single_le_sum (f := fun i => (cutEdges (graphUsers G) c (P i)).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hlj, mem_univ l⟩)
    have hs := sum_erase_add (s := (univ : Finset H.ConnectedComponent))
      (f := fun i => (cutEdges (graphUsers G) c (P i)).card) (mem_univ j)
    rw [hcount] at hs
    have hpl := hpos l hl
    omega
  calc
    _ ≤ ε * ((∑ j, componentCutSize C k (P j) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hden) hε
    _ = ∑ j, ε * (componentCutSize C k (P j) : ℝ) := by rw [Nat.cast_sum, mul_sum]
    _ ≤ ∑ j, graphCutCost G c (P j) := sum_le_sum fun j _ => hrec _ (hlabel j) (hlt j)
    _ = _ := hcost

/-- On an arbitrary positive-cost user graph it suffices to check bonds:
the two sides of the cut are each connected inside the same component.
The proof descends strictly on crossing-edge count, not on vertices. -/
theorem graph_safe_iff_bond_cuts (hc : ∀ e, 0 < c e) {ε : ℝ} (hε : 0 ≤ ε) :
    Safe (graphUsers G) c (component (graphUsers G) c) ε ↔
      ∀ k S : Finset I, (∀ x ∈ S, component (graphUsers G) c x = k) →
      SideConnected G S →
      SideConnected G (fiber (component (graphUsers G) c) (univ \ S) k) →
      ε * (componentCutSize (component (graphUsers G) c) k S : ℝ) ≤ graphCutCost G c S := by
  classical
  rw [graph_safe_iff_component_cuts G c hc hε]
  constructor
  · intro H k S hs _ _
    exact H k S hs
  · intro H k S hS
    let C := component (graphUsers G) c
    have main : ∀ n : ℕ, ∀ T : Finset I, (∀ x ∈ T, C x = k) →
        (cutEdges (graphUsers G) c T).card = n →
        ε * (componentCutSize C k T : ℝ) ≤ graphCutCost G c T := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro T hT hn
        by_cases hz : componentCutSize C k T = 0
        · rw [hz, Nat.cast_zero, mul_zero]
          exact sum_nonneg fun e _ => div_nonneg (hc e).le two_pos.le
        have hp := Nat.pos_of_ne_zero hz
        let V := fiber C (univ \ T) k
        by_cases hs : SideConnected G T
        · by_cases hv : SideConnected G V
          · exact H k T hT hs hv
          · have hV : ∀ x ∈ V, C x = k := fun _ hx => (mem_filter.mp hx).2
            have hsame : componentCutSize C k V = componentCutSize C k T := by
              unfold componentCutSize
              rw [component_complement C k T hT, min_comm]
            have hcuts := cut_complement_component G c hc k T hT
            have h := cut_split_step G c hc hε k V hV (by rwa [hsame]) hv
              (fun U hU hlt => ih _ (by rw [hcuts, hn] at hlt; exact hlt) U hU rfl)
            rw [hsame, graphCutCost, hcuts] at h
            exact h
        · exact cut_split_step G c hc hε k T hT hp hs
            (fun U hU hlt => ih _ (by rwa [hn] at hlt) U hU rfl)
    exact main _ S hS rfl

/-- The sharp radius in any nonempty-edge finite positive user graph is
attained by a bond in one connected component, without acyclicity. -/
theorem graph_sharp_bond_radius (hc : ∀ e, 0 < c e) [Nonempty G.edgeSet] :
    ∃ r : ℝ, 0 < r ∧
      (∀ ε : ℝ, 0 ≤ ε → (Safe (graphUsers G) c (component (graphUsers G) c) ε ↔ ε ≤ r)) ∧
      ∃ k S : Finset I, (∀ x ∈ S, component (graphUsers G) c x = k) ∧
        SideConnected G S ∧
        SideConnected G (fiber (component (graphUsers G) c) (univ \ S) k) ∧
        0 < componentCutSize (component (graphUsers G) c) k S ∧
        r = graphCutCost G c S / (componentCutSize (component (graphUsers G) c) k S : ℝ) := by
  classical
  obtain ⟨r, hr, hsafe, _⟩ := graph_sharp_component_radius G c hc
  let C := component (graphUsers G) c
  let f : Finset I × Finset I → ℝ := fun p =>
    graphCutCost G c p.2 / (componentCutSize C p.1 p.2 : ℝ)
  let cs : Finset (Finset I × Finset I) := univ.filter fun p =>
    (∀ i ∈ p.2, C i = p.1) ∧ SideConnected G p.2 ∧
    SideConnected G (fiber C (univ \ p.2) p.1) ∧ 0 < componentCutSize C p.1 p.2
  let vals := cs.image f
  have hv : vals.Nonempty := by
    by_contra hn
    have hpos : 0 ≤ r + 1 := by linarith
    have H : Safe (graphUsers G) c C (r + 1) := by
      apply (graph_safe_iff_bond_cuts G c hc hpos).2
      intro k S hS hs ht
      have hz : componentCutSize C k S = 0 := by
        by_contra hz
        exact hn ⟨f (k,S), mem_image.mpr ⟨(k,S),
          mem_filter.mpr ⟨mem_univ _, hS, hs, ht, Nat.pos_of_ne_zero hz⟩, rfl⟩⟩
      change (r + 1) * (componentCutSize C k S : ℝ) ≤ graphCutCost G c S
      rw [hz, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun e _ => div_nonneg (hc e).le two_pos.le
    have hle := (hsafe _ hpos).mp H
    linarith
  let q := vals.min' hv
  obtain ⟨p, hp, hq⟩ := mem_image.mp (min'_mem vals hv)
  obtain ⟨hlabel, hconn, hconn', hsize⟩ := (mem_filter.mp hp).2
  change f p = q at hq
  have hpos : 0 < (componentCutSize C p.1 p.2 : ℝ) := Nat.cast_pos.mpr hsize
  have Hr := (graph_safe_iff_bond_cuts G c hc hr.le).mp ((hsafe _ hr.le).mpr le_rfl)
    p.1 p.2 hlabel hconn hconn'
  have hrq : r ≤ q := by
    rw [← hq]
    exact (le_div_iff₀ hpos).2 Hr
  have hqpos : 0 ≤ q := hr.le.trans hrq
  have Hq : Safe (graphUsers G) c C q := by
    apply (graph_safe_iff_bond_cuts G c hc hqpos).2
    intro k S hs hconn hcomp
    by_cases hz : componentCutSize C k S = 0
    · change q * (componentCutSize C k S : ℝ) ≤ graphCutCost G c S
      rw [hz, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun e _ => div_nonneg (hc e).le two_pos.le
    · have hp' := Nat.pos_of_ne_zero hz
      have hm : q ≤ f (k,S) :=
        min'_le vals _ (mem_image.mpr ⟨(k,S),
          mem_filter.mpr ⟨mem_univ _, hs, hconn, hcomp, hp'⟩, rfl⟩)
      exact (le_div_iff₀ (Nat.cast_pos.mpr hp')).1 hm
  have hqr : q ≤ r := (hsafe _ hqpos).mp Hq
  exact ⟨r, hr, hsafe, p.1, p.2, hlabel, hconn, hconn', hsize,
    (le_antisymm hrq hqr).trans hq.symm⟩

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
