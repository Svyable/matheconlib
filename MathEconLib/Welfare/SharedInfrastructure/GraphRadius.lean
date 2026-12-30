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
  exact G.mem_edgeSet.mp (by rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq];
    exact e.property)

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
      G.mem_edgeSet.mp (by change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet;
        rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]; exact e.property)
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

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
