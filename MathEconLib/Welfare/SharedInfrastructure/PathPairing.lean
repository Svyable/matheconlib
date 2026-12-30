/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.SharedInfrastructure.ForestRadius
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Path-pairing cut bound

A matching across the two sides of each positive-cost user component is
charged to any separating crossing edge. The assigned pairs are disjoint,
so an edge receives no more pairs than either side of its deletion cut.
No centroid root is required.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.SharedInfrastructure.BillingRadius

open Finset

variable {I B E : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

omit [Fintype I] [DecidableEq I] in
private theorem card_le_endpoint_side {P : Type*} (Q : Finset P)
    (S T : Finset I) (l r : P → I) (hli : Function.Injective l) (hri : Function.Injective r)
    (hl : ∀ p, l p ∈ S) (hr : ∀ p, r p ∉ S)
    (hT : ∀ p ∈ Q, l p ∈ T ∨ r p ∈ T) : Q.card ≤ T.card := by
  classical
  let f : Q → T := fun p =>
    if h : l p.val ∈ T then ⟨l p.val, h⟩
    else ⟨r p.val, (hT p.val p.property).resolve_left h⟩
  have hinj : Function.Injective f := by
    intro p q heq
    apply Subtype.ext
    have hev := congrArg Subtype.val heq
    by_cases hp : l p.val ∈ T
    · by_cases hq : l q.val ∈ T
      · exact hli (by simpa [f, hp, hq] using hev)
      · have h : l p.val = r q.val := by simpa [f, hp, hq] using hev
        exact False.elim (hr q.val (h ▸ hl p.val))
    · by_cases hq : l q.val ∈ T
      · have h : r p.val = l q.val := by simpa [f, hp, hq] using hev
        exact False.elim (hr p.val (h.symm ▸ hl q.val))
      · exact hri (by simpa [f, hp, hq] using hev)
  simpa using Fintype.card_le_of_injective f hinj

/-- Any family of cuts separating opposite-side pairs in each component
bounds the coalition tariff by the sum of the smaller side sizes. Pair
endpoints are injective on each side, so each edge can receive at most the
size of either deletion side. -/
theorem tariff_le_pair_separation (tag : I → B) (S : Finset I) (F : Finset E)
    (L R : E → Finset I)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, tag i = tag j →
      ∃ e ∈ F, (i ∈ L e ∧ j ∈ R e) ∨ (j ∈ L e ∧ i ∈ R e)) :
    tariff tag S ≤ ∑ e ∈ F, min (L e).card (R e).card := by
  classical
  let A := fun k : B => fiber tag S k
  let D := fun k : B => fiber tag (univ \ S) k
  let n := fun k : B => min (A k).card (D k).card
  let P := Σ k : B, Fin (n k)
  let lsub : (p : P) → A p.1 := fun p =>
    (A p.1).equivFin.symm (Fin.castLEEmb (min_le_left _ _) p.2)
  let rsub : (p : P) → D p.1 := fun p =>
    (D p.1).equivFin.symm (Fin.castLEEmb (min_le_right _ _) p.2)
  let l : P → I := fun p => (lsub p).val
  let r : P → I := fun p => (rsub p).val
  have hl (p : P) : l p ∈ S ∧ tag (l p) = p.1 :=
    mem_filter.mp (lsub p).property
  have hr (p : P) : r p ∉ S ∧ tag (r p) = p.1 := by
    have h := mem_filter.mp (rsub p).property
    exact ⟨(mem_sdiff.mp h.1).2, h.2⟩
  have hli : Function.Injective l := by
    rintro ⟨k, a⟩ ⟨j, b⟩ h
    have hk := (hl ⟨k, a⟩).2
    have hj := (hl ⟨j, b⟩).2
    have heq : k = j := hk.symm.trans ((congrArg tag h).trans hj)
    subst j
    have hab : a = b := by
      apply (Fin.castLEEmb (min_le_left (A k).card (D k).card)).injective
      apply (A k).equivFin.symm.injective
      exact Subtype.ext h
    subst b
    rfl
  have hri : Function.Injective r := by
    rintro ⟨k, a⟩ ⟨j, b⟩ h
    have hk := (hr ⟨k, a⟩).2
    have hj := (hr ⟨j, b⟩).2
    have heq : k = j := hk.symm.trans (h ▸ hj)
    subst j
    have hab : a = b := by
      apply (Fin.castLEEmb (min_le_right (A k).card (D k).card)).injective
      apply (D k).equivFin.symm.injective
      exact Subtype.ext h
    subst b
    rfl
  have hchoice (p : P) : ∃ e ∈ F,
      (l p ∈ L e ∧ r p ∈ R e) ∨ (r p ∈ L e ∧ l p ∈ R e) :=
    hsep _ (hl p).1 _ (hr p).1 ((hl p).2.trans (hr p).2.symm)
  let edge : P → E := fun p => Classical.choose (hchoice p)
  have heF (p : P) : edge p ∈ F := (Classical.choose_spec (hchoice p)).1
  have heS (p : P) : (l p ∈ L (edge p) ∧ r p ∈ R (edge p)) ∨
      (r p ∈ L (edge p) ∧ l p ∈ R (edge p)) := (Classical.choose_spec (hchoice p)).2
  let Q : E → Finset P := fun e => univ.filter (fun p => edge p = e)
  have hcard (e : E) : (Q e).card ≤ min (L e).card (R e).card := by
    apply le_min
    · apply card_le_endpoint_side (Q e) S (L e) l r hli hri (fun p => (hl p).1)
        (fun p => (hr p).1)
      intro p hp
      have h := heS p
      rw [(mem_filter.mp hp).2] at h
      exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · apply card_le_endpoint_side (Q e) S (R e) l r hli hri (fun p => (hl p).1)
        (fun p => (hr p).1)
      intro p hp
      have h := heS p
      rw [(mem_filter.mp hp).2] at h
      exact h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hsum : ∑ e ∈ F, (Q e).card = Fintype.card P := by
    simpa [Q, heF] using sum_card_fiberwise_eq_card_filter (univ : Finset P) F edge
  calc
    tariff tag S = Fintype.card P := by
      simp [P, n, A, D, tariff, Fintype.card_sigma]
    _ = ∑ e ∈ F, (Q e).card := hsum.symm
    _ ≤ _ := sum_le_sum fun e _ => hcard e

/-! ## Native graph path separation -/

open SimpleGraph

variable (G : SimpleGraph I)

omit [Fintype I] [DecidableEq I] in
private theorem walk_crosses {u v : I} (p : G.Walk u v) (S : Finset I)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, G.Adj a b ∧ a ∈ S ∧ b ∉ S ∧ s(a, b) ∈ p.edges := by
  classical
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons u b v h p ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x, y, hxy, hx, hy, he⟩ := ih hb hv
      exact ⟨x, y, hxy, hx, hy, by simp [Walk.edges_cons, he]⟩
    · exact ⟨u, b, h, hu, hb, by simp [Walk.edges_cons]⟩

omit [Fintype I] [DecidableEq I] in
/-- A crossing edge on the unique path of a forest separates the specified
opposite-side endpoints when it is deleted. -/
theorem forest_crossing_separates (hG : G.IsAcyclic) {u v : I} (hre : G.Reachable u v)
    (S : Finset I) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, G.Adj a b ∧ a ∈ S ∧ b ∉ S ∧
      ¬ (G.deleteEdges {s(a, b)}).Reachable u v := by
  classical
  obtain ⟨p, hp⟩ := hre.exists_isPath
  obtain ⟨a, b, hab, ha, hb, he⟩ := walk_crosses G p S hu hv
  refine ⟨a, b, hab, ha, hb, ?_⟩
  intro hn
  obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hn
  have heq : (⟨p, hp⟩ : G.Path u v) = q.toPath := (hG.subsingleton_path u v).elim _ _
  have he' : s(a, b) ∈ (q.toPath : G.Walk u v).edges := by
    rw [← heq]
    exact he
  exact hq (q.edges_toPath_subset_edges he')

omit [Fintype I] [DecidableEq I] in
/-- Deleting a single edge separates its connected component into at most
two reachable pieces, one at either endpoint. -/
theorem reachable_delete_either {u v w : I} (h : G.Reachable u w) :
    (G.deleteEdges {s(u, v)}).Reachable u w ∨
      (G.deleteEdges {s(u, v)}).Reachable v w := by
  classical
  let H := G.deleteEdges {s(u, v)}
  have h' := (G.reachable_iff_reflTransGen u w).1 h
  clear h
  induction h' with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl u)
  | @tail a b _ hab ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with h | h
      · obtain ⟨_, h₂⟩ := h
        subst b
        exact Or.inr (SimpleGraph.Reachable.refl v)
      · obtain ⟨_, h₂⟩ := h
        subst b
        exact Or.inl (SimpleGraph.Reachable.refl u)
    · have hH : H.Adj a b := by
        exact deleteEdges_adj.mpr ⟨hab, by simpa using he⟩
      exact ih.elim (fun hr => Or.inl (hr.trans hH.reachable))
        (fun hr => Or.inr (hr.trans hH.reachable))

omit [Fintype I] [DecidableEq I] in
/-- Native components on the two sides of an acyclic edge deletion. The
endpoints of a connected pair separated by that edge lie on opposite sides. -/
theorem forest_delete_opposite {a b u v : I}
    (hau : G.Reachable a u) (huv : G.Reachable u v)
    (hsep : ¬ (G.deleteEdges {s(a, b)}).Reachable u v) :
    ((G.deleteEdges {s(a, b)}).Reachable a u ∧
      (G.deleteEdges {s(a, b)}).Reachable b v) ∨
    ((G.deleteEdges {s(a, b)}).Reachable b u ∧
      (G.deleteEdges {s(a, b)}).Reachable a v) := by
  have hav := hau.trans huv
  rcases reachable_delete_either G (v := b) hau with h1 | h1
  · rcases reachable_delete_either G (v := b) hav with h2 | h2
    · exact False.elim (hsep (h1.symm.trans h2))
    · exact Or.inl ⟨h1, h2⟩
  · rcases reachable_delete_either G (v := b) hav with h2 | h2
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hsep (h1.symm.trans h2))

end MathEconLib.Welfare.SharedInfrastructure.BillingRadius
