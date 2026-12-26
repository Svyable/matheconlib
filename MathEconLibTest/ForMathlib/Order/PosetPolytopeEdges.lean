/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.ForMathlib.Order.PosetPolytopeEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The component-cube criterion: Goel's cited edge criteria and three falsifiers

## Goel's two cited inputs, proved

Dave Goel's package *Diameters of the Order and Chain Polytopes of a Connected Poset (From Cited
Edge Criteria)* (https://github.com/david44hello/paper_diameters-order-chain-polytopes, commit
`f08187c33c88fd21f3efa5496b5b30f04de30c15`, file `lean/LeeDiam/Defs/All.lean`, Apache-2.0,
Copyright (C) Dave Goel 2026) states its results with two hypotheses,
`OrderEdgeCriterion P` and `ChainEdgeCriterion P`, the classical edge criteria of the order and
chain polytopes. The definitions below are copied from that file without change, apart from the
enclosing namespace. `orderEdgeCriterion_holds` and `chainEdgeCriterion_holds` prove both for
every finite poset, so each theorem of the package that takes them holds unconditionally.

Goel's order polytope uses the antitone convention (its vertices are the lower sets), while
`MathEconLib.Order.orderPolytope` uses Stanley's monotone convention (its vertices are the upper
sets). `goel_orderPolytope_eq` identifies Goel's `O(P)` with Stanley's `O(Pᵒᵈ)`; the chain
polytopes agree on the nose.

## Falsifiers

* `cube_hypothesis_needed`: the segment `[0, 𝟙]` in `ℝ^2` is an exposed face of itself, although
  its two coordinates are not joined in the empty graph. Every hypothesis of the criterion
  except the cube condition holds.
* `tight_hypothesis_needed`: the diagonal of the unit square is not a face, although its two
  coordinates are joined in the complete graph. Every hypothesis except tightness holds.
* `chain_edge_needs_comparability`: in the chain `0 < 1 < 2`, the segment `[𝟙_{0}, 𝟙_{2}]` is an
  edge of the chain polytope, but `{0, 2}` is not connected in the Hasse diagram. The chain edge
  criterion is about the comparability graph, not the cover graph.
-/

namespace MathEconLibTest.Order.PosetPolytopeEdges

/-! ### Goel's definitions, verbatim -/

namespace HibiLi

open Finset

section Faces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- `F` is a nonempty face of `Q`: nonempty and exposed (cut out by maximizing a continuous
linear functional). -/
def IsFace (Q F : Set V) : Prop := F.Nonempty ∧ IsExposed ℝ Q F

end Faces

section Posets

variable (P : Type*) [Fintype P] [PartialOrder P]

/-- A chain of `P`: a finite totally ordered subset (the empty set counts). -/
def IsChainSet (K : Finset P) : Prop := IsChain (· ≤ ·) (K : Set P)

/-- Chain polytope: `{x ∈ ℝ_{≥0}^P : Σ_{p∈K} x_p ≤ 1 for every chain K}`. -/
def chainPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChainSet P K → ∑ p ∈ K, x p ≤ 1}

end Posets

section ZeroOne

variable {P : Type*}

/-- The indicator vector `ρ(S) ∈ ℝ^P` of a subset `S ⊆ P`. -/
noncomputable def setVector (S : Set P) : P → ℝ := S.indicator (fun _ => 1)

end ZeroOne

end HibiLi

namespace LeeDiam

section Order

variable {P : Type} [PartialOrder P]

/-- Two elements are comparable: one is smaller than the other (comparable elements are
distinct). -/
def Comp (p q : P) : Prop := p < q ∨ q < p

variable (P) in
/-- The comparability graph of `P`: two elements are joined when one is smaller than the
other. -/
def compGraph : SimpleGraph P where
  Adj := Comp
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (lt_irrefl _) (lt_irrefl _)⟩

/-- A connected set: nonempty, and the comparability graph induces a connected graph on it. -/
def IsConnSet (D : Set P) : Prop := ((compGraph P).induce D).Connected

/-- An ideal (lower set): a subset that contains, with each of its elements, every smaller
element. -/
abbrev IsIdeal (I : Set P) : Prop := IsLowerSet I

/-- An antichain: a set of pairwise incomparable elements. -/
abbrev IsAntichainSet (A : Set P) : Prop := IsAntichain (· ≤ ·) A

end Order

section Polytopes

variable (P : Type) [Fintype P] [PartialOrder P]

/-- The order polytope `O(P)`: `{x ∈ [0,1]^P : x_q ≤ x_p whenever p ≤ q}`, whose vertices are
the indicator vectors of the ideals. -/
def orderPolytope : Set (P → ℝ) := {x | (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧ ∀ p q, p ≤ q → x q ≤ x p}

/-- The chain polytope `C(P)`: `{x ≥ 0 : Σ_{p ∈ K} x_p ≤ 1 for every chain K}`. -/
abbrev chainPolytope : Set (P → ℝ) := HibiLi.chainPolytope P

end Polytopes

section CitedInputs

/-- Theorem 2.1, part 1 (Ikebe and Tamura 1995; Hibi and Li 2019; restated in Hibi, Li, Sahara,
and Shikama 2017, Lemma 1.1(a)): for a finite poset `P`, two distinct ideals `I ≠ J` give an
edge of `O(P)` iff, up to swapping, `I ⊆ J` and `J \ I` is connected in the comparability graph
of `P`. -/
def OrderEdgeCriterion (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ I J : Set P, IsIdeal I → IsIdeal J → I ≠ J →
    (HibiLi.IsFace (orderPolytope P) (segment ℝ (HibiLi.setVector I) (HibiLi.setVector J)) ↔
      (I ⊆ J ∧ IsConnSet (J \ I)) ∨ (J ⊆ I ∧ IsConnSet (I \ J)))

/-- Theorem 2.1, part 2 (Chvátal 1975 for stable-set polytopes with Stanley 1986; restated in
Hibi, Li, Sahara, and Shikama 2017, Lemma 1.1(b)): for a finite poset `P`, two distinct
antichains `A ≠ B` give an edge of `C(P)` iff `A △ B` is connected in the comparability graph
of `P`. -/
def ChainEdgeCriterion (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ A B : Set P, IsAntichainSet A → IsAntichainSet B → A ≠ B →
    (HibiLi.IsFace (chainPolytope P) (segment ℝ (HibiLi.setVector A) (HibiLi.setVector B)) ↔
      IsConnSet (symmDiff A B))

end CitedInputs

end LeeDiam

/-! ### Both cited inputs hold -/

section Discharge

open MathEconLib.Order

theorem isFace_segment_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (Q : Set V) (u v : V) :
    HibiLi.IsFace Q (segment ℝ u v) ↔ IsExposed ℝ Q (segment ℝ u v) :=
  ⟨And.right, fun h => ⟨⟨u, left_mem_segment ℝ u v⟩, h⟩⟩

/-- Goel's order polytope of `P` (antitone convention) is Stanley's order polytope of the dual
poset (monotone convention). -/
theorem goel_orderPolytope_eq (P : Type) [Fintype P] [PartialOrder P] :
    LeeDiam.orderPolytope P = (orderPolytope Pᵒᵈ : Set (P → ℝ)) := by
  ext x
  exact ⟨fun h => ⟨h.1, fun a b hab => h.2 b a hab⟩, fun h => ⟨h.1, fun p q hpq => h.2 hpq⟩⟩

/-- **Goel's `OrderEdgeCriterion` holds for every finite poset.** -/
theorem orderEdgeCriterion_holds (P : Type) [Fintype P] [PartialOrder P] :
    LeeDiam.OrderEdgeCriterion P := by
  intro I J hI hJ hIJ
  rw [isFace_segment_iff, goel_orderPolytope_eq]
  exact isExposed_orderPolytope_segment_iff_nested (P := Pᵒᵈ) (U := I) (V := J) hI hJ hIJ
    (LeeDiam.compGraph P) (fun _ _ => Or.comm)

/-- **Goel's `ChainEdgeCriterion` holds for every finite poset.** -/
theorem chainEdgeCriterion_holds (P : Type) [Fintype P] [PartialOrder P] :
    LeeDiam.ChainEdgeCriterion P := by
  intro A B hA hB hAB
  rw [isFace_segment_iff]
  exact isExposed_chainPolytope_segment_iff hA hB hAB (LeeDiam.compGraph P)
    (fun _ _ => Iff.rfl)

end Discharge

/-! ### Falsifiers -/

section Falsifiers

open MathEconLib.Order

theorem eq_of_reachable_of_forall_not_adj {V : Type*} {H : SimpleGraph V}
    (hH : ∀ u v, ¬ H.Adj u v) {u v : V} (h : H.Reachable u v) : u = v := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hH _ _)

theorem mem_symmDiff_empty_univ (p : Fin 2) : p ∈ symmDiff (∅ : Set (Fin 2)) Set.univ := by
  rw [Set.mem_symmDiff]
  simp

/-- **The cube condition is needed.** On the segment `Q = [0, 𝟙] ⊆ ℝ^2`, with the empty graph,
`Q` is convex and in the box, tightness holds vacuously, and the endpoints differ, yet the
segment is an exposed face of `Q` while the two moves are not connected. (The cube condition
fails: `𝟙_{0} ∉ Q`.) -/
theorem cube_hypothesis_needed :
    Convex ℝ (segment ℝ (indicatorVec (∅ : Set (Fin 2))) (indicatorVec Set.univ)) ∧
    (∀ x ∈ segment ℝ (indicatorVec (∅ : Set (Fin 2))) (indicatorVec Set.univ),
      ∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
    (∀ p q : Fin 2, ¬ (⊥ : SimpleGraph (Fin 2)).Adj p q) ∧
    IsExposed ℝ (segment ℝ (indicatorVec (∅ : Set (Fin 2))) (indicatorVec Set.univ))
      (segment ℝ (indicatorVec ∅) (indicatorVec Set.univ)) ∧
    ¬ ((⊥ : SimpleGraph (Fin 2)).induce (symmDiff ∅ Set.univ)).Connected := by
  refine ⟨convex_segment _ _, ?_, fun p q h => by simp at h, fun _ => ⟨0, by ext x; simp⟩, ?_⟩
  · rintro x ⟨a, b, ha, hb, hab, rfl⟩ p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, mul_one,
      indicatorVec_of_notMem (Set.notMem_empty p), indicatorVec_of_mem (Set.mem_univ p)]
    constructor <;> linarith
  · intro hc
    have h := eq_of_reachable_of_forall_not_adj (fun _ _ h => by simp at h)
      (hc.preconnected ⟨0, mem_symmDiff_empty_univ 0⟩ ⟨1, mem_symmDiff_empty_univ 1⟩)
    have h01 := congrArg Subtype.val h
    exact absurd h01 (by decide)

/-- The unit square. -/
def unitSquare : Set (Fin 2 → ℝ) := {x | ∀ p, 0 ≤ x p ∧ x p ≤ 1}

theorem connected_top_induce {V : Type*} {D : Set V} (hD : D.Nonempty) :
    ((⊤ : SimpleGraph V).induce D).Connected := by
  obtain ⟨d, hd⟩ := hD
  haveI : Nonempty D := ⟨⟨d, hd⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simpa [Subtype.ext_iff] using h)

/-- **Tightness is needed.** On the unit square, with the complete graph, the square is convex
and in the box, every `0/1` point (in particular every partial move) lies in it, and the two
moves are joined, yet the diagonal `[0, 𝟙]` is not an exposed face. (Tightness fails: neither
coordinate dominates the other on the square.) -/
theorem tight_hypothesis_needed :
    Convex ℝ unitSquare ∧
    (∀ K : Set (Fin 2), indicatorVec (symmDiff ∅ K) ∈ unitSquare) ∧
    ((⊤ : SimpleGraph (Fin 2)).induce (symmDiff ∅ Set.univ)).Connected ∧
    ¬ IsExposed ℝ unitSquare (segment ℝ (indicatorVec ∅) (indicatorVec Set.univ)) := by
  have hbox : ∀ S : Set (Fin 2), indicatorVec S ∈ unitSquare := fun S p =>
    indicatorVec_mem_box S p
  refine ⟨?_, fun K => hbox _, connected_top_induce ⟨0, mem_symmDiff_empty_univ 0⟩, ?_⟩
  · intro x hx y hy a b ha hb hab p
    obtain ⟨hx0, hx1⟩ := hx p
    obtain ⟨hy0, hy1⟩ := hy p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [mul_nonneg ha hx0, mul_nonneg hb hy0,
      mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · refine not_isExposed_segment_of_split (K := {0}) ?_ (hbox _) (hbox _) (hbox _)
      ⟨0, Set.mem_singleton 0⟩ ⟨1, mem_symmDiff_empty_univ 1, by simp⟩
    intro p _
    exact mem_symmDiff_empty_univ p

/-- In a linear order every nonempty set is connected in the comparability graph. -/
theorem connected_induce_comparabilityGraph {L : Type*} [LinearOrder L] {D : Set L}
    (hD : D.Nonempty) : ((comparabilityGraph L).induce D).Connected := by
  obtain ⟨d, hd⟩ := hD
  haveI : Nonempty D := ⟨⟨d, hd⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    have hne : (u : L) ≠ v := fun h' => h (Subtype.ext h')
    show (comparabilityGraph L).Adj (u : L) v
    rcases lt_trichotomy (u : L) v with h' | h' | h'
    · exact comparabilityGraph_adj.mpr (Or.inl h')
    · exact absurd h' hne
    · exact comparabilityGraph_adj.mpr (Or.inr h')

/-- **The chain edge criterion needs comparability, not covering.** In the chain `0 < 1 < 2`
the segment `[𝟙_{0}, 𝟙_{2}]` is an edge of the chain polytope, but `{0, 2}` is not connected in
the Hasse diagram, since neither element covers the other. -/
theorem chain_edge_needs_comparability :
    IsExposed ℝ (chainPolytope (Fin 3))
        (segment ℝ (indicatorVec ({0} : Set (Fin 3))) (indicatorVec {2})) ∧
      ¬ ((SimpleGraph.hasse (Fin 3)).induce (symmDiff ({0} : Set (Fin 3)) {2})).Connected := by
  have h2 : (2 : Fin 3) ∈ symmDiff ({0} : Set (Fin 3)) {2} := by
    rw [Set.mem_symmDiff]
    right
    simp
  constructor
  · rw [isExposed_chainPolytope_segment_iff (isAntichain_singleton _ _)
      (isAntichain_singleton _ _) (by simp) (comparabilityGraph (Fin 3))
      (fun _ _ => comparabilityGraph_adj)]
    exact connected_induce_comparabilityGraph ⟨2, h2⟩
  · have hK : IsComponentUnion (SimpleGraph.hasse (Fin 3)) (symmDiff ({0} : Set (Fin 3)) {2})
        {0} := by
      refine ⟨fun p hp => ?_, fun p q hp hq hpq => ?_⟩
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        rw [Set.mem_symmDiff]
        left
        simp
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        rw [Set.mem_symmDiff] at hq
        rcases hq with ⟨hq, _⟩ | ⟨hq, _⟩
        · exact hq
        · exfalso
          rw [Set.mem_singleton_iff] at hq
          subst hq
          rw [SimpleGraph.hasse_adj] at hpq
          rcases hpq with h | h
          · exact h.2 (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)
          · exact absurd h.1 (by decide)
    intro hc
    have h := hK.subset_of_connected hc ⟨0, Set.mem_singleton 0⟩ h2
    simp at h

end Falsifiers

end MathEconLibTest.Order.PosetPolytopeEdges
