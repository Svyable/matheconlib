/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Order.PosetPolytopeFaces
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.Basic

/-!
# Edges of `0/1` polytopes: the component-cube criterion

Let `Q ⊆ [0, 1]^P` be convex and let `𝟙_S`, `𝟙_T` be two of its `0/1` points. Write
`D = S ∆ T` for the coordinates where they differ and let `G` be a graph on `P`. This file
proves one criterion that decides when the segment `[𝟙_S, 𝟙_T]` is an exposed face of `Q`, and
derives from it the two classical edge criteria for Stanley's poset polytopes.

## The criterion

`isExposed_segment_iff_connected`: assume

* (tight) for every edge `p — q` of `G` inside `D`, one of the two coordinates is always at least
  as far along as the other on all of `Q`, where `progress S x p` measures how far `x` has moved
  from `𝟙_S` towards `𝟙_T` in coordinate `p`;
* (cube) for every union `K` of connected components of `G[D]`, the point `𝟙_{S ∆ K}` lies in
  `Q`, where `𝟙_{S ∆ K}` makes the moves of `K` and none of the others.

Then `[𝟙_S, 𝟙_T]` is an exposed face of `Q` if and only if `G[D]` is connected.

The two directions use the two hypotheses separately.

* `not_isExposed_segment_of_split`: if `D` splits as `K ⊔ (D \ K)` with both parts nonempty and
  both partial moves in `Q`, then `𝟙_{S ∆ K} + 𝟙_{S ∆ (D \ K)} = 𝟙_S + 𝟙_T`. A functional that is
  maximal on the segment is then maximal at `𝟙_{S ∆ K}`, which is not on the segment. Only
  (cube) is used.
* `mem_segment_of_edgeGap_eq_zero`: the explicit functional `edgeFunctional` adds up the
  coordinates off `D` and the tight differences along `G`. Its gap to the maximum is a sum of
  nonnegative terms that vanish exactly when `x` agrees with `𝟙_S` off `D` and has the same
  progress at both ends of each edge, so by connectivity at every coordinate of `D`. Only
  (tight) is used.

Both hypotheses are needed. The test file has a convex set on which the segment is a face
although `G[D]` has no edges (cube fails), and the unit square, whose diagonal is not a face
although `G[D]` is complete (tightness fails).

## The poset polytopes

Stanley's order polytope `O(P)` and chain polytope `C(P)` (R. P. Stanley, *Two poset polytopes*,
Discrete Comput. Geom. 1 (1986), 9–23, doi:10.1007/BF02187680) both satisfy the two hypotheses
for the comparability graph of `P`.

* `isExposed_orderPolytope_segment_iff`, `isExposed_orderPolytope_segment_iff_nested`: for upper
  sets `U ≠ V`, the segment `[𝟙_U, 𝟙_V]` is an edge of `O(P)` iff `U ∆ V` is connected in the
  comparability graph, iff the two sets are nested and their difference is connected. In
  `O(P)`, two comparable coordinates in `D` lie on the same side, and monotonicity orders their
  progress.
* `isExposed_chainPolytope_segment_iff`: for antichains `A ≠ B`, the segment `[𝟙_A, 𝟙_B]` is an
  edge of `C(P)` iff `A ∆ B` is connected in the comparability graph. In `C(P)`, two
  comparable coordinates in `D` lie on opposite sides, and the two-element chain inequality
  `x p + x q ≤ 1` orders their progress.

These are the edge criteria of order and chain polytopes. The order case goes back to Ikebe and
Tamura (Y. T. Ikebe and A. Tamura, *Ideal polytopes and face structures of some combinatorial
optimization problems*, Math. Program. 71 (1995), 1–15). The chain case is Chvátal's edge
criterion for stable-set polytopes (V. Chvátal, *On certain polytopes associated with graphs*,
J. Combin. Theory Ser. B 18 (1975), 138–154) applied to the comparability graph, whose stable set
polytope is `C(P)` by Stanley. Both are restated as Lemma 1.1 of T. Hibi, N. Li, Y. Sahara and
A. Shikama, *The numbers of edges of the order polytope and the chain polytope of a finite
poset*, Discrete Math. 340 (2017), 991–994. Hibi and Li compare the two polytopes in
T. Hibi and N. Li, *Unimodular equivalence of order and chain polytopes*, Math. Scand. 118
(2016), 5–12.

The single criterion above proves both, with the same functional and the same splitting
argument. The comparability graph cannot be replaced by the Hasse diagram in the chain case:
the test file shows the edge `[𝟙_{0}, 𝟙_{2}]` of `C(0 < 1 < 2)`, whose difference `{0, 2}` has no
cover relation.

The test file also proves, verbatim, the two hypotheses `OrderEdgeCriterion P` and
`ChainEdgeCriterion P` that Dave Goel's Lean package *Diameters of the Order and Chain
Polytopes of a Connected Poset (From Cited Edge Criteria)* takes as cited inputs
(https://github.com/david44hello/paper_diameters-order-chain-polytopes, commit
`f08187c33c88fd21f3efa5496b5b30f04de30c15`, Apache-2.0), for every finite poset.
-/

@[expose] public section

namespace MathEconLib.Order


section Generic

variable {P : Type*}

/-! ### Indicator vectors and progress -/

/-- The `0/1` vector of a set. -/
noncomputable def indicatorVec (S : Set P) : P → ℝ :=
  S.indicator fun _ => 1

theorem indicatorVec_of_mem {S : Set P} {p : P} (h : p ∈ S) : indicatorVec S p = 1 := by
  simp [indicatorVec, h]

theorem indicatorVec_of_notMem {S : Set P} {p : P} (h : p ∉ S) : indicatorVec S p = 0 := by
  simp [indicatorVec, h]

theorem indicatorVec_mem_box (S : Set P) (p : P) :
    0 ≤ indicatorVec S p ∧ indicatorVec S p ≤ 1 := by
  by_cases h : p ∈ S
  · rw [indicatorVec_of_mem h]; norm_num
  · rw [indicatorVec_of_notMem h]; norm_num

open Classical in
/-- How far `x` has moved away from `𝟙_S` in coordinate `p`: `1 - x p` on `S` and `x p` off
`S`. It vanishes at `𝟙_S`, and at `𝟙_T` it is `1` on `S ∆ T` and `0` elsewhere. -/
noncomputable def progress (S : Set P) (x : P → ℝ) (p : P) : ℝ :=
  if p ∈ S then 1 - x p else x p

theorem progress_of_mem {S : Set P} {x : P → ℝ} {p : P} (h : p ∈ S) :
    progress S x p = 1 - x p := by
  simp [progress, h]

theorem progress_of_notMem {S : Set P} {x : P → ℝ} {p : P} (h : p ∉ S) :
    progress S x p = x p := by
  simp [progress, h]

theorem progress_nonneg {S : Set P} {x : P → ℝ} {p : P} (h0 : 0 ≤ x p) (h1 : x p ≤ 1) :
    0 ≤ progress S x p := by
  by_cases h : p ∈ S
  · rw [progress_of_mem h]; linarith
  · rw [progress_of_notMem h]; exact h0

theorem progress_le_one {S : Set P} {x : P → ℝ} {p : P} (h0 : 0 ≤ x p) (h1 : x p ≤ 1) :
    progress S x p ≤ 1 := by
  by_cases h : p ∈ S
  · rw [progress_of_mem h]; linarith
  · rw [progress_of_notMem h]; exact h1

open Classical in
/-- The sign of coordinate `p` in `progress S`: `-1` on `S` and `1` off `S`. -/
noncomputable def edgeSign (S : Set P) (p : P) : ℝ :=
  if p ∈ S then -1 else 1

theorem edgeSign_mul_sub (S : Set P) (x : P → ℝ) (p : P) :
    edgeSign S p * (x p - indicatorVec S p) = progress S x p := by
  by_cases h : p ∈ S
  · have hs : edgeSign S p = -1 := by simp [edgeSign, h]
    rw [hs, indicatorVec_of_mem h, progress_of_mem h]; ring
  · have hs : edgeSign S p = 1 := by simp [edgeSign, h]
    rw [hs, indicatorVec_of_notMem h, progress_of_notMem h]; ring

/-! ### Symmetric differences -/

theorem set_symmDiff_empty (S : Set P) : symmDiff S ∅ = S := by
  ext p
  rw [Set.mem_symmDiff]
  simp

theorem set_symmDiff_symmDiff_cancel (S T : Set P) : symmDiff S (symmDiff S T) = T := by
  ext p
  rw [Set.mem_symmDiff, Set.mem_symmDiff]
  tauto

theorem set_symmDiff_eq_diff_of_subset {U V : Set P} (h : U ⊆ V) : symmDiff U V = V \ U := by
  ext p
  rw [Set.mem_symmDiff, Set.mem_sdiff]
  constructor
  · rintro (⟨hU, hV⟩ | hp)
    · exact absurd (h hU) hV
    · exact hp
  · exact Or.inr

theorem set_symmDiff_nonempty_of_ne {S T : Set P} (h : S ≠ T) : (symmDiff S T).Nonempty := by
  by_contra hne
  apply h
  ext p
  constructor
  · intro hp
    by_contra hq
    exact hne ⟨p, Set.mem_symmDiff.mpr (Or.inl ⟨hp, hq⟩)⟩
  · intro hq
    by_contra hp
    exact hne ⟨p, Set.mem_symmDiff.mpr (Or.inr ⟨hq, hp⟩)⟩

/-! ### Unions of components -/

/-- `K` is a union of connected components of the graph that `G` induces on `D`: it lies in `D`
and every edge of `G` inside `D` that leaves `K` ends in `K`. -/
def IsComponentUnion (G : SimpleGraph P) (D K : Set P) : Prop :=
  K ⊆ D ∧ ∀ p q, p ∈ K → q ∈ D → G.Adj p q → q ∈ K

namespace IsComponentUnion

variable {G : SimpleGraph P} {D K : Set P}

theorem empty : IsComponentUnion G D ∅ :=
  ⟨Set.empty_subset _, fun _ _ hp => by simp at hp⟩

theorem self : IsComponentUnion G D D :=
  ⟨subset_rfl, fun _ _ _ hq _ => hq⟩

/-- The rest of `D` is again a union of components. -/
theorem diff (hK : IsComponentUnion G D K) : IsComponentUnion G D (D \ K) :=
  ⟨Set.sdiff_subset, fun p q hp hq hpq => ⟨hq, fun hqK => hp.2 (hK.2 q p hqK hp.1 hpq.symm)⟩⟩

theorem mem_of_reachable (hK : IsComponentUnion G D K) {a b : D}
    (h : (G.induce D).Reachable a b) (ha : (a : P) ∈ K) : (b : P) ∈ K := by
  obtain ⟨w⟩ := h
  revert ha
  induction w with
  | nil => exact id
  | @cons u v _ hadj _ ih => exact fun ha => ih (hK.2 u v ha v.2 hadj)

/-- A nonempty union of components of a connected graph is everything. -/
theorem subset_of_connected (hK : IsComponentUnion G D K) (hconn : (G.induce D).Connected)
    (hne : K.Nonempty) : D ⊆ K := by
  obtain ⟨k, hk⟩ := hne
  intro p hp
  exact hK.mem_of_reachable (a := ⟨k, hK.1 hk⟩) (b := ⟨p, hp⟩) (hconn.preconnected _ _) hk

/-- A disconnected induced graph on a nonempty set splits into two nonempty unions of
components. -/
theorem exists_of_not_connected (hD : D.Nonempty) (h : ¬ (G.induce D).Connected) :
    ∃ K, IsComponentUnion G D K ∧ K.Nonempty ∧ (D \ K).Nonempty := by
  obtain ⟨d, hd⟩ := hD
  have : Nonempty D := ⟨⟨d, hd⟩⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : D, ¬ (G.induce D).Reachable a b := by
    by_contra hall
    exact h ⟨fun a b => by
      by_contra hr
      exact hall ⟨a, b, hr⟩⟩
  let K : Set P := {p | ∃ hp : p ∈ D, (G.induce D).Reachable a ⟨p, hp⟩}
  have hK : IsComponentUnion G D K := by
    refine ⟨fun p ⟨hpD, _⟩ => hpD, fun p q hp hq hpq => ⟨hq, ?_⟩⟩
    obtain ⟨hpD, hr⟩ := hp
    exact hr.trans
      (SimpleGraph.Adj.reachable (G := G.induce D) (u := ⟨p, hpD⟩) (v := ⟨q, hq⟩) hpq)
  refine ⟨K, hK, ⟨a, a.2, SimpleGraph.Reachable.refl _⟩, b, b.2, ?_⟩
  rintro ⟨hb, hr⟩
  exact hab hr

end IsComponentUnion

/-! ### A split edge is not a face -/

theorem indicatorVec_add_indicatorVec_split {S T K : Set P} (hKD : K ⊆ symmDiff S T) :
    indicatorVec (symmDiff S K) + indicatorVec (symmDiff S (symmDiff S T \ K)) =
      indicatorVec S + indicatorVec T := by
  funext p
  simp only [Pi.add_apply]
  by_cases hk : p ∈ K
  · have hd := hKD hk
    rw [Set.mem_symmDiff] at hd
    rcases hd with ⟨hS, hT⟩ | ⟨hT, hS⟩ <;>
      simp [indicatorVec, Set.mem_symmDiff, hS, hT, hk]
  · by_cases hS : p ∈ S <;> by_cases hT : p ∈ T <;>
      simp [indicatorVec, Set.mem_symmDiff, hS, hT, hk]

/-- **Splitting.** If the moves `S ∆ T` split into two nonempty parts `K` and `(S ∆ T) \ K`
and both partial moves stay in `Q`, then the segment `[𝟙_S, 𝟙_T]` is not an exposed face of
`Q`: the two partial moves add up to `𝟙_S + 𝟙_T`, so a functional that is maximal on the segment
is also maximal at `𝟙_{S ∆ K}`, which is not on the segment. -/
theorem not_isExposed_segment_of_split {Q : Set (P → ℝ)} {S T K : Set P}
    (hKD : K ⊆ symmDiff S T) (hu : indicatorVec S ∈ Q)
    (h₁ : indicatorVec (symmDiff S K) ∈ Q)
    (h₂ : indicatorVec (symmDiff S (symmDiff S T \ K)) ∈ Q)
    (hK : K.Nonempty) (hK' : (symmDiff S T \ K).Nonempty) :
    ¬ IsExposed ℝ Q (segment ℝ (indicatorVec S) (indicatorVec T)) := by
  intro hexp
  obtain ⟨l, hl⟩ := hexp ⟨indicatorVec S, left_mem_segment ℝ _ _⟩
  have hus := left_mem_segment ℝ (indicatorVec S) (indicatorVec T)
  have hvs := right_mem_segment ℝ (indicatorVec S) (indicatorVec T)
  rw [hl] at hus hvs
  have hsum : l (indicatorVec (symmDiff S K)) +
      l (indicatorVec (symmDiff S (symmDiff S T \ K))) =
      l (indicatorVec S) + l (indicatorVec T) := by
    rw [← map_add, ← map_add, indicatorVec_add_indicatorVec_split hKD]
  have h2 := hus.2 _ h₂
  have h3 := hvs.2 _ hu
  have hw : indicatorVec (symmDiff S K) ∈ segment ℝ (indicatorVec S) (indicatorVec T) := by
    rw [hl]
    exact ⟨h₁, fun y hy => by have := hus.2 y hy; linarith⟩
  obtain ⟨a, b, -, -, hab, hz⟩ := hw
  obtain ⟨k, hk⟩ := hK
  obtain ⟨k', hk'D, hk'K⟩ := hK'
  have e := congrFun hz k
  have e' := congrFun hz k'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e e'
  have hkD := hKD hk
  rw [Set.mem_symmDiff] at hkD hk'D
  have ha0 : a = 0 := by
    rcases hkD with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · rw [indicatorVec_of_mem hS, indicatorVec_of_notMem hT,
        indicatorVec_of_notMem (show k ∉ symmDiff S K by rw [Set.mem_symmDiff]; tauto)] at e
      linarith
    · rw [indicatorVec_of_notMem hS, indicatorVec_of_mem hT,
        indicatorVec_of_mem (show k ∈ symmDiff S K by rw [Set.mem_symmDiff]; tauto)] at e
      linarith
  rcases hk'D with ⟨hS, hT⟩ | ⟨hT, hS⟩
  · rw [indicatorVec_of_mem hS, indicatorVec_of_notMem hT,
      indicatorVec_of_mem (show k' ∈ symmDiff S K by rw [Set.mem_symmDiff]; tauto)] at e'
    linarith
  · rw [indicatorVec_of_notMem hS, indicatorVec_of_mem hT,
      indicatorVec_of_notMem (show k' ∉ symmDiff S K by rw [Set.mem_symmDiff]; tauto)] at e'
    linarith

/-! ### The exposing functional -/

open Classical in
/-- Weight `0` on the moves `S ∆ T` and `1` off them. -/
noncomputable def offWeight (S T : Set P) (p : P) : ℝ :=
  if p ∈ symmDiff S T then 0 else 1

/-- On `Q`, coordinate `p` never gets further from `𝟙_S` than coordinate `q`; both are moves. -/
def Trails (Q : Set (P → ℝ)) (S T : Set P) (p q : P) : Prop :=
  p ∈ symmDiff S T ∧ q ∈ symmDiff S T ∧ ∀ x ∈ Q, progress S x p ≤ progress S x q

open Classical in
/-- Weight `1` on trailing pairs and `0` otherwise. -/
noncomputable def trailWeight (Q : Set (P → ℝ)) (S T : Set P) (p q : P) : ℝ :=
  if Trails Q S T p q then 1 else 0

theorem offWeight_nonneg {S T : Set P} {p : P} : 0 ≤ offWeight S T p := by
  unfold offWeight
  split_ifs <;> norm_num

theorem offWeight_of_mem {S T : Set P} {p : P} (h : p ∈ symmDiff S T) : offWeight S T p = 0 := by
  simp [offWeight, h]

theorem offWeight_of_notMem {S T : Set P} {p : P} (h : p ∉ symmDiff S T) :
    offWeight S T p = 1 := by
  simp [offWeight, h]

theorem trailWeight_of_trails {Q : Set (P → ℝ)} {S T : Set P} {p q : P}
    (h : Trails Q S T p q) : trailWeight Q S T p q = 1 := by
  simp [trailWeight, h]

theorem trailWeight_of_not {Q : Set (P → ℝ)} {S T : Set P} {p q : P}
    (h : ¬ Trails Q S T p q) : trailWeight Q S T p q = 0 := by
  simp [trailWeight, h]

theorem trailWeight_mul_nonneg {Q : Set (P → ℝ)} {S T : Set P} {x : P → ℝ} (hx : x ∈ Q)
    (p q : P) : 0 ≤ trailWeight Q S T p q * (progress S x q - progress S x p) := by
  by_cases h : Trails Q S T p q
  · rw [trailWeight_of_trails h, one_mul]
    exact sub_nonneg.mpr (h.2.2 x hx)
  · rw [trailWeight_of_not h, zero_mul]

/-- The coordinate functional `x ↦ x p`. -/
def coordFunctional (p : P) : (P → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj p

theorem coordFunctional_apply (p : P) (x : P → ℝ) : coordFunctional p x = x p := rfl

variable [Fintype P]

/-- The functional that exposes the segment `[𝟙_S, 𝟙_T]`: the signed coordinates off the moves,
plus the signed difference along every trailing pair. -/
noncomputable def edgeFunctional (Q : Set (P → ℝ)) (S T : Set P) : (P → ℝ) →L[ℝ] ℝ :=
  ∑ p, (offWeight S T p * edgeSign S p) • coordFunctional p +
    ∑ p, ∑ q, trailWeight Q S T p q •
      (edgeSign S q • coordFunctional q - edgeSign S p • coordFunctional p)

theorem edgeFunctional_apply (Q : Set (P → ℝ)) (S T : Set P) (x : P → ℝ) :
    edgeFunctional Q S T x = ∑ p, offWeight S T p * edgeSign S p * x p +
      ∑ p, ∑ q, trailWeight Q S T p q * (edgeSign S q * x q - edgeSign S p * x p) := by
  simp only [edgeFunctional, add_apply, sum_apply, smul_apply, sub_apply, coordFunctional_apply,
    smul_eq_mul]

/-- How far `x` falls short of the maximum of `edgeFunctional`, written as a sum of terms that
are nonnegative on `Q`. -/
noncomputable def edgeGap (Q : Set (P → ℝ)) (S T : Set P) (x : P → ℝ) : ℝ :=
  ∑ p, offWeight S T p * progress S x p +
    ∑ p, ∑ q, trailWeight Q S T p q * (progress S x q - progress S x p)

theorem edgeFunctional_sub (Q : Set (P → ℝ)) (S T : Set P) (x : P → ℝ) :
    edgeFunctional Q S T x - edgeFunctional Q S T (indicatorVec S) = edgeGap Q S T x := by
  have h1 : ∀ p, edgeSign S p * x p - edgeSign S p * indicatorVec S p = progress S x p :=
    fun p => by rw [← mul_sub]; exact edgeSign_mul_sub S x p
  rw [edgeFunctional_apply, edgeFunctional_apply, edgeGap, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h1 p]; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h1 p, ← h1 q]; ring

theorem edgeGap_nonneg {Q : Set (P → ℝ)} {S T : Set P}
    (hbox : ∀ x ∈ Q, ∀ p, 0 ≤ x p ∧ x p ≤ 1) {x : P → ℝ} (hx : x ∈ Q) :
    0 ≤ edgeGap Q S T x := by
  unfold edgeGap
  exact add_nonneg
    (Finset.sum_nonneg fun p _ =>
      mul_nonneg offWeight_nonneg (progress_nonneg (hbox x hx p).1 (hbox x hx p).2))
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => trailWeight_mul_nonneg hx p q)

/-- On the segment every move has the same progress and nothing else moves, so the gap is
zero. -/
theorem edgeGap_eq_zero_of_mem_segment (Q : Set (P → ℝ)) {S T : Set P} {z : P → ℝ}
    (hz : z ∈ segment ℝ (indicatorVec S) (indicatorVec T)) : edgeGap Q S T z = 0 := by
  obtain ⟨a, b, -, -, hab, hz⟩ := hz
  have hon : ∀ p ∈ symmDiff S T, progress S z p = b := by
    intro p hp
    rw [Set.mem_symmDiff] at hp
    rcases hp with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · rw [← hz, progress_of_mem hS]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [indicatorVec_of_mem hS, indicatorVec_of_notMem hT]
      linarith
    · rw [← hz, progress_of_notMem hS]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [indicatorVec_of_notMem hS, indicatorVec_of_mem hT]
      ring
  have hoff : ∀ p, p ∉ symmDiff S T → progress S z p = 0 := by
    intro p hp
    by_cases hS : p ∈ S
    · have hT : p ∈ T := by
        by_contra hT
        exact hp (Set.mem_symmDiff.mpr (Or.inl ⟨hS, hT⟩))
      rw [← hz, progress_of_mem hS]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [indicatorVec_of_mem hS, indicatorVec_of_mem hT]
      linarith
    · have hT : p ∉ T := fun hT => hp (Set.mem_symmDiff.mpr (Or.inr ⟨hT, hS⟩))
      rw [← hz, progress_of_notMem hS]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [indicatorVec_of_notMem hS, indicatorVec_of_notMem hT]
      ring
  have h1 : ∑ p, offWeight S T p * progress S z p = 0 := Finset.sum_eq_zero fun p _ => by
    by_cases hp : p ∈ symmDiff S T
    · rw [offWeight_of_mem hp, zero_mul]
    · rw [hoff p hp, mul_zero]
  have h2 : ∑ p, ∑ q, trailWeight Q S T p q * (progress S z q - progress S z p) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
      by_cases h : Trails Q S T p q
      · rw [hon p h.1, hon q h.2.1, sub_self, mul_zero]
      · rw [trailWeight_of_not h, zero_mul]
  rw [edgeGap, h1, h2, add_zero]

/-- A point of `Q` with zero gap lies on the segment, provided the moves are connected and
every edge between moves is tight. -/
theorem mem_segment_of_edgeGap_eq_zero {G : SimpleGraph P} {Q : Set (P → ℝ)} {S T : Set P}
    (hconn : (G.induce (symmDiff S T)).Connected)
    (htight : ∀ p q, p ∈ symmDiff S T → q ∈ symmDiff S T → G.Adj p q →
      (∀ x ∈ Q, progress S x p ≤ progress S x q) ∨ (∀ x ∈ Q, progress S x q ≤ progress S x p))
    (hbox : ∀ x ∈ Q, ∀ p, 0 ≤ x p ∧ x p ≤ 1) {x : P → ℝ} (hx : x ∈ Q)
    (h0 : edgeGap Q S T x = 0) : x ∈ segment ℝ (indicatorVec S) (indicatorVec T) := by
  have hA : ∀ p, 0 ≤ offWeight S T p * progress S x p := fun p =>
    mul_nonneg offWeight_nonneg (progress_nonneg (hbox x hx p).1 (hbox x hx p).2)
  have hB : ∀ p q, 0 ≤ trailWeight Q S T p q * (progress S x q - progress S x p) :=
    fun p q => trailWeight_mul_nonneg hx p q
  have hAs : 0 ≤ ∑ p, offWeight S T p * progress S x p := Finset.sum_nonneg fun p _ => hA p
  have hBs : 0 ≤ ∑ p, ∑ q, trailWeight Q S T p q * (progress S x q - progress S x p) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hB p q
  rw [edgeGap] at h0
  have hoff : ∀ p, p ∉ symmDiff S T → progress S x p = 0 := by
    intro p hp
    have hle : offWeight S T p * progress S x p ≤ ∑ r, offWeight S T r * progress S x r :=
      Finset.single_le_sum (fun r _ => hA r) (Finset.mem_univ p)
    rw [offWeight_of_notMem hp, one_mul] at hle
    have := progress_nonneg (S := S) (hbox x hx p).1 (hbox x hx p).2
    linarith
  have hpair : ∀ p q, Trails Q S T p q → progress S x q = progress S x p := by
    intro p q hpq
    have hle1 : trailWeight Q S T p q * (progress S x q - progress S x p) ≤
        ∑ r, trailWeight Q S T p r * (progress S x r - progress S x p) :=
      Finset.single_le_sum (fun r _ => hB p r) (Finset.mem_univ q)
    have hle2 : ∑ r, trailWeight Q S T p r * (progress S x r - progress S x p) ≤
        ∑ s, ∑ r, trailWeight Q S T s r * (progress S x r - progress S x s) :=
      Finset.single_le_sum
        (f := fun s => ∑ r, trailWeight Q S T s r * (progress S x r - progress S x s))
        (fun s _ => Finset.sum_nonneg fun r _ => hB s r) (Finset.mem_univ p)
    rw [trailWeight_of_trails hpq, one_mul] at hle1
    have := sub_nonneg.mpr (hpq.2.2 x hx)
    linarith
  have hadj : ∀ p q, p ∈ symmDiff S T → q ∈ symmDiff S T → G.Adj p q →
      progress S x p = progress S x q := by
    intro p q hp hq hpq
    rcases htight p q hp hq hpq with h | h
    · exact (hpair p q ⟨hp, hq, h⟩).symm
    · exact hpair q p ⟨hq, hp, h⟩
  obtain ⟨⟨d, hd⟩⟩ := hconn.nonempty
  have hK : IsComponentUnion G (symmDiff S T)
      {p | p ∈ symmDiff S T ∧ progress S x p = progress S x d} :=
    ⟨fun p hp => hp.1, fun p q hp hq hpq => ⟨hq, (hadj p q hp.1 hq hpq).symm.trans hp.2⟩⟩
  have hconst : ∀ p ∈ symmDiff S T, progress S x p = progress S x d := fun p hp =>
    (hK.subset_of_connected hconn ⟨d, hd, rfl⟩ hp).2
  have ht0 : 0 ≤ progress S x d := progress_nonneg (hbox x hx d).1 (hbox x hx d).2
  have ht1 : progress S x d ≤ 1 := progress_le_one (hbox x hx d).1 (hbox x hx d).2
  refine ⟨1 - progress S x d, progress S x d, by linarith, ht0, by ring, ?_⟩
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ symmDiff S T
  · have hpt := hconst p hp
    rw [Set.mem_symmDiff] at hp
    rcases hp with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · rw [progress_of_mem hS] at hpt
      rw [indicatorVec_of_mem hS, indicatorVec_of_notMem hT]
      linarith
    · rw [progress_of_notMem hS] at hpt
      rw [indicatorVec_of_notMem hS, indicatorVec_of_mem hT]
      linarith
  · have hp0 := hoff p hp
    by_cases hS : p ∈ S
    · have hT : p ∈ T := by
        by_contra hT
        exact hp (Set.mem_symmDiff.mpr (Or.inl ⟨hS, hT⟩))
      rw [progress_of_mem hS] at hp0
      rw [indicatorVec_of_mem hS, indicatorVec_of_mem hT]
      linarith
    · have hT : p ∉ T := fun hT => hp (Set.mem_symmDiff.mpr (Or.inr ⟨hT, hS⟩))
      rw [progress_of_notMem hS] at hp0
      rw [indicatorVec_of_notMem hS, indicatorVec_of_notMem hT]
      linarith

omit [Fintype P] in
/-- **The component-cube criterion.** Let `Q ⊆ [0, 1]^P` be convex and `S ≠ T`. Suppose that
every edge of `G` between two moves `p, q ∈ S ∆ T` is tight on `Q` (one of the two progresses
is everywhere at least the other), and that for every union `K` of connected components of
`G[S ∆ T]` the partial move `𝟙_{S ∆ K}` lies in `Q`. Then `[𝟙_S, 𝟙_T]` is an exposed face of `Q`
if and only if `G[S ∆ T]` is connected.

The endpoints `𝟙_S` and `𝟙_T` lie in `Q` because `K = ∅` and `K = S ∆ T` are unions of
components. -/
theorem isExposed_segment_iff_connected [Finite P] (G : SimpleGraph P) {Q : Set (P → ℝ)}
    (hQ : Convex ℝ Q) (hbox : ∀ x ∈ Q, ∀ p, 0 ≤ x p ∧ x p ≤ 1) {S T : Set P} (hST : S ≠ T)
    (htight : ∀ p q, p ∈ symmDiff S T → q ∈ symmDiff S T → G.Adj p q →
      (∀ x ∈ Q, progress S x p ≤ progress S x q) ∨ (∀ x ∈ Q, progress S x q ≤ progress S x p))
    (hcube : ∀ K, IsComponentUnion G (symmDiff S T) K → indicatorVec (symmDiff S K) ∈ Q) :
    IsExposed ℝ Q (segment ℝ (indicatorVec S) (indicatorVec T)) ↔
      (G.induce (symmDiff S T)).Connected := by
  cases nonempty_fintype P
  have hu : indicatorVec S ∈ Q := by
    have h := hcube ∅ IsComponentUnion.empty
    rwa [set_symmDiff_empty] at h
  have hv : indicatorVec T ∈ Q := by
    have h := hcube _ IsComponentUnion.self
    rwa [set_symmDiff_symmDiff_cancel] at h
  constructor
  · intro hexp
    by_contra hnc
    obtain ⟨K, hK, hKne, hK'ne⟩ :=
      IsComponentUnion.exists_of_not_connected (set_symmDiff_nonempty_of_ne hST) hnc
    exact not_isExposed_segment_of_split hK.1 hu (hcube K hK) (hcube _ hK.diff) hKne hK'ne hexp
  · intro hconn _
    refine ⟨-edgeFunctional Q S T, ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨hQ.segment_subset hu hv hx, fun y hy => ?_⟩
      rw [neg_apply, neg_apply, neg_le_neg_iff]
      have h1 := edgeFunctional_sub Q S T x
      have h2 := edgeFunctional_sub Q S T y
      rw [edgeGap_eq_zero_of_mem_segment Q hx] at h1
      have h3 := edgeGap_nonneg (S := S) (T := T) hbox hy
      linarith
    · rintro ⟨hxQ, hmax⟩
      have h := hmax _ hu
      rw [neg_apply, neg_apply, neg_le_neg_iff] at h
      have h1 := edgeFunctional_sub Q S T x
      have h3 := edgeGap_nonneg (S := S) (T := T) hbox hxQ
      exact mem_segment_of_edgeGap_eq_zero hconn htight hbox hxQ (le_antisymm (by linarith) h3)

end Generic

/-! ### Stanley's order and chain polytopes -/

section Posets

variable {P : Type*} [PartialOrder P]

/-- The comparability graph of a poset: two elements are adjacent when one is below the
other. -/
def comparabilityGraph (P : Type*) [PartialOrder P] : SimpleGraph P :=
  SimpleGraph.fromRel (· < ·)

theorem comparabilityGraph_adj {p q : P} :
    (comparabilityGraph P).Adj p q ↔ p < q ∨ q < p := by
  rw [comparabilityGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun hpq => ?_, h⟩
    subst hpq
    rcases h with h | h <;> exact lt_irrefl _ h

theorem indicatorVec_mem_orderPolytope {U : Set P} (hU : IsUpperSet U) :
    indicatorVec U ∈ orderPolytope P := by
  refine ⟨fun p => ?_, fun a b hab => ?_⟩
  · by_cases h : p ∈ U
    · simp [indicatorVec_of_mem h]
    · simp [indicatorVec_of_notMem h]
  · by_cases hb : b ∈ U
    · by_cases ha : a ∈ U
      · simp [indicatorVec_of_mem ha, indicatorVec_of_mem hb]
      · simp [indicatorVec_of_notMem ha, indicatorVec_of_mem hb]
    · have ha : a ∉ U := fun ha => hb (hU hab ha)
      simp [indicatorVec_of_notMem ha, indicatorVec_of_notMem hb]

/-- In the order polytope two comparable moves lie on the same side, and monotonicity orders
their progress. -/
theorem orderPolytope_tight {U V : Set P} (hU : IsUpperSet U) (hV : IsUpperSet V) {p q : P}
    (hp : p ∈ symmDiff U V) (hq : q ∈ symmDiff U V) (hpq : p < q) :
    (∀ x ∈ orderPolytope P, progress U x p ≤ progress U x q) ∨
      (∀ x ∈ orderPolytope P, progress U x q ≤ progress U x p) := by
  rw [Set.mem_symmDiff] at hp hq
  rcases hp with ⟨hpU, _⟩ | ⟨hpV, hpU⟩
  · have hqU : q ∈ U := hU hpq.le hpU
    right
    intro x hx
    rw [progress_of_mem hpU, progress_of_mem hqU]
    linarith [hx.2 hpq.le]
  · have hqV : q ∈ V := hV hpq.le hpV
    have hqU : q ∉ U := by
      rcases hq with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd hqV h
      · exact h
    left
    intro x hx
    rw [progress_of_notMem hpU, progress_of_notMem hqU]
    exact hx.2 hpq.le

/-- Flipping a union of comparability components of `U ∆ V` inside `U` gives an upper set. -/
theorem isUpperSet_symmDiff_of_isComponentUnion {G : SimpleGraph P}
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) {U V K : Set P} (hU : IsUpperSet U)
    (hV : IsUpperSet V) (hK : IsComponentUnion G (symmDiff U V) K) :
    IsUpperSet (symmDiff U K) := by
  intro a b hab ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ha
  rw [Set.mem_symmDiff] at ha ⊢
  rcases ha with ⟨haU, haK⟩ | ⟨haK, haU⟩
  · left
    refine ⟨hU hab haU, fun hbK => haK ?_⟩
    have hbD := hK.1 hbK
    have hbV : b ∉ V := by
      rw [Set.mem_symmDiff] at hbD
      rcases hbD with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd (hU hab haU) h
    by_cases haV : a ∈ V
    · exact absurd (hV hab haV) hbV
    · exact hK.2 b a hbK (Set.mem_symmDiff.mpr (Or.inl ⟨haU, haV⟩)) ((hG b a).mpr (Or.inr hlt))
  · have haD := hK.1 haK
    have haV : a ∈ V := by
      rw [Set.mem_symmDiff] at haD
      rcases haD with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h haU
      · exact h
    have hbV := hV hab haV
    by_cases hbU : b ∈ U
    · left
      refine ⟨hbU, fun hbK => ?_⟩
      have hbD := hK.1 hbK
      rw [Set.mem_symmDiff] at hbD
      rcases hbD with ⟨_, h⟩ | ⟨_, h⟩
      · exact h hbV
      · exact h hbU
    · right
      exact ⟨hK.2 a b haK (Set.mem_symmDiff.mpr (Or.inr ⟨hbV, hbU⟩)) ((hG a b).mpr (Or.inl hlt)),
        hbU⟩

/-- In the chain polytope, two comparable coordinates sum to at most one. -/
theorem chainPolytope_pair_le {x : P → ℝ} (hx : x ∈ chainPolytope P) {p q : P} (hpq : p < q) :
    x p + x q ≤ 1 := by
  classical
  have hchain : IsChain (· ≤ ·) (({p, q} : Finset P) : Set P) := by
    intro a ha b hb _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl hpq.le
    · exact Or.inr hpq.le
    · exact Or.inl le_rfl
  have h := hx.2 _ hchain
  rwa [Finset.sum_pair hpq.ne] at h

theorem chainPolytope_box {x : P → ℝ} (hx : x ∈ chainPolytope P) (p : P) :
    0 ≤ x p ∧ x p ≤ 1 := by
  classical
  refine ⟨hx.1 p, ?_⟩
  have h := hx.2 {p} (by simp)
  simpa using h

/-- The `0/1` vector of an antichain lies in the chain polytope (each chain meets an antichain
at most once). -/
theorem indicatorVec_mem_chainPolytope {A : Set P} (hA : IsAntichain (· ≤ ·) A) :
    indicatorVec A ∈ chainPolytope P := by
  classical
  refine ⟨fun p => ?_, fun s hs => ?_⟩
  · by_cases hp : p ∈ A
    · simp [indicatorVec_of_mem hp]
    · simp [indicatorVec_of_notMem hp]
  · have hsub : (s.filter (· ∈ A)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      rcases hs ha.1 hb.1 hne with hle | hle
      · exact hne (hA.eq ha.2 hb.2 hle)
      · exact hne (hA.eq hb.2 ha.2 hle).symm
    have hsum : ∑ q ∈ s, indicatorVec A q = ((s.filter (· ∈ A)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ A
      · simp [indicatorVec_of_mem hq, hq]
      · simp [indicatorVec_of_notMem hq, hq]
    rw [hsum]
    exact_mod_cast hsub

/-- In the chain polytope two comparable moves lie on opposite sides, and the two-element chain
inequality orders their progress. -/
theorem chainPolytope_tight {A B : Set P} (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B) {p q : P} (hp : p ∈ symmDiff A B) (hq : q ∈ symmDiff A B)
    (hpq : p < q) :
    (∀ x ∈ chainPolytope P, progress A x p ≤ progress A x q) ∨
      (∀ x ∈ chainPolytope P, progress A x q ≤ progress A x p) := by
  rw [Set.mem_symmDiff] at hp hq
  rcases hp with ⟨hpA, _⟩ | ⟨hpB, hpA⟩
  · have hqA : q ∉ A := fun hqA => hpq.ne (hA.eq hpA hqA hpq.le)
    right
    intro x hx
    rw [progress_of_mem hpA, progress_of_notMem hqA]
    linarith [chainPolytope_pair_le hx hpq]
  · have hqB : q ∉ B := fun hqB => hpq.ne (hB.eq hpB hqB hpq.le)
    have hqA : q ∈ A := by
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hqB
    left
    intro x hx
    rw [progress_of_notMem hpA, progress_of_mem hqA]
    linarith [chainPolytope_pair_le hx hpq]

/-- Flipping a union of comparability components of `A ∆ B` inside `A` gives an antichain. -/
theorem isAntichain_symmDiff_of_isComponentUnion {G : SimpleGraph P}
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) {A B K : Set P} (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B) (hK : IsComponentUnion G (symmDiff A B) K) :
    IsAntichain (· ≤ ·) (symmDiff A K) := by
  intro a ha b hb hne hab
  have hlt : a < b := lt_of_le_of_ne hab hne
  rw [Set.mem_symmDiff] at ha hb
  have side : ∀ c, c ∈ K → c ∉ A → c ∈ B := fun c hcK hcA => by
    have hcD := hK.1 hcK
    rw [Set.mem_symmDiff] at hcD
    rcases hcD with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hcA
    · exact h
  rcases ha with ⟨haA, haK⟩ | ⟨haK, haA⟩ <;> rcases hb with ⟨hbA, hbK⟩ | ⟨hbK, hbA⟩
  · exact hne (hA.eq haA hbA hab)
  · have hbB := side b hbK hbA
    by_cases haB : a ∈ B
    · exact hne (hB.eq haB hbB hab)
    · exact haK (hK.2 b a hbK (Set.mem_symmDiff.mpr (Or.inl ⟨haA, haB⟩))
        ((hG b a).mpr (Or.inr hlt)))
  · have haB := side a haK haA
    by_cases hbB : b ∈ B
    · exact hne (hB.eq haB hbB hab)
    · exact hbK (hK.2 a b haK (Set.mem_symmDiff.mpr (Or.inl ⟨hbA, hbB⟩))
        ((hG a b).mpr (Or.inl hlt)))
  · exact hne (hB.eq (side a haK haA) (side b hbK hbA) hab)

/-- Two upper sets that are not nested differ in two comparability components: the part
`U \ V` of the moves is a union of components. -/
theorem isComponentUnion_diff_of_isUpperSet {G : SimpleGraph P}
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) {U V : Set P} (hU : IsUpperSet U)
    (hV : IsUpperSet V) : IsComponentUnion G (symmDiff U V) (U \ V) := by
  refine ⟨fun p hp => Set.mem_symmDiff.mpr (Or.inl hp), fun p q hp hq hpq => ?_⟩
  rw [Set.mem_symmDiff] at hq
  rcases hq with hq | ⟨hqV, hqU⟩
  · exact hq
  · exfalso
    rcases (hG p q).mp hpq with h | h
    · exact hqU (hU h.le hp.1)
    · exact hp.2 (hV h.le hqV)

variable [Finite P]

/-- **Edges of the order polytope.** For upper sets `U ≠ V` and any graph `G` whose edges are
the comparable pairs, `[𝟙_U, 𝟙_V]` is an edge of Stanley's order polytope iff `U ∆ V` is
connected in `G`. -/
theorem isExposed_orderPolytope_segment_iff {U V : Set P} (hU : IsUpperSet U)
    (hV : IsUpperSet V) (hUV : U ≠ V) (G : SimpleGraph P)
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) :
    IsExposed ℝ (orderPolytope P) (segment ℝ (indicatorVec U) (indicatorVec V)) ↔
      (G.induce (symmDiff U V)).Connected :=
  isExposed_segment_iff_connected G convex_orderPolytope (fun _ hx p => hx.1 p) hUV
    (fun p q hp hq hpq => by
      rcases (hG p q).mp hpq with h | h
      · exact orderPolytope_tight hU hV hp hq h
      · exact (orderPolytope_tight hU hV hq hp h).symm)
    (fun _ hK =>
      indicatorVec_mem_orderPolytope (isUpperSet_symmDiff_of_isComponentUnion hG hU hV hK))

/-- **Edges of the order polytope, nested form** (Ikebe–Tamura; Hibi–Li–Sahara–Shikama,
Lemma 1.1(a)). For upper sets `U ≠ V`, `[𝟙_U, 𝟙_V]` is an edge of `O(P)` iff the two sets are
nested and their difference is connected in the comparability graph. -/
theorem isExposed_orderPolytope_segment_iff_nested {U V : Set P} (hU : IsUpperSet U)
    (hV : IsUpperSet V) (hUV : U ≠ V) (G : SimpleGraph P)
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) :
    IsExposed ℝ (orderPolytope P) (segment ℝ (indicatorVec U) (indicatorVec V)) ↔
      (U ⊆ V ∧ (G.induce (V \ U)).Connected) ∨ (V ⊆ U ∧ (G.induce (U \ V)).Connected) := by
  rw [isExposed_orderPolytope_segment_iff hU hV hUV G hG]
  constructor
  · intro hconn
    by_cases hsub : U ⊆ V
    · left
      rw [set_symmDiff_eq_diff_of_subset hsub] at hconn
      exact ⟨hsub, hconn⟩
    · right
      obtain ⟨u, huU, huV⟩ := Set.not_subset.mp hsub
      have hD := (isComponentUnion_diff_of_isUpperSet hG hU hV).subset_of_connected hconn
        ⟨u, huU, huV⟩
      have hVU : V ⊆ U := fun p hpV => by
        by_contra hpU
        exact (hD (Set.mem_symmDiff.mpr (Or.inr ⟨hpV, hpU⟩))).2 hpV
      refine ⟨hVU, ?_⟩
      rw [symmDiff_comm, set_symmDiff_eq_diff_of_subset hVU] at hconn
      exact hconn
  · rintro (⟨hsub, hconn⟩ | ⟨hsub, hconn⟩)
    · rwa [set_symmDiff_eq_diff_of_subset hsub]
    · rwa [symmDiff_comm, set_symmDiff_eq_diff_of_subset hsub]

/-- **Edges of the chain polytope** (Chvátal's criterion for the comparability graph;
Hibi–Li–Sahara–Shikama, Lemma 1.1(b)). For antichains `A ≠ B` and any graph `G` whose edges
are the comparable pairs, `[𝟙_A, 𝟙_B]` is an edge of Stanley's chain polytope iff `A ∆ B` is
connected in `G`. -/
theorem isExposed_chainPolytope_segment_iff {A B : Set P} (hA : IsAntichain (· ≤ ·) A)
    (hB : IsAntichain (· ≤ ·) B) (hAB : A ≠ B) (G : SimpleGraph P)
    (hG : ∀ p q, G.Adj p q ↔ p < q ∨ q < p) :
    IsExposed ℝ (chainPolytope P) (segment ℝ (indicatorVec A) (indicatorVec B)) ↔
      (G.induce (symmDiff A B)).Connected :=
  isExposed_segment_iff_connected G convex_chainPolytope (fun _ hx p => chainPolytope_box hx p)
    hAB
    (fun p q hp hq hpq => by
      rcases (hG p q).mp hpq with h | h
      · exact chainPolytope_tight hA hB hp hq h
      · exact (chainPolytope_tight hA hB hq hp h).symm)
    (fun _ hK =>
      indicatorVec_mem_chainPolytope (isAntichain_symmDiff_of_isComponentUnion hG hA hB hK))

end Posets

end MathEconLib.Order
