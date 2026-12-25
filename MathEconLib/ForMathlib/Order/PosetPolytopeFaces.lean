/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Order.PosetPolytopes
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Which exposed faces Stanley's transfer map carries to faces

Stanley's transfer map `orderToChain` is a piecewise-linear bijection from the
order polytope onto the chain polytope (R. P. Stanley, *Two poset polytopes*,
Discrete Comput. Geom. 1 (1986), 9–23, doi:10.1007/BF02187680). Hibi and Li
showed that the two polytopes are unimodularly equivalent exactly when the
poset contains no copy of the five-point poset `X` (T. Hibi and N. Li,
*Unimodular equivalence of order and chain polytopes*, Math. Scand. 118 (2016),
5–12). That criterion says that *some* lattice-preserving affine map matches
the two polytopes. It says nothing about the transfer map itself, which is the
map that moves optimizers between the two descriptions.

This file gives the sharp criterion for the transfer map.

## Main results

* `isExposed_image_orderToChain_iff`: the transfer map sends every exposed face
  of the order polytope to an exposed face of the chain polytope if and only if
  every principal ideal `Set.Iic p` is a chain.
* `isExposed_image_orderToChain`: the sufficient direction. On the chain
  polytope the inverse map is the linear map `idealSumMap` (sum over the
  principal ideal), so each exposed face transports with an explicit
  functional.
* `not_convex_image_capFace` (falsifier): if `a` and `b` are incomparable and
  both below `c`, the cap face `x c = 1` of the order polytope maps to a
  non-convex set. Both unit vectors `unitVec a` and `unitVec b` lie in the
  image, but their midpoint does not. The three-element poset `a, b < c` is
  `X`-free, so the two polytopes are unimodularly equivalent there, and the
  transfer map still fails to carry this face to a face.
* `orderToChain_convexCombination`: when every principal ideal is a chain, the
  transfer map is affine on the order polytope. Downstream, policy chambers in
  schedule coordinates are then convex.
-/

@[expose] public section

namespace MathEconLib.Order

open Finset

variable {P : Type*} [PartialOrder P] [Fintype P]

/-! ### Convexity of the two polytopes -/

omit [Fintype P] in
/-- Stanley's order polytope is convex. -/
theorem convex_orderPolytope : Convex ℝ (orderPolytope P) := by
  intro x hx z hz a b ha hb hab
  refine ⟨fun p => ⟨?_, ?_⟩, fun p q hpq => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 p).1) (mul_nonneg hb (hz.1 p).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have k1 := mul_le_mul_of_nonneg_left (hx.1 p).2 ha
    have k2 := mul_le_mul_of_nonneg_left (hz.1 p).2 hb
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have k1 := mul_le_mul_of_nonneg_left (hx.2 hpq) ha
    have k2 := mul_le_mul_of_nonneg_left (hz.2 hpq) hb
    linarith

omit [Fintype P] in
/-- Stanley's chain polytope is convex. -/
theorem convex_chainPolytope : Convex ℝ (chainPolytope P) := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun p => ?_, fun s hs => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy.1 p)) (mul_nonneg hb (hz.1 p))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have k1 := mul_le_mul_of_nonneg_left (hy.2 s hs) ha
    have k2 := mul_le_mul_of_nonneg_left (hz.2 s hs) hb
    linarith

/-! ### The ideal-sum map -/

open Classical in
/-- Sum over the principal ideal: `y ↦ (p ↦ ∑_{q ≤ p} y q)`, as a continuous
linear map. -/
noncomputable def idealSumMap : (P → ℝ) →L[ℝ] (P → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y p => ∑ q, if q ≤ p then y q else 0
      map_add' := fun y z => by
        funext p
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      map_smul' := fun r y => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp }

open Classical in
theorem idealSumMap_apply (y : P → ℝ) (p : P) :
    idealSumMap y p = ∑ q, if q ≤ p then y q else 0 := rfl

/-- When the principal ideal of `p` is a chain, the inverse transfer map at `p`
is the ideal sum on nonnegative inputs. -/
theorem chainToOrder_eq_idealSumMap {p : P} (hchain : IsChain (· ≤ ·) (Set.Iic p))
    {y : P → ℝ} (hy : ∀ q, 0 ≤ y q) : chainToOrder y p = idealSumMap y p := by
  classical
  rw [idealSumMap_apply, ← Finset.sum_filter]
  apply le_antisymm
  · rw [chainToOrder_le_iff]
    refine ⟨Finset.sum_nonneg fun q _ => hy q, fun s hs => ?_⟩
    obtain ⟨-, hsp⟩ := mem_chainsBelow.1 hs
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by simpa using hsp q hq)
      (fun q _ _ => hy q)
  · apply sum_le_chainToOrder
    rw [mem_chainsBelow]
    refine ⟨?_, fun q hq => by simpa using hq⟩
    convert hchain using 1
    ext q
    simp

/-! ### Faces are transported when principal ideals are chains -/

/-- If every principal ideal is a chain, the transfer map sends each exposed
face of the order polytope to an exposed face of the chain polytope. The
functional on the chain side is the order-side functional composed with the
ideal-sum map. -/
theorem isExposed_image_orderToChain (hchain : ∀ p : P, IsChain (· ≤ ·) (Set.Iic p))
    {F : Set (P → ℝ)} (hF : IsExposed ℝ (orderPolytope P) F) :
    IsExposed ℝ (chainPolytope P) (orderToChain '' F) := by
  intro hne
  obtain ⟨l, hl⟩ := hF hne.of_image
  have key : ∀ y ∈ chainPolytope P, (l.comp idealSumMap) y = l (chainToOrder y) := by
    intro y hy
    rw [ContinuousLinearMap.comp_apply]
    congr 1
    funext p
    exact (chainToOrder_eq_idealSumMap (hchain p) hy.1).symm
  refine ⟨l.comp idealSumMap, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxF, rfl⟩
    rw [hl] at hxF
    obtain ⟨hxO, hmax⟩ := hxF
    have hyC := orderToChain_mem_chainPolytope hxO
    refine ⟨hyC, fun z hz => ?_⟩
    rw [key z hz, key (orderToChain x) hyC, chainToOrder_orderToChain hxO]
    exact hmax _ (chainToOrder_mem_orderPolytope hz)
  · rintro ⟨hyC, hmax⟩
    refine ⟨chainToOrder y, ?_, orderToChain_chainToOrder hyC⟩
    rw [hl]
    refine ⟨chainToOrder_mem_orderPolytope hyC, fun z hz => ?_⟩
    have hzC := orderToChain_mem_chainPolytope hz
    have h := hmax _ hzC
    rwa [key _ hzC, key y hyC, chainToOrder_orderToChain hz] at h

/-! ### The cap-face falsifier -/

open Classical in
/-- The unit vector at `a`. -/
noncomputable def unitVec (a : P) (q : P) : ℝ :=
  if q = a then 1 else 0

omit [PartialOrder P] [Fintype P] in
theorem sum_unitVec_of_mem {a : P} {s : Finset P} (h : a ∈ s) :
    ∑ q ∈ s, unitVec a q = 1 := by
  classical
  unfold unitVec
  simp [h]

omit [PartialOrder P] [Fintype P] in
theorem sum_unitVec_of_not_mem {a : P} {s : Finset P} (h : a ∉ s) :
    ∑ q ∈ s, unitVec a q = 0 := by
  classical
  unfold unitVec
  simp [h]

/-- The transfer map sends the indicator of the principal up-set of `a` to the
unit vector at `a`. -/
theorem orderToChain_upIndicator (a : P) : orderToChain (upIndicator a) = unitVec a := by
  funext p
  unfold unitVec
  by_cases hpa : p = a
  · rw [ite_eq_left hpa, hpa]
    unfold orderToChain
    rw [upIndicator_apply_of_le le_rfl, lowerMax_upIndicator_self]
    norm_num
  · rw [ite_eq_right hpa]
    by_cases hap : a ≤ p
    · exact orderToChain_upIndicator_eq_zero (lt_of_le_of_ne hap (Ne.symm hpa))
    · have hlow : lowerMax (upIndicator a) p = 0 :=
        le_antisymm ((lowerMax_le_iff _ _ _).2 ⟨le_rfl, fun q hq => by
          rw [upIndicator_apply_of_not_le (fun haq => hap (haq.trans hq.le))]⟩)
          (lowerMax_nonneg _ _)
      unfold orderToChain
      rw [upIndicator_apply_of_not_le hap, hlow]
      norm_num

/-- The cap face at `c`: the points of the order polytope that maximize the
coordinate `x c`. -/
def capFace (c : P) : Set (P → ℝ) :=
  {x ∈ orderPolytope P | ∀ z ∈ orderPolytope P, z c ≤ x c}

omit [Fintype P] in
theorem mem_capFace_iff {c : P} {x : P → ℝ} :
    x ∈ capFace c ↔ x ∈ orderPolytope P ∧ x c = 1 := by
  constructor
  · rintro ⟨hx, hmax⟩
    have h := hmax _ (upIndicator_mem_orderPolytope c)
    rw [upIndicator_apply_of_le le_rfl] at h
    exact ⟨hx, le_antisymm (hx.1 c).2 h⟩
  · rintro ⟨hx, h1⟩
    exact ⟨hx, fun z hz => by rw [h1]; exact (hz.1 c).2⟩

omit [Fintype P] in
/-- The cap face is an exposed face of the order polytope. -/
theorem isExposed_capFace (c : P) : IsExposed ℝ (orderPolytope P) (capFace c) := fun _ =>
  ⟨ContinuousLinearMap.proj c, by
    ext x
    simp [capFace, ContinuousLinearMap.proj_apply]⟩

/-- **Falsifier.** Let `a` and `b` be incomparable and both below `c`. The
transfer map sends the cap face `x c = 1` to a set that contains the unit
vectors at `a` and at `b` but not their midpoint, so the image is not convex
and in particular is not a face of the chain polytope. -/
theorem not_convex_image_capFace {a b c : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hac : a < c) (hbc : b < c) : ¬ Convex ℝ (orderToChain '' capFace c) := by
  intro hconv
  have hA : unitVec a ∈ orderToChain '' capFace c :=
    ⟨upIndicator a, mem_capFace_iff.2 ⟨upIndicator_mem_orderPolytope a,
      upIndicator_apply_of_le hac.le⟩, orderToChain_upIndicator a⟩
  have hB : unitVec b ∈ orderToChain '' capFace c :=
    ⟨upIndicator b, mem_capFace_iff.2 ⟨upIndicator_mem_orderPolytope b,
      upIndicator_apply_of_le hbc.le⟩, orderToChain_upIndicator b⟩
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨x, hx, hxm⟩ := hconv hA hB hh hh (by norm_num)
  obtain ⟨hxO, hxc⟩ := mem_capFace_iff.1 hx
  have hx' : chainToOrder ((1 / 2 : ℝ) • unitVec a + (1 / 2 : ℝ) • unitVec b) = x := by
    rw [← hxm, chainToOrder_orderToChain hxO]
  have hle : x c ≤ 1 / 2 := by
    rw [← hx', chainToOrder_le_iff]
    refine ⟨hh, fun s hs => ?_⟩
    obtain ⟨hsc, -⟩ := mem_chainsBelow.1 hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    by_cases has : a ∈ s
    · by_cases hbs : b ∈ s
      · have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
        exact ((hsc (Finset.mem_coe.2 has) (Finset.mem_coe.2 hbs) hne).elim hab hba).elim
      · rw [sum_unitVec_of_mem has, sum_unitVec_of_not_mem hbs]
        norm_num
    · rw [sum_unitVec_of_not_mem has]
      by_cases hbs : b ∈ s
      · rw [sum_unitVec_of_mem hbs]
        norm_num
      · rw [sum_unitVec_of_not_mem hbs]
        norm_num
  linarith

/-! ### The sharp criterion -/

/-- **Sharp cap-face criterion.** Stanley's transfer map sends every exposed
face of the order polytope to an exposed face of the chain polytope if and only
if every principal ideal is a chain. -/
theorem isExposed_image_orderToChain_iff :
    (∀ F, IsExposed ℝ (orderPolytope P) F →
        IsExposed ℝ (chainPolytope P) (orderToChain '' F)) ↔
      ∀ p : P, IsChain (· ≤ ·) (Set.Iic p) := by
  refine ⟨fun h c => ?_, fun hchain F hF => isExposed_image_orderToChain hchain hF⟩
  by_contra hc
  have hpair : ∃ a ∈ Set.Iic c, ∃ b ∈ Set.Iic c, a ≠ b ∧ ¬ a ≤ b ∧ ¬ b ≤ a := by
    by_contra h'
    apply hc
    intro a ha b hb hne
    by_contra hn
    exact h' ⟨a, ha, b, hb, hne, not_or.1 hn⟩
  obtain ⟨a, ha, b, hb, -, hab, hba⟩ := hpair
  have hac : a < c := lt_of_le_of_ne ha fun h => hba (by rw [h]; exact hb)
  have hbc : b < c := lt_of_le_of_ne hb fun h => hab (by rw [h]; exact ha)
  exact not_convex_image_capFace hab hba hac hbc
    ((h _ (isExposed_capFace c)).convex convex_chainPolytope)

/-! ### Affinity on the order polytope -/

/-- When every principal ideal is a chain, the transfer map is affine on the
order polytope. -/
theorem orderToChain_convexCombination (hchain : ∀ p : P, IsChain (· ≤ ·) (Set.Iic p))
    {x z : P → ℝ} (hx : x ∈ orderPolytope P) (hz : z ∈ orderPolytope P) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    orderToChain (a • x + b • z) = a • orderToChain x + b • orderToChain z := by
  have hxC := orderToChain_mem_chainPolytope hx
  have hzC := orderToChain_mem_chainPolytope hz
  have hu : a • orderToChain x + b • orderToChain z ∈ chainPolytope P :=
    convex_chainPolytope hxC hzC ha hb hab
  have hxz : a • x + b • z = chainToOrder (a • orderToChain x + b • orderToChain z) := by
    funext p
    rw [chainToOrder_eq_idealSumMap (hchain p) hu.1, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← chainToOrder_eq_idealSumMap (hchain p) hxC.1,
      ← chainToOrder_eq_idealSumMap (hchain p) hzC.1,
      chainToOrder_orderToChain hx, chainToOrder_orderToChain hz]
  rw [hxz, orderToChain_chainToOrder hu]

end MathEconLib.Order
