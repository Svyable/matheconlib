/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Firm.PriceSupport
public import MathEconLib.GameTheory.Approachability.Cone
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Conditioning of normalized supporting prices

A Hilbert-space quantitative companion to Victor H. Aguiar's general common-price
criterion (MEL #373, exact head b03cd53ac9df3feaefe15ba6621286781b9ff4fb).
It uses the existing Blackwell cone projection-polar result, rather than reproving
the projection argument. The norm measures stability relative to the given
Hilbert geometry and normalization; it is not invariant under arbitrary changes
of commodity units. Nothing here restricts the general locally convex theorem.
-/

@[expose] public noncomputable section

namespace MathEconLib

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The exact minimum operator norm of a normalized polar price on a closed convex
cone. The attaining price is the projection residual divided by its squared norm. -/
theorem exists_minimum_norm_normalized_polar (C : ProperCone ℝ E) {u : E}
    (hu : u ∉ C) :
    ∃ q : E →L[ℝ] ℝ, q u = 1 ∧ (∀ c ∈ C, q c ≤ 0) ∧
      ‖q‖ = (Metric.infDist u (C : Set E))⁻¹ ∧
      ∀ p : E →L[ℝ] ℝ, p u = 1 → (∀ c ∈ C, p c ≤ 0) → ‖q‖ ≤ ‖p‖ := by
  obtain ⟨v, hv, hp⟩ := exists_norm_eq_iInf_of_complete_convex C.nonempty
    C.isClosed.isComplete C.convex u
  let r := u - v
  have hrne : r ≠ 0 := by
    intro h
    have huv : u = v := sub_eq_zero.mp h
    exact hu (huv.symm ▸ hv)
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hrne
  have hz : (0 : E) ∈ C := C.toSubmodule.zero_mem
  obtain ⟨horth, hpolar⟩ :=
    GameTheory.Approachability.cone_projection_polar C.convex hz
      (fun a ha c hc ↦ C.smul_mem hc ha) hv hp
  have horth' : inner ℝ r v = 0 := horth
  have hpolar' : ∀ c ∈ C, inner ℝ r c ≤ 0 := hpolar
  have hdist : Metric.infDist u (C : Set E) = ‖r‖ := by
    rw [Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
    exact hp.symm
  have hinneru : inner ℝ r u = ‖r‖ ^ 2 := by
    calc
      _ = inner ℝ r (r + v) := by rw [show r + v = u by simp [r]]
      _ = _ := by rw [inner_add_right, horth', add_zero, real_inner_self_eq_norm_sq]
  let q : E →L[ℝ] ℝ := (‖r‖ ^ 2)⁻¹ • innerSL ℝ r
  have hqeval (x : E) : q x = (‖r‖ ^ 2)⁻¹ * inner ℝ r x := by
    simp [q, innerSL_apply_apply]
  have hnorm : ‖q‖ = ‖r‖⁻¹ := by
    rw [show q = (‖r‖ ^ 2)⁻¹ • innerSL ℝ r from rfl,
      norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
    field_simp [hrpos.ne']
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [hqeval, hinneru]
    exact inv_mul_cancel₀ (pow_ne_zero _ hrpos.ne')
  · intro c hc
    rw [hqeval]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hpolar' c hc)
  · rw [hdist, hnorm]
  · intro p hpu hpc
    have hpr : 1 ≤ p r := by
      change 1 ≤ p (u - v)
      rw [map_sub, hpu]
      linarith [hpc v hv]
    have hbound := p.le_opNorm r
    rw [Real.norm_of_nonneg (zero_le_one.trans hpr)] at hbound
    rw [hnorm, ← one_div]
    exact (div_le_iff₀ hrpos).2 (hpr.trans hbound)

/-- Quantitative version of the normalized deviation-price criterion in the
Hilbert case, requiring no convexity of the original set of deviations. -/
theorem exists_minimum_norm_normalized_support {Δ : Set E} {u : E}
    (hu : u ∉ (PointedCone.hull ℝ Δ).closure) :
    ∃ q : E →L[ℝ] ℝ, q u = 1 ∧ (∀ d ∈ Δ, q d ≤ 0) ∧
      ‖q‖ = (Metric.infDist u ((PointedCone.hull ℝ Δ).closure : Set E))⁻¹ ∧
      ∀ p : E →L[ℝ] ℝ, p u = 1 → (∀ d ∈ Δ, p d ≤ 0) → ‖q‖ ≤ ‖p‖ := by
  let C : ProperCone ℝ E := ⟨(PointedCone.hull ℝ Δ).closure, isClosed_closure⟩
  obtain ⟨q, hqu, hqC, hnorm, hmin⟩ := exists_minimum_norm_normalized_polar C hu
  refine ⟨q, hqu, ?_, hnorm, ?_⟩
  · intro d hd
    exact hqC d (subset_closure (PointedCone.subset_hull hd))
  · intro p hpu hp
    apply hmin p hpu
    intro c hc
    let H := (ProperCone.positive ℝ ℝ).comap (-p)
    have hcone : PointedCone.hull ℝ Δ ≤ H.toPointedCone :=
      Submodule.span_le.mpr fun d hd ↦ by
        change d ∈ H
        simpa [H, ProperCone.mem_comap] using hp d hd
    have hcH : c ∈ H := closure_minimal hcone H.isClosed' hc
    simpa [H, ProperCone.mem_comap] using hcH

namespace Firm

/-- The least-sensitive common normalized price supporting every firm's proposed
net output, relative to the Hilbert norm on commodities. -/
theorem exists_minimum_norm_common_price {I : Type*}
    (Y : I → Set E) (y : I → E) (hy : ∀ i, y i ∈ Y i) (u : E)
    (hu : u ∉ (PointedCone.hull ℝ (feasibleDeviations Y y)).closure) :
    ∃ q : E →L[ℝ] ℝ, q u = 1 ∧
      (∀ i, y i ∈ profitMaximizers q.toLinearMap (Y i)) ∧
      ‖q‖ = (Metric.infDist u
        ((PointedCone.hull ℝ (feasibleDeviations Y y)).closure : Set E))⁻¹ ∧
      ∀ p : E →L[ℝ] ℝ, p u = 1 →
        (∀ i, y i ∈ profitMaximizers p.toLinearMap (Y i)) → ‖q‖ ≤ ‖p‖ := by
  obtain ⟨q, hqu, hq, hnorm, hmin⟩ := exists_minimum_norm_normalized_support hu
  refine ⟨q, hqu, ?_, hnorm, ?_⟩
  · intro i
    refine mem_profitMaximizers_iff.2 ⟨hy i, fun z hz ↦ ?_⟩
    have h := hq (z - y i) ⟨i, z, hz, rfl⟩
    rwa [map_sub, sub_nonpos] at h
  · intro p hpu hp
    apply hmin p hpu
    rintro _ ⟨i, z, hz, rfl⟩
    rw [map_sub, sub_nonpos]
    exact (mem_profitMaximizers_iff.1 (hp i)).2 hz

end Firm

namespace PriceConditioningExample

/-- A single nonnegative commodity direction, with negative numeraire, has
exactly distance three to its feasible-deviation cone. -/
theorem positive_cone_distance :
    Metric.infDist (-3 : ℝ) (ProperCone.positive ℝ ℝ : Set ℝ) = 3 := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem
      (show (0 : ℝ) ∈ ProperCone.positive ℝ ℝ by simp) (x := (-3 : ℝ))
    simpa [Real.dist_eq] using h
  · apply (Metric.le_infDist (ProperCone.positive ℝ ℝ).nonempty).2
    intro x hx
    have hx0 : 0 ≤ x := ProperCone.mem_positive.mp hx
    rw [Real.dist_eq, abs_of_nonpos (by linarith : (-3 : ℝ) - x ≤ 0)]
    linarith

/-- Sharp normalized-price norm of one third in this one-dimensional market. -/
theorem positive_cone_price :
    ∃ q : ℝ →L[ℝ] ℝ, q (-3) = 1 ∧
      (∀ x ≥ 0, q x ≤ 0) ∧ ‖q‖ = 1 / 3 ∧
      ∀ p : ℝ →L[ℝ] ℝ, p (-3) = 1 → (∀ x ≥ 0, p x ≤ 0) → ‖q‖ ≤ ‖p‖ := by
  obtain ⟨q, hq, hpolar, hnorm, hmin⟩ :=
    exists_minimum_norm_normalized_polar (ProperCone.positive ℝ ℝ)
      (u := (-3 : ℝ)) (by norm_num)
  refine ⟨q, hq, fun x hx ↦ hpolar x (ProperCone.mem_positive.mpr hx), ?_, ?_⟩
  · rw [positive_cone_distance] at hnorm
    exact hnorm.trans (one_div (3 : ℝ)).symm
  · intro p hpu hp
    exact hmin p hpu (fun x hx ↦ hp x (ProperCone.mem_positive.mp hx))

end PriceConditioningExample
end MathEconLib
