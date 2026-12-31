/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.LinearCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Sharp partial identification of a scalar linear functional

For a finite state space, a linear observation map `M`, and a scalar linear
functional `L`, the identified set of `L` at a feasible observation is a closed
interval whose endpoints are attained by feasible laws. The feasible set is a
closed convex subset of the finite-dimensional simplex, hence compact, and the
continuous image of a compact convex set in `ℝ` is a compact convex set, hence a
closed interval with attained endpoints. The attaining laws are the sharpness
certificates: no smaller interval contains every compatible value, and both
endpoints are realized by actual laws.

This is the partial-identification companion of the point-identification
criteria of `MathEconLib.Econometrics.Identification.LinearCompletion`
(#2035, by Sven Hardy Benson and Tetsuya Kaji, whose `FinDist` carrier and
idiom this file uses unchanged). The singleton collapse below agrees with that
file's criterion: the interval degenerates exactly under point identification.
The one-model precedent on `main` is `BinaryInstrumentData.identifiedSlopes_eq_Icc`
in `MathEconLibExamples/Econometrics/BoundedExclusion.lean`, where the identified
set of a slope under bounded exclusion is a closed interval around the Wald ratio.
-/

public section

open scoped BigOperators

namespace MathEconLib.Identification

open Probability

variable {α Y : Type*} [Fintype α] [AddCommGroup Y] [Module ℝ Y]

/-- The solution set of `M x = y` in the ambient function space is closed: once a
solution exists it is a translate of the kernel, and every subspace of a
finite-dimensional space is closed. No topology on the codomain `Y` is used. -/
private theorem isClosed_preimage_singleton (M : (α → ℝ) →ₗ[ℝ] Y) (y : Y)
    (p₀ : FinDist α) (hp₀ : M p₀.pmf = y) :
    IsClosed (M ⁻¹' {y}) := by
  have hker : IsClosed (M.ker : Set (α → ℝ)) := M.ker.isClosed_of_finiteDimensional
  have hset : M ⁻¹' {y} = (fun v => p₀.pmf + v) '' (M.ker : Set (α → ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨x - p₀.pmf, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hx, hp₀, sub_self]
    · rintro ⟨v, hv, rfl⟩
      rw [map_add, LinearMap.mem_ker.mp hv, add_zero, hp₀]
  have htrans : (fun v => p₀.pmf + v) '' (M.ker : Set (α → ℝ))
      = (fun x => x - p₀.pmf) ⁻¹' (M.ker : Set (α → ℝ)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [add_sub_cancel_left]
    · intro hx
      exact ⟨x - p₀.pmf, hx, add_sub_cancel _ _⟩
  rw [hset, htrans]
  exact hker.preimage (continuous_id.sub continuous_const)

/-- The feasible set of laws compatible with the observation is compact: it is a
closed subset of the compact simplex `FinDist α`. -/
private theorem isCompact_feasibleSet (M : (α → ℝ) →ₗ[ℝ] Y) (y : Y)
    (hne : ∃ p : FinDist α, M p.pmf = y) :
    IsCompact {q : FinDist α | M q.pmf = y} := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hclosed : IsClosed {q : FinDist α | M q.pmf = y} := by
    have h : {q : FinDist α | M q.pmf = y}
        = (fun q : FinDist α => q.pmf) ⁻¹' (M ⁻¹' {y}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [h]
    exact (isClosed_preimage_singleton M y p₀ hp₀).preimage continuous_subtype_val
  exact hclosed.isCompact

/-- Evaluation of a linear functional on laws is continuous. -/
private theorem continuous_finDist_apply (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    Continuous (fun q : FinDist α => L q.pmf) :=
  (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val

/-- The identified set is convex: a convex combination of two compatible laws is
compatible, and the functional respects the combination. -/
private theorem convex_identifiedSet_finDist (M : (α → ℝ) →ₗ[ℝ] Y)
    (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y) :
    Convex ℝ ((fun q : FinDist α => L q.pmf) '' {q : FinDist α | M q.pmf = y}) := by
  rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ a b ha hb hab
  have hq₁' : M q₁.pmf = y := hq₁
  have hq₂' : M q₂.pmf = y := hq₂
  let q : FinDist α := ⟨a • q₁.pmf + b • q₂.pmf, by
    intro i
    change 0 ≤ a * q₁.pmf i + b * q₂.pmf i
    exact add_nonneg (mul_nonneg ha (q₁.nonneg i)) (mul_nonneg hb (q₂.nonneg i)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, q₁.sum_one, ← Finset.mul_sum,
      q₂.sum_one, mul_one, mul_one]
    exact hab⟩
  have hq : M q.pmf = y := by
    change M (a • q₁.pmf + b • q₂.pmf) = y
    rw [map_add, map_smul, map_smul, hq₁', hq₂', ← add_smul, hab, one_smul]
  refine ⟨q, hq, ?_⟩
  change L (a • q₁.pmf + b • q₂.pmf) = a • L q₁.pmf + b • L q₂.pmf
  rw [map_add, map_smul, map_smul]

/-- **Sharp partial identification.** At a feasible observation, the identified set
of a scalar linear functional of a finite law is exactly the closed interval
between two values attained by feasible laws. The attaining laws are the
certificates: the interval cannot be narrowed, and neither endpoint is a mere
supremum or infimum. -/
theorem identifiedSet_finDist_linear_eq_Icc
    (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y)
    (hne : ∃ p : FinDist α, M p.pmf = y) :
    ∃ a b : ℝ, ∃ pMinus pPlus : FinDist α,
      M pMinus.pmf = y ∧ M pPlus.pmf = y ∧ L pMinus.pmf = a ∧ L pPlus.pmf = b ∧
        identifiedSet Set.univ (fun q : FinDist α => M q.pmf) (fun q => L q.pmf) y
          = Set.Icc a b := by
  have hFcompact : IsCompact {q : FinDist α | M q.pmf = y} :=
    isCompact_feasibleSet M y hne
  have hTcompact : IsCompact ((fun q : FinDist α => L q.pmf)
      '' {q : FinDist α | M q.pmf = y}) :=
    hFcompact.image (continuous_finDist_apply L)
  obtain ⟨p₀, hp₀⟩ := hne
  have hTne : ((fun q : FinDist α => L q.pmf)
      '' {q : FinDist α | M q.pmf = y}).Nonempty := ⟨L p₀.pmf, p₀, hp₀, rfl⟩
  have hTconvex : Convex ℝ ((fun q : FinDist α => L q.pmf)
      '' {q : FinDist α | M q.pmf = y}) := convex_identifiedSet_finDist M L y
  obtain ⟨a, haLeast⟩ := hTcompact.exists_isLeast hTne
  obtain ⟨b, hbGreatest⟩ := hTcompact.exists_isGreatest hTne
  obtain ⟨pMinus, hpMinus, hpMinusVal⟩ := haLeast.1
  obtain ⟨pPlus, hpPlus, hpPlusVal⟩ := hbGreatest.1
  have hab : a ≤ b := haLeast.2 hbGreatest.1
  have hTIcc : (fun q : FinDist α => L q.pmf) '' {q : FinDist α | M q.pmf = y}
      = Set.Icc a b := by
    apply Set.Subset.antisymm
    · intro t ht
      exact Set.mem_Icc.mpr ⟨haLeast.2 ht, hbGreatest.2 ht⟩
    · intro t ht
      have hseg : t ∈ segment ℝ a b := by rwa [segment_eq_Icc hab]
      exact hTconvex.segment_subset haLeast.1 hbGreatest.1 hseg
  have hbridge : identifiedSet Set.univ (fun q : FinDist α => M q.pmf)
      (fun q : FinDist α => L q.pmf) y
      = (fun q : FinDist α => L q.pmf) '' {q : FinDist α | M q.pmf = y} := by
    ext t
    simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq]
  exact ⟨a, b, pMinus, pPlus, hpMinus, hpPlus, hpMinusVal, hpPlusVal,
    hbridge.trans hTIcc⟩

/-- **Singleton collapse.** The interval of `identifiedSet_finDist_linear_eq_Icc`
degenerates to a single point exactly when the functional is point identified,
in the sense of the criteria of `LinearCompletion.lean`. -/
theorem identifiedSet_finDist_linear_Icc_endpoints_eq_iff
    (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y) {a b : ℝ}
    (hIcc : identifiedSet Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y = Set.Icc a b) :
    a = b ↔ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y := by
  constructor
  · intro hab
    refine ⟨a, ?_⟩
    rw [hIcc, hab]
    exact Set.Icc_self _
  · rintro ⟨t, ht⟩
    have h : Set.Icc a b = {t} := hIcc.symm.trans ht
    have htIcc : t ∈ Set.Icc a b := by
      rw [h]
      exact Set.mem_singleton t
    have hab : a ≤ b := (Set.mem_Icc.mp htIcc).1.trans (Set.mem_Icc.mp htIcc).2
    have ha : a ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨le_refl a, hab⟩
    have hb : b ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hab, le_refl b⟩
    rw [h] at ha hb
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

end MathEconLib.Identification
