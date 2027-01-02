/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.HellyCertificate

/-!
# Rank-sized certificates for box sensitivity

The finite-dimensional space is the range of the observation map, not the
space of coefficients or the ambient number of moments. The scalar target
is supplied as a linear functional on this range. This does not establish
factorization for an arbitrary target; see Tetsuya Kaji's separate #1747
for the relevant identification hypotheses and dual formulas.

One box coordinate is one convex slab, hence counts once (even if the
lower and upper values coincide). This adapter does not claim a small
joint identified set or import the still-pending #1747.
-/

@[expose] public section

namespace MathEconLib.Identification

open Set MathEconLib.ConvexCertificate

variable {ι X : Type*} [AddCommGroup X] [Module ℝ X]

/-- One observation coordinate as a linear map on the range. -/
def rangeCoordinate (A : X →ₗ[ℝ] (ι → ℝ)) (i : ι) :
    LinearMap.range A →ₗ[ℝ] ℝ where
  toFun y := y.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Intersection of supplied moment slabs inside the actual observation
range. Singleton intervals are permitted. -/
def rangeBox (A : X →ₗ[ℝ] (ι → ℝ)) (lo hi : ι → ℝ) (s : Finset ι) :
    Set (LinearMap.range A) :=
  ⋂ i ∈ s, (rangeCoordinate A i) ⁻¹' Icc (lo i) (hi i)

variable (A : X →ₗ[ℝ] (ι → ℝ)) [FiniteDimensional ℝ (LinearMap.range A)]

/-- If no range point satisfies the box constraints, at most rank plus
one moment slabs certify infeasibility. -/
theorem rangeBox_infeasible_certificate (lo hi : ι → ℝ) (s : Finset ι)
    (h : ¬ (rangeBox A lo hi s).Nonempty) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ (LinearMap.range A) + 1 ∧
      ¬ (rangeBox A lo hi t).Nonempty := by
  exact infeasible_certificate (F := fun i => (rangeCoordinate A i) ⁻¹' Icc (lo i) (hi i))
    (s := s) (fun i _ => (convex_Icc (𝕜 := ℝ) (lo i) (hi i)).linear_preimage
      (rangeCoordinate A i)) h

/-- A finite upper bound on a represented scalar target has a certificate
using at most rank many supplied moment slabs. -/
theorem rangeBox_upper_certificate (lo hi : ι → ℝ) (s : Finset ι)
    (L : LinearMap.range A →ₗ[ℝ] ℝ) (u : ℝ)
    (hfeas : (rangeBox A lo hi s).Nonempty)
    (hu : ∀ y ∈ rangeBox A lo hi s, L y ≤ u) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ (LinearMap.range A) ∧
      ∀ y ∈ rangeBox A lo hi t, L y ≤ u := by
  exact upper_bound_certificate (F := fun i => (rangeCoordinate A i) ⁻¹' Icc (lo i) (hi i))
    (s := s) (fun i _ => (convex_Icc (𝕜 := ℝ) (lo i) (hi i)).linear_preimage
      (rangeCoordinate A i)) L u hfeas hu

/-- Both attained endpoints of one scalar range target can be certified
together using at most twice the observation-map rank. -/
theorem rangeBox_attained_endpoints_certificate (lo hi : ι → ℝ) (s : Finset ι)
    (L : LinearMap.range A →ₗ[ℝ] ℝ) (ymin ymax : LinearMap.range A)
    (hmin : ymin ∈ rangeBox A lo hi s) (hmax : ymax ∈ rangeBox A lo hi s)
    (hb : ∀ y ∈ rangeBox A lo hi s, L ymin ≤ L y ∧ L y ≤ L ymax) :
    ∃ t ⊆ s, t.card ≤ 2 * Module.finrank ℝ (LinearMap.range A) ∧
      ymin ∈ rangeBox A lo hi t ∧ ymax ∈ rangeBox A lo hi t ∧
      ∀ y ∈ rangeBox A lo hi t, L ymin ≤ L y ∧ L y ≤ L ymax := by
  exact attained_endpoints_certificate (F := fun i => (rangeCoordinate A i) ⁻¹' Icc (lo i) (hi i))
    (s := s) (fun i _ => (convex_Icc (𝕜 := ℝ) (lo i) (hi i)).linear_preimage
      (rangeCoordinate A i)) L ymin ymax hmin hmax hb

end MathEconLib.Identification
