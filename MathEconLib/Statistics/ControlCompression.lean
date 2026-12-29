/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LinearRegression
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Choose

/-!
# Compressing redundant regression controls

Replacing controls by another design with the same range preserves the set of fitted vectors,
the residual maker and the full projected target coefficient set. It need not preserve the
nuisance coefficient vectors, which can have different types or nontrivial kernels.

A finite control family has a rank-sized independent subfamily of original columns. The
selection is existential rather than an algorithm or a numerical rank test.

Source reconnaissance: the anonymous Apache-2.0 constantterm/gln project, pin
9924a353b78b2920c20fdf585ae0e302d6206451, Rank/Basic.lean (blob
327feaff932a9bcfce74aa0c50177af50c0389b2) and Rank/Factorisation.lean (blob
78437c086af695668f915d108c6f9e42f5a3e9a0), motivated using column-space reduction.
No donor proof is copied: the column selection uses Mathlib's existing
`Submodule.exists_fun_fin_finrank_span_eq` at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The regression lemmas use the existing MEL rank-free API (#1466). They are independent
of the proposed panel and matrix clients #1748, #1870 and #1916.
-/

@[expose] public section

namespace MathEconLib.Statistics.LinearRegression

open Submodule
open scoped InnerProductSpace

variable {A B D E : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equal design ranges preserve all least-squares fitted vectors, even when coefficient types
or nuisance dimensions differ. No projection or existence hypothesis is needed. -/
theorem image_fitted_eq_of_range_eq (C : A →ₗ[ℝ] E) (Q : D →ₗ[ℝ] E)
    (h : C.range = Q.range) (y : E) :
    C '' leastSquaresCoeffs C y = Q '' leastSquaresCoeffs Q y := by
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hm : C a ∈ Q.range := h ▸ C.mem_range_self a
    obtain ⟨q, hq⟩ := hm
    refine ⟨q, ?_, hq⟩
    change y - Q q ∈ Q.rangeᗮ
    rw [hq, ← h]
    exact ha
  · rintro ⟨q, hq, rfl⟩
    have hm : Q q ∈ C.range := h.symm ▸ Q.mem_range_self q
    obtain ⟨a, ha⟩ := hm
    refine ⟨a, ?_, ha⟩
    change y - C a ∈ C.rangeᗮ
    rw [ha, h]
    exact hq

/-- Discarding redundant controls leaves the orthogonal residual maker unchanged. -/
theorem residualMaker_eq_of_range_eq (C : A →ₗ[ℝ] E) (Q : D →ₗ[ℝ] E)
    [C.rangeᗮ.HasOrthogonalProjection] [Q.rangeᗮ.HasOrthogonalProjection]
    (h : C.range = Q.range) :
    residualMaker C = residualMaker Q := by
  ext y
  unfold residualMaker
  apply eq_starProjection_of_mem_orthogonal
  · rw [h]
    exact starProjection_apply_mem _ _
  · rw [h]
    exact sub_starProjection_mem_orthogonal _

/-- Replacing controls by an equal-range design preserves the complete joint target
coefficient set, including unidentified target directions. -/
theorem image_snd_leastSquaresCoeffs_eq_of_control_range_eq
    (C : A →ₗ[ℝ] E) (Q : D →ₗ[ℝ] E) (X : B →ₗ[ℝ] E)
    [C.range.HasOrthogonalProjection] [Q.range.HasOrthogonalProjection]
    (h : C.range = Q.range) (y : E) :
    Prod.snd '' leastSquaresCoeffs (C.coprod X) y =
      Prod.snd '' leastSquaresCoeffs (Q.coprod X) y := by
  rw [image_snd_leastSquaresCoeffs C X y, image_snd_leastSquaresCoeffs Q X y,
    residualMaker_eq_of_range_eq C Q h]

/-- The same control span selects independent original columns, indexed by its exact rank.
Consequently the compressed design is injective and retains the original range.
This is an application of the existing Mathlib basis-selection theorem. -/
theorem exists_rankSized_controls {ι : Type*} [Fintype ι] [Module.Finite ℝ E]
    (c : ι → E) :
    ∃ pick : Fin (Module.finrank ℝ (span ℝ (Set.range c))) → ι,
      Function.Injective pick ∧
      Function.Injective (Fintype.linearCombination ℝ (c ∘ pick)) ∧
      (Fintype.linearCombination ℝ (c ∘ pick)).range =
        (Fintype.linearCombination ℝ c).range := by
  classical
  obtain ⟨f, hf, hspan, hind⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range c)
  choose pick hpick using hf
  have heq : c ∘ pick = f := funext hpick
  refine ⟨pick, ?_, ?_, ?_⟩
  · intro i j hij
    apply hind.injective
    rw [← hpick i, ← hpick j, hij]
  · rw [heq]
    exact hind.fintypeLinearCombination_injective
  · rw [heq, Fintype.range_linearCombination, Fintype.range_linearCombination, hspan]

end MathEconLib.Statistics.LinearRegression
