/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.ControlCompression
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Duplicate-control compression

Two identical columns (1, 0, 0) have a single independent column. The original nuisance
coefficients (1, 0) and (0, 1) fit exactly the same vector. A one-column control model
has the same residual maker and target coefficient set for every target design and outcome.
The fixture is separate from #1870's Gram-inverse example and uses no open PR dependency.
-/

@[expose] public noncomputable section

namespace MathEconLib.Statistics.LinearRegression.ControlCompressionExample

open Submodule
open scoped InnerProductSpace

/-- The two equal control columns. -/
def columns : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ EuclideanSpace.single 0 1

/-- Original redundant two-column design. -/
def original : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Fintype.linearCombination ℝ columns

/-- Compressed one-column design, using the first original column. -/
def compressed : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toSpanSingleton ℝ _ (columns 0)

/-- The original fit depends on the sum of the nuisance coefficients. -/
theorem original_apply (a : Fin 2 → ℝ) :
    original a = (a 0 + a 1) • columns 0 := by
  simp [original, Fintype.linearCombination_apply, Fin.sum_univ_two, columns, add_smul]

/-- Removing the second identical column leaves the control range unchanged. -/
theorem ranges_eq : original.range = compressed.range := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a 0 + a 1, (original_apply a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨![a, 0], ?_⟩
    simp [original_apply, compressed]

/-- Original nuisance coefficients are not identified; the compressed design is injective. -/
theorem duplicate_not_injective : ¬ Function.Injective original := by
  intro h
  have he : original ![1, 0] = original ![0, 1] := by simp [original_apply]
  have hz := congrFun (h he) 0
  norm_num at hz

/-- The compressed control has no nuisance coefficient redundancy. -/
theorem compressed_injective : Function.Injective compressed := by
  intro a b h
  have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simpa [compressed, columns] using he

/-- All target coefficients are preserved, not merely one chosen least-squares solution. -/
theorem target_set_eq {B : Type*} [AddCommGroup B] [Module ℝ B]
    (X : B →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    Prod.snd '' leastSquaresCoeffs (original.coprod X) y =
      Prod.snd '' leastSquaresCoeffs (compressed.coprod X) y :=
  image_snd_leastSquaresCoeffs_eq_of_control_range_eq original compressed X ranges_eq y

/-- Both control designs also agree on every fitted least-squares vector. -/
theorem fitted_set_eq (y : EuclideanSpace ℝ (Fin 3)) :
    original '' leastSquaresCoeffs original y = compressed '' leastSquaresCoeffs compressed y :=
  image_fitted_eq_of_range_eq original compressed ranges_eq y

/-- The same residual-maker operator applies to all outcomes or target columns. -/
theorem residual_eq :
    residualMaker original = residualMaker compressed :=
  residualMaker_eq_of_range_eq original compressed ranges_eq

/-- A non-control target column. -/
def target : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 1 1)

/-- Outcome with control component 3, target component 7 and unexplained component 2. -/
def outcome : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 7, 2]

private theorem compressed_solution :
    IsLeastSquaresCoeff (compressed.coprod target) outcome (3, 7) := by
  have hres : outcome - (compressed.coprod target) (3, 7) = EuclideanSpace.single 2 2 := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> norm_num [outcome, compressed, columns, target, LinearMap.coprod_apply]
  change outcome - (compressed.coprod target) (3, 7) ∈ (compressed.coprod target).rangeᗮ
  rw [hres, mem_orthogonal']
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp [compressed, columns, target, LinearMap.coprod_apply, EuclideanSpace.inner_single_left]

/-- In the worked data, both regressions identify exactly target coefficient seven. -/
theorem worked_target_set :
    Prod.snd '' leastSquaresCoeffs (original.coprod target) outcome = {7} := by
  rw [target_set_eq]
  ext b
  constructor
  · rintro ⟨⟨a, b'⟩, hb, rfl⟩
    have hfit := fitted_eq_of_isLeastSquaresCoeff hb compressed_solution
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hfit
    simpa [compressed, columns, target, LinearMap.coprod_apply] using hcoord
  · intro hb
    have he : b = 7 := by simpa using hb
    subst b
    exact ⟨(3, 7), compressed_solution, rfl⟩

end MathEconLib.Statistics.LinearRegression.ControlCompressionExample
