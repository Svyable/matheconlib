import MathEconLib.Probability.FinDist.Basic
import TauCeti.Analysis.Convex.SchauderFixedPoint
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! Scratch downstream experiment; not a proposed production API or approved port. -/

open MathEconLib.Probability Set Function
open scoped BigOperators

namespace TauCetiPilot

variable {S : Type*} [Fintype S]

-- Extend the existing finite mixture coordinate formula to the ambient vector space.
private def transitionLinear (P : S → FinDist S) (x : S → ℝ) : S → ℝ :=
  fun j => ∑ i, x i * (P i).pmf j

private theorem transitionLinear_continuous (P : S → FinDist S) :
    Continuous (transitionLinear P) := by
  apply continuous_pi
  intro j
  unfold transitionLinear
  exact continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul continuous_const)

private theorem transitionLinear_mapsTo (P : S → FinDist S) :
    MapsTo (transitionLinear P) (stdSimplex ℝ S) (stdSimplex ℝ S) := by
  intro x hx
  let μ : FinDist S := ⟨x, hx⟩
  have h : transitionLinear P x = (FinDist.finMixture μ P).pmf := by
    funext j
    exact (FinDist.finMixture_pmf μ P j).symm
  rw [h]
  exact (FinDist.finMixture μ P).property

variable [Nonempty S]

/-- Arbitrary finite stochastic rows have a stationary law; no positivity assumption. -/
theorem exists_stationary (P : S → FinDist S) :
    ∃ μ : FinDist S, FinDist.finMixture μ P = μ := by
  classical
  let C := stdSimplex ℝ S
  have hC : IsCompact C := isCompact_stdSimplex ℝ S
  have hconv : Convex ℝ C := convex_stdSimplex ℝ S
  have hne : C.Nonempty := ⟨(FinDist.uniform : FinDist S).pmf, (FinDist.uniform : FinDist S).property⟩
  let f : C(C, C) :=
    ⟨fun x => ⟨transitionLinear P x.val, transitionLinear_mapsTo P x.property⟩,
      ((transitionLinear_continuous P).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := TauCeti.schauderFixedPoint_compactConvex hC hconv hne f
  refine ⟨x, ?_⟩
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf]
  exact congrArg (fun y : FinDist S => y.pmf j) hx

#print axioms exists_stationary

end TauCetiPilot
