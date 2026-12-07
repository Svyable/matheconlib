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

section Examples

-- Employment: E = 0, U = 1; P(E,E)=9/10, P(U,E)=2/5.
noncomputable def employmentRow (i : Fin 2) : FinDist (Fin 2) :=
  FinDist.mixture (if i = 0 then ⟨9 / 10, by constructor <;> norm_num⟩
    else ⟨2 / 5, by constructor <;> norm_num⟩) (FinDist.pure 0) (FinDist.pure 1)

noncomputable def employmentLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨4 / 5, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

theorem employment_stationary :
    FinDist.finMixture employmentLaw employmentRow = employmentLaw := by
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  fin_cases j <;>
    norm_num [employmentLaw, employmentRow, ← FinDist.pmf_eq_coe,
      FinDist.mixture_pmf, FinDist.pure_pmf]

-- The abstract theorem applies to the same concrete kernel.
example : ∃ μ : FinDist (Fin 2), FinDist.finMixture μ employmentRow = μ :=
  exists_stationary employmentRow

-- Identity: every law is stationary, so existence cannot entail uniqueness.
theorem identity_stationary (μ : FinDist (Fin 2)) :
    FinDist.finMixture μ FinDist.pure = μ := by
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  fin_cases j <;> simp

example : (FinDist.pure (0 : Fin 2)) ≠ FinDist.pure 1 := by
  intro h
  have h0 := congrArg (fun μ : FinDist (Fin 2) => μ.pmf 0) h
  norm_num [FinDist.pure_pmf] at h0

-- Deterministic flip: uniform law stationary, but point masses alternate.
noncomputable def flipRow (i : Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if i = 0 then 1 else 0)

noncomputable def halfLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

theorem flip_stationary : FinDist.finMixture halfLaw flipRow = halfLaw := by
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  fin_cases j <;> norm_num [halfLaw, flipRow, ← FinDist.pmf_eq_coe,
    FinDist.mixture_pmf, FinDist.pure_pmf]

theorem flip_zero : FinDist.finMixture (FinDist.pure 0) flipRow = FinDist.pure 1 := by
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  fin_cases j <;> norm_num [flipRow, FinDist.pure_pmf]

theorem flip_one : FinDist.finMixture (FinDist.pure 1) flipRow = FinDist.pure 0 := by
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  fin_cases j <;> norm_num [flipRow, FinDist.pure_pmf]

end Examples

#print axioms exists_stationary
#print axioms employment_stationary
#print axioms identity_stationary
#print axioms flip_stationary
#print axioms flip_zero
#print axioms flip_one

end TauCetiPilot
