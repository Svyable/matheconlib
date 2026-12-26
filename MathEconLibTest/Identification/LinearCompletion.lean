/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Linear measurement completion controls

One scalar probe is necessary and sufficient for a missing coordinate.
An interior probability law permits two opposite perturbations, but a boundary
law with total mass zero on the unobserved pair does not.
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability
open scoped BigOperators

private noncomputable def observed : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

private noncomputable def target : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

example : Module.finrank ℝ (target.comp observed.ker.subtype).range = 1 := by
  have h₁ : Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 1 :=
    (exists_linear_probes_iff observed target 1).mp
      ⟨LinearMap.pi (fun _ : Fin 1 => target), fun x _ hx => congrFun hx 0⟩
  have h₀ : ¬ Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 0 := by
    intro h
    obtain ⟨Q, hQ⟩ := (exists_linear_probes_iff observed target 0).mpr h
    have hz : Q (0, 1) = 0 := Subsingleton.elim _ _
    have hh := hQ (0, 1) (by simp [observed]) hz
    norm_num [target] at hh
  omega

private noncomputable def measured : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj 1 + LinearMap.proj 2

private noncomputable def payoff : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1

private noncomputable def direction : Fin 3 → ℝ := ![0, 1, -1]

private theorem direction_sum : (∑ i, direction i) = 0 := by
  norm_num [direction, Fin.sum_univ_succ]

private theorem direction_measured : measured direction = 0 := by
  norm_num [measured, direction]

private theorem direction_payoff : payoff direction ≠ 0 := by
  norm_num [payoff, direction]

example :
    ¬ IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) (measured (FinDist.uniform (α := Fin 3)).pmf) := by
  rw [isPointIdentified_finDist_iff measured payoff FinDist.uniform (by
    intro i
    norm_num [FinDist.uniform_pmf])]
  intro h
  exact direction_payoff (h direction direction_sum direction_measured)

-- At the point mass on cell 0, the same kernel direction is not feasible locally.
example :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) 0 ∧
      ∃ d : Fin 3 → ℝ, (∑ i, d i) = 0 ∧ measured d = 0 ∧ payoff d ≠ 0 := by
  constructor
  · refine isPointIdentified_iff.mpr ⟨FinDist.pure 0, Set.mem_univ _, ?_, ?_⟩
    · norm_num [measured, FinDist.pure_pmf]
    · intro q _ hq
      change q.pmf 1 + q.pmf 2 = 0 at hq
      have h : q.pmf 1 = 0 := by linarith [q.nonneg 1, q.nonneg 2]
      simpa [payoff, FinDist.pure_pmf] using h
  · exact ⟨direction, direction_sum, direction_measured, direction_payoff⟩
