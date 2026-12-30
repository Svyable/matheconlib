/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.StationaryComponents
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Four-state control: 0 and 1 exchange, 2 absorbs, and the null state 3
goes to 0. Uniform weights on 0, 1, 2 are stationary. Values 4, 4, 7, 99
have zero energy and are harmonic on the support, but not globally
constant even on the support, nor harmonic at the null state.
-/

@[expose] public section

open MathEconLib.Probability BigOperators
namespace MathEconLibTest.StationaryComponents

noncomputable def prior : FinDist (Fin 4) :=
  ⟨fun i ↦ if i = 3 then 0 else (1 / 3 : ℝ), by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

def next (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 2 then 2 else 0

noncomputable def transition (i : Fin 4) : FinDist (Fin 4) := FinDist.pure (next i)

def potential (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 1 then 4 else if i = 2 then 7 else 99

theorem prior_stationary : prior.finMixture transition = prior := by
  apply FinDist.ext
  intro i
  rw [FinDist.finMixture_pmf]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, prior, transition, next, FinDist.pure_pmf]

theorem harmonic_support : ∀ i, 0 < prior.pmf i →
    (transition i).expect potential = potential i := by
  intro i hi
  rw [transition, FinDist.expect_pure]
  fin_cases i <;> norm_num [prior, next, potential] at hi ⊢

theorem zero_increment :
    prior.expect (fun i ↦ (transition i).expect fun j ↦
      (potential j - potential i)^2) = 0 :=
  (FinDist.stationary_harmonic_iff_zero_increment prior_stationary potential).1 harmonic_support

/-- Two positive-mass states need not be connected and need not share the
same potential even when the total stationary energy vanishes. -/
theorem distinct_positive_components :
    0 < prior.pmf 0 ∧ 0 < prior.pmf 2 ∧
      ¬ Relation.EqvGen (fun k l ↦ 0 < prior.pmf k ∧ 0 < (transition k).pmf l) 0 2 := by
  refine ⟨by norm_num [prior], by norm_num [prior], ?_⟩
  intro h
  have hv := (FinDist.mean_squared_increment_zero_iff_components potential).1
    zero_increment 0 2 h
  norm_num [potential] at hv

/-- A positive-probability transition out of a null state is not positive
stationary flow. Ignoring the incoming state weight would be incorrect. -/
theorem null_state_falsifier :
    prior.pmf 3 = 0 ∧ 0 < (transition 3).pmf 0 ∧
      (transition 3).expect potential ≠ potential 3 := by
  refine ⟨by norm_num [prior], by norm_num [transition, next, FinDist.pure_pmf], ?_⟩
  rw [transition, FinDist.expect_pure]
  norm_num [next, potential]

/-- The actual positive-flow edge between 0 and 1 witnesses non-vacuous
connectivity inside the first component. -/
theorem exchange_connected :
    Relation.EqvGen (fun k l ↦ 0 < prior.pmf k ∧ 0 < (transition k).pmf l) 0 1 :=
  .rel 0 1 ⟨by norm_num [prior], by norm_num [transition, next, FinDist.pure_pmf]⟩


/-- Without stationarity, a positive-mass state can have two oppositely
signed increments whose conditional mean is zero while energy is positive. -/
noncomputable def nonstationaryKernel (_ : Fin 3) : FinDist (Fin 3) :=
  FinDist.mixture ⟨1/2, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

def nonstationaryPotential (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 2 else 1

theorem stationarity_needed :
    (∀ i, 0 < (FinDist.pure (2 : Fin 3)).pmf i →
      (nonstationaryKernel i).expect nonstationaryPotential = nonstationaryPotential i) ∧
    (FinDist.pure (2 : Fin 3)).expect (fun i ↦ (nonstationaryKernel i).expect fun j ↦
      (nonstationaryPotential j - nonstationaryPotential i)^2) = 1 := by
  constructor
  · intro i hi
    fin_cases i <;> norm_num [FinDist.pure_pmf] at hi
    rw [nonstationaryKernel, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
    norm_num [nonstationaryPotential, smul_eq_mul]
  · rw [FinDist.expect_pure, nonstationaryKernel, FinDist.expect_mixture,
      FinDist.expect_pure, FinDist.expect_pure]
    norm_num [nonstationaryPotential, smul_eq_mul]

end MathEconLibTest.StationaryComponents
