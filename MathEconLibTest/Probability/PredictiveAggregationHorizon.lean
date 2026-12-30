/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import MathEconLib.Probability.FinDist.PredictiveAggregation
public import Mathlib.Topology.UnitInterval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open BigOperators MathEconLib.Probability
@[expose] public section
namespace MathEconLibTest.PredictiveAggregationHorizon

def report (s : Fin 3) : Fin 2 := if s = 2 then 1 else 0

noncomputable def kernel (δ D : unitInterval) (s : Fin 3) : FinDist (Fin 3) :=
  if s = 0 then FinDist.pure 0 else
    FinDist.mixture (if s = 1 then δ else D) (FinDist.pure 2) (FinDist.pure 1)

private theorem tv_fin2 (p q : FinDist (Fin 2)) :
    p.tv q = |p.pmf 1 - q.pmf 1| := by
  have h : p.pmf 0 - q.pmf 0 = -(p.pmf 1 - q.pmf 1) := by
    linarith [p.sum_pmf_two, q.sum_pmf_two]
  rw [FinDist.tv, Fin.sum_univ_two, h, abs_neg]
  ring

private theorem report_mass (p : FinDist (Fin 3)) :
    (p.map report).pmf 1 = p.pmf 2 := by
  classical
  rw [FinDist.map_eq_finMixture, FinDist.finMixture_pmf, Fin.sum_univ_three]
  norm_num [report, FinDist.pure_pmf]

private theorem kernel_mass (δ D : unitInterval) (s : Fin 3) :
    (kernel δ D s).pmf 2 = if s = 0 then 0 else if s = 1 then (δ : ℝ) else (D : ℝ) := by
  fin_cases s <;> norm_num [kernel, FinDist.pure_pmf] <;>
    rw [← FinDist.pmf_eq_coe, FinDist.mixture_pmf] <;>
    norm_num [FinDist.pure_pmf]

private theorem kernel_zero (δ D : unitInterval) (s : Fin 3) :
    (kernel δ D s).pmf 0 = if s = 0 then 1 else 0 := by
  fin_cases s <;> norm_num [kernel, FinDist.pure_pmf] <;>
    rw [← FinDist.pmf_eq_coe, FinDist.mixture_pmf] <;>
    norm_num [FinDist.pure_pmf]

/-- Both row diameter bounds are attained at pure states in this three-state model. -/
theorem row_bounds_sharp (δ D : unitInterval) (hgap : (δ : ℝ) ≤ (D : ℝ)) :
    (∀ s t : Fin 3, report s = report t →
      ((kernel δ D s).map report).tv ((kernel δ D t).map report) ≤ δ) ∧
    (∀ s t : Fin 3,
      ((kernel δ D s).map report).tv ((kernel δ D t).map report) ≤ D) ∧
    ((kernel δ D 0).map report).tv ((kernel δ D 1).map report) = δ ∧
    ((kernel δ D 0).map report).tv ((kernel δ D 2).map report) = D := by
  have hd := δ.property.1
  have hD := D.property.1
  constructor
  · intro s t h
    fin_cases s <;> fin_cases t <;>
      norm_num [report, tv_fin2, report_mass, kernel_mass, abs_of_nonneg hd,
        abs_of_nonneg hD, abs_of_nonpos (sub_nonpos.mpr hgap),
        abs_of_nonneg (sub_nonneg.mpr hgap)] at h ⊢ <;> linarith
  constructor
  · intro s t
    fin_cases s <;> fin_cases t <;>
      norm_num [tv_fin2, report_mass, kernel_mass, abs_neg, abs_of_nonneg hd,
        abs_of_nonneg hD, abs_of_nonpos (sub_nonpos.mpr hgap),
        abs_of_nonneg (sub_nonneg.mpr hgap)] <;> linarith
  constructor <;> norm_num [tv_fin2, report_mass, kernel_mass, abs_neg,
    abs_of_nonneg hd, abs_of_nonneg hD]

noncomputable def law (δ D : unitInterval) (n : ℕ) : FinDist (Fin 3) :=
  ((fun d : FinDist (Fin 3) ↦ d.finMixture (kernel δ D))^[n]) (FinDist.pure 1)

private theorem law_succ (δ D : unitInterval) (n : ℕ) :
    law δ D (n+1) = (law δ D n).finMixture (kernel δ D) := by
  unfold law
  rw [Function.iterate_succ_apply']

private theorem law_zero (δ D : unitInterval) (n : ℕ) :
    (law δ D n).pmf 0 = 0 := by
  induction n with
  | zero => norm_num [law, FinDist.pure_pmf]
  | succ n ih =>
    rw [law_succ, FinDist.finMixture_pmf, Fin.sum_univ_three]
    simp only [kernel_zero]
    norm_num [ih]

private theorem law_mass_succ (δ D : unitInterval) (n : ℕ) :
    (law δ D (n+1)).pmf 2 = δ + ((D : ℝ)-δ) * (law δ D n).pmf 2 := by
  have h := (law δ D n).sum_one
  rw [Fin.sum_univ_three, law_zero] at h
  rw [law_succ, FinDist.finMixture_pmf, Fin.sum_univ_three]
  simp only [kernel_mass]
  norm_num
  nlinarith

private theorem start_zero_fixed (δ D : unitInterval) (n : ℕ) :
    ((fun d : FinDist (Fin 3) ↦ d.finMixture (kernel δ D))^[n])
      (FinDist.pure 0) = FinDist.pure 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, FinDist.finMixture_pure_left]
    simp [kernel]

/-- Equality at every finite horizon, including δ=0 and D=1. The
absorbing state 0 and state 1 have the same initial report. -/
theorem geometric_sharp (δ D : unitInterval) (n : ℕ) :
    ((((fun d : FinDist (Fin 3) ↦ d.finMixture (kernel δ D))^[n])
      (FinDist.pure 0)).map report).tv ((law δ D n).map report) =
      (δ : ℝ) * ∑ j ∈ Finset.range n, ((D : ℝ)-δ)^j := by
  have hzero : (FinDist.pure (0 : Fin 3)).pmf 2 = 0 := by norm_num [FinDist.pure_pmf]
  rw [start_zero_fixed, tv_fin2, report_mass, report_mass, hzero, zero_sub,
    abs_neg, abs_of_nonneg ((law δ D n).nonneg 2)]
  induction n with
  | zero => norm_num [law, FinDist.pure_pmf]
  | succ n ih =>
    rw [law_mass_succ, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    ring

end MathEconLibTest.PredictiveAggregationHorizon
