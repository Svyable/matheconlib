/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.CappedScoreRegret

/-!
# Axiom checks and controls for capped averaged Brier/log instances

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.DynamicProgramming.CappedOccupancy
open MathEconLib.DynamicProgramming.CappedScoreRegret
open MathEconLib.Probability

#print axioms cappedSeries_zero_charge
#print axioms cappedSeries_nonneg
#print axioms cappedSeries_gamma_zero
#print axioms abs_expect_sub_le_capped_of_brierRegret
#print axioms abs_expect_sub_le_capped_of_logRegret
#print axioms domination_of_stationary
#print axioms abs_expect_sub_le_capped_of_brierRegret_stationary
#print axioms abs_expect_sub_le_capped_of_logRegret_stationary
#print axioms sum_abs_sub_eq_zero_of_brierRegret_eq_zero

/-- Boundary `γ = 0`, small charge: only stage `0`, charged `a` itself. -/
example : cappedSeries 0 (1 / 4) = 1 / 4 := by
  rw [cappedSeries_gamma_zero (by norm_num)]
  norm_num

/-- Boundary `γ = 0`, large charge: stage-`0` charge saturates at `1`. -/
example : cappedSeries 0 2 = 1 := by
  rw [cappedSeries_gamma_zero (by norm_num)]
  norm_num

/-- Boundary `Δ = 0` charge at any discount. -/
example : cappedSeries (99 / 100) 0 = 0 := cappedSeries_zero_charge _

/-- Boundary `γ → 1`: the capped series stays within the value range
`1 / (1 - γ) = 100` even at charge `1`, where the linear occupancy bound
`1 / (1 - γ) ^ 2 = 10000` is vacuous. -/
example : cappedSeries (99 / 100) 1 ≤ 100 := by
  have h := cappedSeries_le (γ := 99 / 100) (a := 1) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

example : (100 : ℝ) < 1 / (1 - 99 / 100) ^ 2 := by norm_num

/-- Falsifier control: no dimension-free Brier constant exists, so the `√d`
charge in `abs_expect_sub_le_capped_of_brierRegret` cannot be removed by a
better interface constant. -/
example : ¬ ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β]
    (μ ν : MathEconLib.Probability.FinDist β),
    c * (ScoreRegret.tv μ ν) ^ 2 ≤ ScoreRegret.brierRegret μ ν :=
  ScoreRegret.not_exists_dimension_free_brier_constant

/-- Sharpness control: half-uniform laws on `Bool × Fin m` attain the Brier
dimension constant `c = 4 / d` exactly, so the `√d` charge is sharp at the
interface level. -/
example (m : ℕ) (hm : 0 < m) :
    4 * (ScoreRegret.tv (ScoreRegret.halfLaw m hm true)
        (ScoreRegret.halfLaw m hm false)) ^ 2
      = (Fintype.card (Bool × Fin m) : ℝ)
        * ScoreRegret.brierRegret (ScoreRegret.halfLaw m hm true)
            (ScoreRegret.halfLaw m hm false) :=
  ScoreRegret.halfLaw_brier_sharp m hm

/-- Falsifier control: the log-score support hypothesis is necessary —
without it, log regret `0` coexists with TV `1`. -/
example : ScoreRegret.logRegret (FinDist.pure true) (FinDist.pure false) = 0
    ∧ ScoreRegret.tv (FinDist.pure true) (FinDist.pure false) = 1 :=
  ScoreRegret.logRegret_pure_true_pure_false
