/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of the score-regret interface: positive, falsifier, and boundary
controls. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret
  MathEconLib.DynamicProgramming.ReplaySimulation
  MathEconLib.DynamicProgramming.ReplayScoreRegret

namespace MathEconLibTest.FinDistScoreRegret

/-- Positive control, sharp: on `Bool × Fin 4` (`d = 8`) the half-uniform pair has
`TV = 1` and Brier regret `1 / 2`, attaining `√(d * Δ / 4) = 1`. -/
theorem halfLaw_four_sharp :
    tv (halfLaw 4 (by norm_num) true) (halfLaw 4 (by norm_num) false) = 1
      ∧ brierRegret (halfLaw 4 (by norm_num) true) (halfLaw 4 (by norm_num) false) = 1 / 2
      ∧ Real.sqrt ((Fintype.card (Bool × Fin 4) : ℝ) * (1 / 2) / 4) = 1 := by
  refine ⟨halfLaw_tv 4 (by norm_num), by rw [halfLaw_brierRegret]; norm_num, ?_⟩
  rw [show (Fintype.card (Bool × Fin 4) : ℝ) * (1 / 2) / 4 = 1 by simp; norm_num]
  exact Real.sqrt_one

/-- Falsifier control: the interface constant must be positive. At `c = 0`, `Δ = 0` the
premise `0 * TV ^ 2 ≤ 0` holds for opposite point masses, but `TV = 1 > √(0 / 0) = 0`. -/
theorem interface_needs_positive_constant :
    ¬ ∀ μ ν : FinDist Bool, tv μ ν ≤ Real.sqrt ((0 : ℝ) / 0) := by
  intro h
  have h1 := h (FinDist.pure true) (FinDist.pure false)
  rw [logRegret_pure_true_pure_false.2] at h1
  norm_num at h1

/-- Falsifier control: Brier has no dimension-free constant (the theorem itself). -/
theorem brier_dimension_cost_is_real :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] (μ ν : FinDist β),
      c * (tv μ ν) ^ 2 ≤ brierRegret μ ν :=
  not_exists_dimension_free_brier_constant

/-- Falsifier control: log regret without the support condition charges nothing for mass
where the recovered law vanishes, so unrestricted Pinsker for this definition is false. -/
theorem logRegret_needs_support :
    logRegret (FinDist.pure true) (FinDist.pure false) = 0
      ∧ tv (FinDist.pure true) (FinDist.pure false) = 1 :=
  logRegret_pure_true_pure_false

/-- Boundary control `Δ = 0`: zero regret at a positive constant forces `TV = 0`. -/
theorem zero_regret_exact_recovery (μ ν : FinDist Bool)
    (h : (2 : ℝ) * (tv μ ν) ^ 2 ≤ 0) : tv μ ν = 0 :=
  tv_eq_zero_of_regret_le_zero (by norm_num) h

/-- Boundary control `d = 1`: on a one-point alphabet total variation vanishes. -/
theorem one_point_tv (μ ν : FinDist (Fin 1)) : tv μ ν = 0 :=
  tv_eq_zero_of_subsingleton μ ν

/-- Boundary control `TV = 0`: a law against itself has zero regret of both kinds. -/
theorem self_regret_zero (μ : FinDist Bool) :
    tv μ μ = 0 ∧ brierRegret μ μ = 0 := by
  refine ⟨tv_self μ, ?_⟩
  simp [brierRegret]

/-- Positive control: the log-score corollary is unconditional — finite Pinsker is proved
(`two_mul_tv_sq_le_logRegret`), no assumed `PinskerBound`. -/
theorem log_bound_unconditional
    (μ ν : FinDist Bool) (hsupp : ∀ a, ν a = 0 → μ a = 0) {Δ : ℝ}
    (hΔ : logRegret μ ν ≤ Δ) : tv μ ν ≤ Real.sqrt (Δ / 2) :=
  tv_le_sqrt_logRegret_div_two μ ν hsupp hΔ

/-- Positive control, binary Pinsker at the endpoints `p = 1`, `q = 1 / 2` and
`p = 0`, `q = 1 / 2`: both give `1 / 2 ≤ log 2`. -/
theorem binary_pinsker_endpoints :
    (2 : ℝ) * (1 - 1 / 2) ^ 2
        ≤ 1 * Real.log (1 / (1 / 2)) + (1 - 1) * Real.log ((1 - 1) / (1 - 1 / 2))
      ∧ (2 : ℝ) * (0 - 1 / 2) ^ 2
        ≤ 0 * Real.log (0 / (1 / 2)) + (1 - 0) * Real.log ((1 - 0) / (1 - 1 / 2)) :=
  ⟨binaryPinsker (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    binaryPinsker (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- Boundary control `p = q`: binary Pinsker is `0 ≤ 0`, and the constant `2` is the
sharp limit as `p → q` at `q = 1 / 2` (see `binaryPinsker`). -/
theorem binary_pinsker_diagonal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (2 : ℝ) * (q - q) ^ 2
      ≤ q * Real.log (q / q) + (1 - q) * Real.log ((1 - q) / (1 - q)) :=
  binaryPinsker hq0 hq1 hq0 hq1 (fun h => h) (fun h => h)

/-- Boundary control `Δ = 0` for log score: nonpositive log regret with the support
condition forces exact recovery. -/
theorem log_zero_regret_exact_recovery (μ ν : FinDist Bool)
    (hsupp : ∀ a, ν a = 0 → μ a = 0) (hΔ : logRegret μ ν ≤ 0) : tv μ ν = 0 := by
  have h := tv_le_sqrt_logRegret_div_two μ ν hsupp hΔ
  rw [zero_div, Real.sqrt_zero] at h
  exact le_antisymm h (tv_nonneg μ ν)

/-- Falsifier control: binary Pinsker needs its endpoint support conditions. At
`p = 1`, `q = 0` the `log 0 = 0` convention gives RHS `0 < 2 = LHS`. -/
theorem binary_pinsker_needs_support :
    ¬ (2 : ℝ) * (1 - 0) ^ 2
      ≤ 1 * Real.log (1 / 0) + (1 - 1) * Real.log ((1 - 1) / (1 - 0)) := by
  norm_num

/-- Composition smoke test: the general interface feeds the replay bound at
`η = √(Δ / c)`. -/
theorem replay_composition_signature {S Ω : Type*} [Finite S] [Fintype Ω]
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ c Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc : 0 < c) (hΔ : ∀ s, c * (tv (P s) (Q s)) ^ 2 ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt (Δ / c) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / c))) :=
  abs_sub_le_of_scoreRegret_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ hc hΔ s

end MathEconLibTest.FinDistScoreRegret
