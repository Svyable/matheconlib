/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.CappedOccupancy
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Capped averaged discounted loss: Brier dimension cost vs log dimension-free

`CappedOccupancy.abs_expect_sub_le_capped_of_scoreRegret` bounds the
`μ`-averaged discounted value loss by the capped series
`cappedSeries γ (κ * √((∑ s, π s * Δ s) / c))` from per-state interface
certificates `c * TV (P s) (Q s) ^ 2 ≤ Δ s` under visitation domination
`distIter (transition P next) μ t ≤ κ • π`. This file instantiates that
interface at the two classical scores, in the **π-averaged** regime (the
uniform per-state instances are `ReplayScoreRegret.abs_sub_le_of_brierRegret_le`
and `abs_sub_le_of_logRegret_le`):

* **Brier, alphabet size `d = Fintype.card Ω`**
  (`abs_expect_sub_le_capped_of_brierRegret`): interface constant `c = 4 / d`
  (`ScoreRegret.card_div_four_mul_tv_sq_le_brierRegret`), so the capped charge
  is `κ * √(d * (∑ s, π s * brierRegret (P s) (Q s)) / 4)` — the dimension
  cost survives averaging: the charge grows like `√d` at a fixed π-averaged
  Brier budget, and `ScoreRegret.not_exists_dimension_free_brier_constant`
  shows no dimension-free Brier constant can replace it.
* **Log score** (`abs_expect_sub_le_capped_of_logRegret`): interface constant
  `c = 2` (`ScoreRegret.two_mul_tv_sq_le_logRegret`, finite Pinsker), so the
  capped charge is `κ * √((∑ s, π s * logRegret (P s) (Q s)) / 2)`,
  independent of `d`. The per-state support hypothesis is necessary
  (`ScoreRegret.logRegret_pure_true_pure_false`).

Stationary-prior forms (`κ = 1`, `μ = π`) and boundary controls are included:
zero charge (`cappedSeries_zero_charge`), `γ = 0`
(`cappedSeries_gamma_zero`: only the stage-`0` term `min 1 a` survives), and
zero π-averaged Brier regret forcing zero averaged loss
(`sum_abs_sub_eq_zero_of_brierRegret_eq_zero`). As `γ → 1` the capped series
never exceeds the value range `1 / (1 - γ)` (`CappedOccupancy.cappedSeries_le`),
unlike the linear occupancy bound (`CappedOccupancy.linear_bound_exceeds_cap`).

Labels: classical composition (proper scoring, Pinsker, simulation lemma /
Lobel–Parr capped form), no novelty claimed. Fork-only research stack;
upstream submission is Sven's explicit decision.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.DynamicProgramming.CappedScoreRegret

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.CappedOccupancy
open MathEconLib.DynamicProgramming.OccupancySimulation
open MathEconLib.DynamicProgramming.ReplaySimulation

/-- Boundary `Δ = 0` charge: a zero capped charge certifies zero loss. -/
theorem cappedSeries_zero_charge (γ : ℝ) : cappedSeries γ 0 = 0 := by
  simp [cappedSeries]

/-- The capped series is nonnegative for `γ ∈ [0, 1)` and charge `a ≥ 0`. -/
theorem cappedSeries_nonneg {γ a : ℝ} (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1)
    (ha : 0 ≤ a) : 0 ≤ cappedSeries γ a := by
  refine tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0 t) ?_
  exact le_min zero_le_one (mul_nonneg (by positivity) ha)

/-- Boundary `γ = 0`: only stage `0` survives, charged `min 1 a`. -/
theorem cappedSeries_gamma_zero {a : ℝ} (ha : 0 ≤ a) :
    cappedSeries 0 a = min 1 a := by
  have hsumm := summable_capped (γ := (0 : ℝ)) (a := a) le_rfl (by norm_num) ha
  have h := hsumm.sum_add_tsum_nat_add 1
  simp at h
  exact h.symm

variable {S Ω : Type*} [Fintype S] [Fintype Ω] [DecidableEq S]

/-- **Capped π-averaged Brier bound, dimension cost explicit.** Per-state Brier
regret on an alphabet of size `d = Fintype.card Ω`, π-averaged, plus visitation
domination, bounds the `μ`-averaged discounted value loss by the capped series
at charge `κ * √(d * (∑ s, π s * brierRegret (P s) (Q s)) / 4)`. The `√d`
factor is the Brier dimension cost; it does not average away. -/
theorem abs_expect_sub_le_capped_of_brierRegret [Nonempty Ω]
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S)
    (hκ : 0 ≤ κ)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s|
      ≤ cappedSeries γ
          (κ * Real.sqrt ((Fintype.card Ω : ℝ)
            * (∑ s, π s * ScoreRegret.brierRegret (P s) (Q s)) / 4)) := by
  have hd : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := abs_expect_sub_le_capped_of_scoreRegret P Q r next μ π
    (fun s => ScoreRegret.brierRegret (P s) (Q s))
    (c := 4 / (Fintype.card Ω : ℝ)) (by positivity) hκ
    (fun s => ScoreRegret.card_div_four_mul_tv_sq_le_brierRegret (P s) (Q s))
    hP hQ hr₀ hr₁ hγ0 hγ1 hdom
  have harg : (∑ s, π s * ScoreRegret.brierRegret (P s) (Q s))
        / (4 / (Fintype.card Ω : ℝ))
      = (Fintype.card Ω : ℝ)
        * (∑ s, π s * ScoreRegret.brierRegret (P s) (Q s)) / 4 := by
    field_simp
  rwa [harg] at h

/-- **Capped π-averaged log-score bound, dimension-free.** Per-state log regret
(with the necessary support condition), π-averaged, plus visitation domination,
bounds the `μ`-averaged discounted value loss by the capped series at charge
`κ * √((∑ s, π s * logRegret (P s) (Q s)) / 2)`, with no dependence on the
alphabet size — contrast the `√d` Brier charge above. -/
theorem abs_expect_sub_le_capped_of_logRegret
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S)
    (hκ : 0 ≤ κ)
    (hsupp : ∀ s ω, Q s ω = 0 → P s ω = 0)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s|
      ≤ cappedSeries γ
          (κ * Real.sqrt
            ((∑ s, π s * ScoreRegret.logRegret (P s) (Q s)) / 2)) :=
  abs_expect_sub_le_capped_of_scoreRegret P Q r next μ π
    (fun s => ScoreRegret.logRegret (P s) (Q s))
    (c := 2) (by norm_num) hκ
    (fun s => ScoreRegret.two_mul_tv_sq_le_logRegret (P s) (Q s) (hsupp s))
    hP hQ hr₀ hr₁ hγ0 hγ1 hdom

/-- Visitation domination at `κ = 1` from a stationary prior started at itself. -/
theorem domination_of_stationary (P : S → FinDist Ω) (next : S → Ω → S)
    (π : FinDist S)
    (hstat : ∀ s', ∑ s, π s * transition P next s s' = π s') :
    ∀ t s, distIter (transition P next) (fun s => π s) t s ≤ 1 * π s := by
  have hiter : ∀ t s, distIter (transition P next) (fun s => π s) t s = π s := by
    intro t
    induction t with
    | zero => intro s; rfl
    | succ t ih =>
        intro s'
        rw [distIter_succ]
        simp only [ih]
        exact hstat s'
  intro t s
  rw [hiter t s, one_mul]

/-- **Stationary prior, Brier:** `κ = 1`, `μ = π`, charge
`√(d * (∑ s, π s * brierRegret (P s) (Q s)) / 4)`. -/
theorem abs_expect_sub_le_capped_of_brierRegret_stationary [Nonempty Ω]
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ : ℝ} {VP VQ : S → ℝ} (π : FinDist S)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstat : ∀ s', ∑ s, π s * transition P next s s' = π s') :
    ∑ s, π s * |VP s - VQ s|
      ≤ cappedSeries γ
          (Real.sqrt ((Fintype.card Ω : ℝ)
            * (∑ s, π s * ScoreRegret.brierRegret (P s) (Q s)) / 4)) := by
  have h := abs_expect_sub_le_capped_of_brierRegret P Q r next π π
    (κ := 1) zero_le_one hP hQ hr₀ hr₁ hγ0 hγ1
    (domination_of_stationary P next π hstat)
  simpa using h

/-- **Stationary prior, log score:** `κ = 1`, `μ = π`, charge
`√((∑ s, π s * logRegret (P s) (Q s)) / 2)`, dimension-free. -/
theorem abs_expect_sub_le_capped_of_logRegret_stationary
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ : ℝ} {VP VQ : S → ℝ} (π : FinDist S)
    (hsupp : ∀ s ω, Q s ω = 0 → P s ω = 0)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstat : ∀ s', ∑ s, π s * transition P next s s' = π s') :
    ∑ s, π s * |VP s - VQ s|
      ≤ cappedSeries γ
          (Real.sqrt ((∑ s, π s * ScoreRegret.logRegret (P s) (Q s)) / 2)) := by
  have h := abs_expect_sub_le_capped_of_logRegret P Q r next π π
    (κ := 1) zero_le_one hsupp hP hQ hr₀ hr₁ hγ0 hγ1
    (domination_of_stationary P next π hstat)
  simpa using h

/-- Boundary `Δ = 0`: zero per-state Brier regret forces zero `μ`-averaged
discounted loss under visitation domination. -/
theorem sum_abs_sub_eq_zero_of_brierRegret_eq_zero [Nonempty Ω]
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S)
    (hκ : 0 ≤ κ)
    (hΔ : ∀ s, ScoreRegret.brierRegret (P s) (Q s) = 0)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s| = 0 := by
  have h := abs_expect_sub_le_capped_of_brierRegret P Q r next μ π hκ
    hP hQ hr₀ hr₁ hγ0 hγ1 hdom
  simp only [hΔ, mul_zero, Finset.sum_const_zero, mul_zero, zero_div,
    Real.sqrt_zero, mul_zero, cappedSeries_zero_charge] at h
  exact le_antisymm h (Finset.sum_nonneg fun s _ =>
    mul_nonneg (μ.nonneg s) (abs_nonneg _))

end MathEconLib.DynamicProgramming.CappedScoreRegret
