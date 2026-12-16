/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ReplayScoreRegret
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Survival-product form and capped uniform simulation bound

The uniform-`η` discounted simulation bound
`ReplaySimulation.abs_sub_le_of_rowTV_le` (per-state row TV at most `η`, rewards in
`[0, 1]`, discount `γ ∈ [0, 1)`, value loss at most `η / ((1 - γ) * (1 - γ + γ * η))`,
attained by `ReplaySimulation.sharp_example`) is the closed form of the
first-mismatch survival series: coupling the two processes stage by stage, they
agree through stage `t` with probability at least `(1 - η) ^ (t + 1)`, so the
stage-`t` reward gap is at most `1 - (1 - η) ^ (t + 1)` and

`∑' t, γ ^ t * (1 - (1 - η) ^ (t + 1)) = η / ((1 - γ) * (1 - γ + γ * η))`

(`tsum_survival_eq`). This file records that identity, the resulting series form
of the bound, and the capped form

`|VP s - VQ s| ≤ min (1 / (1 - γ)) (η / ((1 - γ) * (1 - γ + γ * η)))`

(`abs_sub_le_min_of_rowTV_le`), which stays informative for `η > 1`: the uncapped
closed form then strictly exceeds the value range `1 / (1 - γ)`
(`cap_lt_closedForm_of_one_lt`), so the cap is a strict improvement there and the
uncapped form is not sharp beyond `η = 1`. The score-regret composition inherits
the cap with `η = √(Δ / c)` (`abs_sub_le_min_of_scoreRegret_le`).

Uniformity of `η` is essential: replacing it by a `π`-averaged row error is false
(`OccupancySimulation.pi_average_insufficient`, where the average is `0` and the
loss is `2`). Classical composition (simulation lemma, Lobel–Parr tightness);
no novelty is claimed.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.DynamicProgramming.SurvivalProduct

open MathEconLib.Probability MathEconLib.DynamicProgramming.ReplaySimulation

/-- **Survival series closed form.** For `γ ∈ [0, 1)` and `η ∈ [0, 1]`, the
first-mismatch series `∑' t, γ ^ t * (1 - (1 - η) ^ (t + 1))` equals the
simulation bound `η / ((1 - γ) * (1 - γ + γ * η))`. -/
theorem tsum_survival_eq {γ η : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    ∑' t : ℕ, γ ^ t * (1 - (1 - η) ^ (t + 1))
      = η / ((1 - γ) * (1 - γ + γ * η)) := by
  have hsurv₀ : 0 ≤ γ * (1 - η) := mul_nonneg hγ₀ (by linarith)
  have hsurv₁ : γ * (1 - η) < 1 := by
    calc γ * (1 - η) ≤ γ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hγ₀
      _ < 1 := by linarith
  have hterm : ∀ t : ℕ, γ ^ t * (1 - (1 - η) ^ (t + 1))
      = γ ^ t - (1 - η) * (γ * (1 - η)) ^ t := by
    intro t
    rw [mul_pow, pow_succ]
    ring
  rw [tsum_congr hterm,
    (summable_geometric_of_lt_one hγ₀ hγ₁).tsum_sub
      ((summable_geometric_of_lt_one hsurv₀ hsurv₁).mul_left _),
    tsum_geometric_of_lt_one hγ₀ hγ₁, tsum_mul_left,
    tsum_geometric_of_lt_one hsurv₀ hsurv₁]
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  have h2 : (1 : ℝ) - γ + γ * η ≠ 0 := by
    have := mul_nonneg hγ₀ hη₀
    positivity
  have h3 : (1 : ℝ) - γ * (1 - η) = 1 - γ + γ * η := by ring
  rw [h3]
  field_simp
  ring

/-- Boundary `η = 0`: no per-stage error, no loss. -/
theorem tsum_survival_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∑' t : ℕ, γ ^ t * (1 - (1 - (0 : ℝ)) ^ (t + 1)) = 0 := by
  rw [tsum_survival_eq hγ₀ hγ₁ le_rfl zero_le_one]
  simp

/-- Boundary `γ = 0`: only the first stage matters, loss at most `η`. -/
theorem tsum_survival_gamma_zero {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    ∑' t : ℕ, (0 : ℝ) ^ t * (1 - (1 - η) ^ (t + 1)) = η := by
  rw [tsum_survival_eq le_rfl zero_lt_one hη₀ hη₁]
  simp

/-- Boundary `η = 1`: mismatch is certain at stage `0`, the bound saturates at
the full value range `1 / (1 - γ)`. -/
theorem tsum_survival_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∑' t : ℕ, γ ^ t * (1 - (1 - (1 : ℝ)) ^ (t + 1)) = 1 / (1 - γ) := by
  rw [tsum_survival_eq hγ₀ hγ₁ zero_le_one le_rfl]
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  field_simp
  ring

/-- **Falsifier for the uncapped form beyond `η = 1`.** If `η > 1` the closed
form strictly exceeds the value range `1 / (1 - γ)`, so it cannot be sharp
there; the capped `min` form below is the correct uniform statement. -/
theorem cap_lt_closedForm_of_one_lt {γ η : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 1 < η) :
    1 / (1 - γ) < η / ((1 - γ) * (1 - γ + γ * η)) := by
  have ha : (0 : ℝ) < 1 - γ := by linarith
  have hb : (0 : ℝ) < 1 - γ + γ * η := by
    have := mul_pos (by linarith : (0 : ℝ) < γ + 1) (by linarith : (0 : ℝ) < η)
    nlinarith [mul_nonneg hγ₀ (by linarith : (0 : ℝ) ≤ η)]
  have h : (1 - γ + γ * η) < η := by nlinarith [mul_pos ha (by linarith : (0 : ℝ) < η - 1)]
  rw [div_lt_iff₀ ha, div_mul_eq_mul_div, lt_div_iff₀ (mul_pos ha hb)]
  nlinarith [mul_lt_mul_of_pos_left h ha]

variable {S Ω : Type*} [Finite S] [Fintype Ω]

/-- **Survival-series form of the uniform bound.** Per-state row TV at most
`η ∈ [0, 1]` bounds the discounted value gap by the first-mismatch series. -/
theorem abs_sub_le_tsum_survival (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ η : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hη : ∀ s, rowTV (P s) (Q s) ≤ η) (s : S) :
    |VP s - VQ s| ≤ ∑' t : ℕ, γ ^ t * (1 - (1 - η) ^ (t + 1)) := by
  rw [tsum_survival_eq hγ₀ hγ₁ hη₀ hη₁]
  exact abs_sub_le_of_rowTV_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ hη s

/-- **Capped uniform bound.** For any uniform row-TV bound `η` (no `η ≤ 1`
needed), the value gap is at most the minimum of the value range and the
simulation closed form. -/
theorem abs_sub_le_min_of_rowTV_le (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ η : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : ∀ s, rowTV (P s) (Q s) ≤ η) (s : S) :
    |VP s - VQ s|
      ≤ min (1 / (1 - γ)) (η / ((1 - γ) * (1 - γ + γ * η))) := by
  refine le_min ?_ (abs_sub_le_of_rowTV_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ hη s)
  have hPI := hP.mem_Icc hr₀ hr₁ hγ₀ hγ₁ s
  have hQI := hQ.mem_Icc hr₀ hr₁ hγ₀ hγ₁ s
  rw [abs_le]
  constructor <;> linarith [hPI.1, hPI.2, hQI.1, hQI.2]

/-- **Capped score-regret composition.** Per-state regret `c * TV ^ 2 ≤ Δ`
bounds the value gap by the capped simulation bound at `η = √(Δ / c)`; the cap
keeps the statement informative when `Δ > c`. -/
theorem abs_sub_le_min_of_scoreRegret_le (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ c Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc : 0 < c) (hΔ : ∀ s, c * (ScoreRegret.tv (P s) (Q s)) ^ 2 ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ min (1 / (1 - γ))
          (Real.sqrt (Δ / c) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / c)))) :=
  abs_sub_le_min_of_rowTV_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁
    (fun x => by
      rw [ReplayScoreRegret.rowTV_eq_tv]
      exact ScoreRegret.tv_le_sqrt_of_regret hc (hΔ x)) s

end MathEconLib.DynamicProgramming.SurvivalProduct
