/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ScoreRegret
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Pinsker constant `2` is sharp: `η = √(Δ / 2)` cannot improve for log score

`ScoreRegret.two_mul_tv_sq_le_logRegret` proves Pinsker's inequality
`2 * TV(μ, ν) ^ 2 ≤ logRegret μ ν` under the support condition, hence the dimension-free
recovery radius `η = √(Δ / 2)` from a log-regret budget `Δ`, and
`ReplayScoreRegret.abs_sub_le_of_logRegret_le` composes it into the discounted value bound
`η / ((1 - γ) (1 - γ + γ η))`. This file is the falsifier side: the constant `2` — and
therefore the radius `√(Δ / 2)` — is best possible.

The extremal family is binary and local: `bernLaw ε` puts mass `1 / 2 + ε` on `true`
against the fair law `bernLaw 0`. Total variation is exactly `ε`
(`tv_bernLaw_fair`), and the cubic Taylor bound `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3`
(`log_one_add_le_cubic`) gives the quantitative upper bound
`logRegret (bernLaw ε) (bernLaw 0) ≤ 2 ε ^ 2 + 16 / 3 * ε ^ 4`
(`logRegret_bernLaw_le`), so `logRegret / TV ^ 2 → 2` as `ε → 0`. Consequently no constant
`c > 2` satisfies `c * TV ^ 2 ≤ logRegret` even on `Bool` with full support
(`pinsker_constant_two_sharp`), and no radius `√(Δ / c)` with `c > 2` certifies recovery
from a log-regret budget (`not_exists_better_log_radius`). There is no exact finite
extremizer: equality in Pinsker at `TV > 0` is not attained by this family (the quartic
term is strictly positive for `ε > 0`); sharpness is exactly the small-`Δ` limit, which is
the regime the discounted bound consumes.

## Labels

Classical: Pinsker (1964) and the standard local sharpness at the fair coin. No novelty is
claimed; the contribution is the exact Lean falsifier closing the log-score side of the
score-regret interface, matching `not_exists_dimension_free_brier_constant` on the Brier side.

## References

* Mark S. Pinsker (1964), *Information and Information Stability of Random Variables and
  Processes*.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.ScoreRegret

/-- Cubic Taylor upper bound for `log (1 + x)`, valid on the whole domain `x > -1`:
the remainder function `G t = t - t ^ 2 / 2 + t ^ 3 / 3 - log (1 + t)` has derivative
`t ^ 3 / (1 + t)`, which has the sign of `t`, and `G 0 = 0`. -/
private theorem log_one_add_le_cubic {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  set G : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t) with hG
  set G' : ℝ → ℝ := fun t => t ^ 3 / (1 + t) with hG'
  have hderiv : ∀ a b : ℝ, -1 < a → ∀ t ∈ Set.Ioo a b, HasDerivAt G (G' t) t := by
    intro a b ha t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by
      have ht' : -1 < t := lt_trans ha ht.1
      exact ne_of_gt (by linarith)
    have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + t)) t := by
      have h := (Real.hasDerivAt_log ht1).comp t
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
      refine h.congr_deriv ?_
      simp [one_div]
    have hpoly : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3)
        (1 - t + t ^ 2) t := by
      have h1 := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)
      have h2 := h1.add (((hasDerivAt_id t).pow 3).div_const 3)
      refine h2.congr_deriv ?_
      simp
    have h := hpoly.sub hlog
    refine h.congr_deriv ?_
    simp only [hG']
    field_simp
    ring
  have hcont : ∀ a b : ℝ, -1 < a → ContinuousOn G (Set.Icc a b) := by
    intro a b ha
    apply ContinuousOn.sub
    · fun_prop
    · exact (continuousOn_const.add continuousOn_id).log
        (fun t ht => ne_of_gt (by change (0 : ℝ) < 1 + t; linarith [ht.1]))
  have hG0 : G 0 = 0 := by simp [hG]
  have hGx : 0 ≤ G x := by
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope G G' hxneg
        (hcont x 0 hx) (hderiv x 0 hx)
      have hc' : G' c ≤ 0 := by
        simp only [hG']
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith [sq_nonneg c, hc.2.le]
        · linarith [hc.1]
      rw [hG0] at hceq
      have hdiv : (0 - G x) / (0 - x) ≤ 0 := hceq ▸ hc'
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (by linarith : (0 : ℝ) ≤ 0 - x)
      rw [div_mul_cancel₀ _ (by linarith : (0 : ℝ) - x ≠ 0)] at hmul
      linarith
    · exact le_of_eq hG0.symm
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope G G' hxpos
        (hcont 0 x (by norm_num)) (hderiv 0 x (by norm_num))
      have hc' : 0 ≤ G' c := by
        simp only [hG']
        exact div_nonneg (pow_nonneg (le_of_lt hc.1) 3) (by linarith [hc.1])
      rw [hG0] at hceq
      simp only [sub_zero] at hceq
      have hdiv : 0 ≤ G x / x := hceq ▸ hc'
      have hmul := mul_nonneg hdiv hxpos.le
      rwa [div_mul_cancel₀ _ hxpos.ne'] at hmul
  simp only [hG] at hGx
  linarith

/-- The binary law with mass `1 / 2 + ε` on `true` and `1 / 2 - ε` on `false`.
`bernLaw 0` is the fair coin; the pair `(bernLaw ε, bernLaw 0)` is the local extremal
family for Pinsker's constant. -/
noncomputable def bernLaw (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) : FinDist Bool :=
  ⟨fun b => if b then 1 / 2 + ε else 1 / 2 - ε, by
    constructor
    · intro b
      change 0 ≤ if b then 1 / 2 + ε else 1 / 2 - ε
      cases b <;> simp <;> linarith
    · rw [Fintype.sum_bool]
      simp
      ring⟩

@[simp] theorem bernLaw_apply (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (b : Bool) :
    bernLaw ε hε₀ hε₁ b = if b then 1 / 2 + ε else 1 / 2 - ε := rfl

/-- Total variation of the extremal pair is exactly `ε`. -/
theorem tv_bernLaw_fair (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    tv (bernLaw ε hε₀ hε₁) (bernLaw 0 le_rfl (by norm_num)) = ε := by
  unfold tv
  rw [Fintype.sum_bool]
  simp only [bernLaw_apply]
  simp [abs_of_nonneg hε₀]

/-- Quantitative local upper bound: log regret of the extremal pair is
`2 ε ^ 2 + O(ε ^ 4)`, with the explicit quartic constant `16 / 3` from the cubic Taylor
bound on `log (1 ± 2ε)`. Together with Pinsker's `2 ε ^ 2 ≤ logRegret` this pins the ratio
`logRegret / TV ^ 2` to `2` in the small-`ε` limit. -/
theorem logRegret_bernLaw_le (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    logRegret (bernLaw ε hε₀ hε₁.le) (bernLaw 0 le_rfl (by norm_num))
      ≤ 2 * ε ^ 2 + 16 / 3 * ε ^ 4 := by
  have htrue : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
  have hfalse : (0 : ℝ) ≤ 1 / 2 - ε := by linarith
  have hratio_true : (1 / 2 + ε) / (1 / 2 : ℝ) = 1 + 2 * ε := by ring
  have hratio_false : (1 / 2 - ε) / (1 / 2 : ℝ) = 1 + (-(2 * ε)) := by ring
  have hlog_true := log_one_add_le_cubic (x := 2 * ε) (by linarith)
  have hlog_false := log_one_add_le_cubic (x := -(2 * ε)) (by linarith)
  unfold logRegret
  rw [Fintype.sum_bool]
  simp only [bernLaw_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero]
  rw [hratio_false, hratio_true]
  have h1 := mul_le_mul_of_nonneg_left hlog_false hfalse
  have h2 := mul_le_mul_of_nonneg_left hlog_true htrue
  have heq : (1 / 2 - ε) * (-(2 * ε) - (-(2 * ε)) ^ 2 / 2 + (-(2 * ε)) ^ 3 / 3)
      + (1 / 2 + ε) * (2 * ε - (2 * ε) ^ 2 / 2 + (2 * ε) ^ 3 / 3)
      = 2 * ε ^ 2 + 16 / 3 * ε ^ 4 := by ring
  linarith [h1, h2, heq.le]

/-- **Falsifier: Pinsker's constant `2` is best possible.** No `c > 2` satisfies
`c * TV ^ 2 ≤ logRegret` for all binary laws, even with the support condition imposed:
the extremal pair `(bernLaw ε, bernLaw 0)` with `ε` small enough has
`logRegret ≤ 2 ε ^ 2 + 16 / 3 * ε ^ 4 < c * ε ^ 2 = c * TV ^ 2`. -/
theorem pinsker_constant_two_sharp :
    ¬ ∃ c : ℝ, 2 < c ∧ ∀ μ ν : FinDist Bool,
      (∀ a, ν a = 0 → μ a = 0) → c * (tv μ ν) ^ 2 ≤ logRegret μ ν := by
  rintro ⟨c, hc, h⟩
  set ε : ℝ := min (1 / 4) ((c - 2) / 2) with hεdef
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hεquarter : ε ≤ 1 / 4 := min_le_left _ _
  have hεc : ε ≤ (c - 2) / 2 := min_le_right _ _
  have hle := h (bernLaw ε hεpos.le (by linarith)) (bernLaw 0 le_rfl (by norm_num))
    (by intro a ha; simp at ha)
  rw [tv_bernLaw_fair] at hle
  have hupper := logRegret_bernLaw_le ε hεpos.le (by linarith)
  have hquartic : 16 / 3 * ε ^ 4 < (c - 2) * ε ^ 2 := by
    have hεsq : ε ^ 2 ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left hεquarter hεpos.le
      nlinarith [this]
    have hcoef : 16 / 3 * ε ^ 2 < c - 2 := by linarith [hεsq, hεc, hεpos]
    have := mul_lt_mul_of_pos_right hcoef (pow_pos hεpos 2)
    nlinarith [this]
  nlinarith [hle, hupper, hquartic]

/-- **Falsifier, radius form: `η = √(Δ / 2)` cannot improve.** No `c > 2` gives a recovery
radius `√(Δ / c)` valid for every binary pair under a log-regret budget `Δ` with the
support condition. This is the exact sense in which the dimension-free log-score radius
feeding `ReplayScoreRegret.abs_sub_le_of_logRegret_le` is optimal; improving the discounted
bound must come from structure beyond a per-state log-regret budget, not from a better
Pinsker constant. -/
theorem not_exists_better_log_radius :
    ¬ ∃ c : ℝ, 2 < c ∧ ∀ (μ ν : FinDist Bool) (Δ : ℝ),
      (∀ a, ν a = 0 → μ a = 0) → logRegret μ ν ≤ Δ →
      tv μ ν ≤ Real.sqrt (Δ / c) := by
  rintro ⟨c, hc, h⟩
  refine pinsker_constant_two_sharp ⟨c, hc, fun μ ν hsupp => ?_⟩
  have htv := h μ ν (logRegret μ ν) hsupp le_rfl
  have hcpos : (0 : ℝ) < c := by linarith
  have hL : 0 ≤ logRegret μ ν := logRegret_nonneg_of_support μ ν hsupp
  have hsq : (tv μ ν) ^ 2 ≤ logRegret μ ν / c := by
    calc (tv μ ν) ^ 2 ≤ (Real.sqrt (logRegret μ ν / c)) ^ 2 :=
          pow_le_pow_left₀ (tv_nonneg μ ν) htv 2
      _ = logRegret μ ν / c := Real.sq_sqrt (div_nonneg hL hcpos.le)
  rw [le_div_iff₀ hcpos] at hsq
  linarith [hsq]

end MathEconLib.Probability.ScoreRegret
