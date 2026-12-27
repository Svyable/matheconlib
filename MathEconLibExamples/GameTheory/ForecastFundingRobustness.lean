/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.ChanceForecastFunding
public import MathEconLib.Probability.FinDist.DecisionRobustness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uncertain forecast success

The same report-dependent allocation has a unit-interval score on the
joint state/report law. Only the forecast law changes; prior, grant,
success condition and feasible menus stay fixed. This yields one-TV
optimal value and safety certificates, and a two-TV nominal-policy
regret certificate. No subsidy sensitivity is claimed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ForecastFunding.Chance

open Probability Finset
open scoped BigOperators

variable {Ω S A : Type*} [Fintype Ω] [Fintype S]

/-- Joint law of the state and forecast, at a fixed prior. -/
def jointForecast (prior : FinDist Ω) (P : Ω → FinDist S) : FinDist (Ω × S) :=
  ⟨fun z ↦ prior.pmf z.1 * (P z.1).pmf z.2,
    fun z ↦ mul_nonneg (prior.nonneg z.1) ((P z.1).nonneg z.2), by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact prior.sum_one⟩

theorem jointForecast_pmf (prior : FinDist Ω) (P : Ω → FinDist S) (z : Ω × S) :
    (jointForecast prior P).pmf z = prior.pmf z.1 * (P z.1).pmf z.2 := rfl

open Classical in
/-- The success indicator of an actual deterministic allocation. -/
def policyIndicator (success : Ω → A → Prop) (a : S → A) (z : Ω × S) : ℝ :=
  if success z.1 (a z.2) then 1 else 0

omit [Fintype Ω] [Fintype S] in
theorem policyIndicator_unit (success : Ω → A → Prop) (a : S → A) (z : Ω × S) :
    0 ≤ policyIndicator success a z ∧ policyIndicator success a z ≤ 1 := by
  unfold policyIndicator
  split <;> norm_num

/-- The existing success score is exactly expectation on the joint law. -/
theorem deterministicSuccess_eq_expect (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (a : S → A) :
    deterministicSuccess prior P success a =
      (jointForecast prior P).expect (policyIndicator success a) := by
  classical
  simp only [deterministicSuccess, score, policyIndicator, FinDist.expect_eq_sum,
    jointForecast_pmf, smul_eq_mul, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The optimal success at a fixed grant and common menu moves by at most
the total variation of the joint laws. -/
theorem optimalSuccess_abs_sub_le_tv (prior : FinDist Ω) (P Q : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    |optimalSuccess prior P success M hM - optimalSuccess prior Q success M hM| ≤
      (jointForecast prior P).tv (jointForecast prior Q) := by
  obtain ⟨a, ha⟩ := exists_deterministic_optimal prior P success hM
  obtain ⟨b, hb⟩ := exists_deterministic_optimal prior Q success hM
  let f := fun (c : S → M) ↦ policyIndicator success (fun s ↦ (c s).val)
  have hp (c : S → M) : (jointForecast prior P).expect (f c) ≤
      (jointForecast prior P).expect (f a) := by
    simpa only [f, ← deterministicSuccess_eq_expect, ha] using
      deterministic_le_optimal prior P success hM (fun s ↦ (c s).val)
        (fun s ↦ (c s).property)
  have hq (c : S → M) : (jointForecast prior Q).expect (f c) ≤
      (jointForecast prior Q).expect (f b) := by
    simpa only [f, ← deterministicSuccess_eq_expect, hb] using
      deterministic_le_optimal prior Q success hM (fun s ↦ (c s).val)
        (fun s ↦ (c s).property)
  have he := FinDist.abs_optimal_expect_sub_le_tv (jointForecast prior P)
    (jointForecast prior Q) f (fun c z ↦ policyIndicator_unit success _ z) a b hp hq
  simpa only [f, ← deterministicSuccess_eq_expect, ha, hb] using he

/-- Deploying a feasible nominal optimizer incurs no more than twice the
joint-law total variation in true success regret. -/
theorem nominal_regret_le_two_tv (prior : FinDist Ω) (P Q : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty)
    (a : S → M) (ha : deterministicSuccess prior P success (fun s ↦ (a s).val) =
      optimalSuccess prior P success M hM) :
    optimalSuccess prior Q success M hM -
        deterministicSuccess prior Q success (fun s ↦ (a s).val) ≤
      2 * (jointForecast prior P).tv (jointForecast prior Q) := by
  obtain ⟨b, hb⟩ := exists_deterministic_optimal prior Q success hM
  have h := deterministic_le_optimal prior P success hM (fun s ↦ (b s).val)
    (fun s ↦ (b s).property)
  rw [← ha, deterministicSuccess_eq_expect, deterministicSuccess_eq_expect] at h
  have he := FinDist.expect_regret_le_two_tv (jointForecast prior P)
    (jointForecast prior Q) (policyIndicator success (fun s ↦ (a s).val))
    (policyIndicator success (fun s ↦ (b s).val)) (policyIndicator_unit success _)
    (policyIndicator_unit success _) h
  simpa only [← deterministicSuccess_eq_expect, hb] using he

/-- The nominal success margin certifies the same deployed policy, not
just the existence of a possibly different true optimizer. -/
theorem nominal_policy_safe (prior : FinDist Ω) (P Q : Ω → FinDist S)
    (success : Ω → A → Prop) (a : S → A) {δ ε : ℝ}
    (hd : (jointForecast prior P).tv (jointForecast prior Q) ≤ δ)
    (hs : 1 - ε + δ ≤ deterministicSuccess prior P success a) :
    1 - ε ≤ deterministicSuccess prior Q success a := by
  rw [deterministicSuccess_eq_expect] at hs ⊢
  exact FinDist.expect_ge_of_tv_margin _ _ _ (policyIndicator_unit success a) hd hs

namespace Sharp

/-- Balanced binary joint law with agreement mass `1/2 + t`. Both
marginals are uniform, for every `0 ≤ t ≤ 1/2`. -/
def balanced (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : FinDist (Bool × Bool) :=
  ⟨fun z ↦ if z.1 = z.2 then 1 / 4 + t / 2 else 1 / 4 - t / 2,
    fun z ↦ by
      change 0 ≤ if z.1 = z.2 then 1 / 4 + t / 2 else 1 / 4 - t / 2
      split <;> linarith, by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      eq_self]
    ring⟩

theorem balanced_pmf (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (z : Bool × Bool) :
    (balanced t h0 h1).pmf z =
      if z.1 = z.2 then 1 / 4 + t / 2 else 1 / 4 - t / 2 := rfl

theorem balanced_marginals (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (i : Bool) :
    (∑ j : Bool, (balanced t h0 h1).pmf (i, j)) = 1 / 2 ∧
      (∑ j : Bool, (balanced t h0 h1).pmf (j, i)) = 1 / 2 := by
  cases i <;> constructor <;> simp only [Fintype.sum_bool, balanced_pmf] <;>
    norm_num <;> ring

theorem balanced_tv (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (balanced 0 (by norm_num) (by norm_num)).tv (balanced t h0 h1) = t := by
  unfold FinDist.tv
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, balanced_pmf, Bool.false_eq_true, Bool.true_eq_false, ite_false,
    ite_true, eq_self, zero_div, add_zero, sub_zero]
  rw [show (1 / 4 : ℝ) - (1 / 4 + t / 2) = -(t / 2) by ring,
    show (1 / 4 : ℝ) - (1 / 4 - t / 2) = t / 2 by ring, abs_neg,
    abs_of_nonneg (div_nonneg h0 (by norm_num))]
  ring

/-- The two policies predict the state from its report, either agreeing
with the report or flipping it. -/
def guess (agree : Bool) (z : Bool × Bool) : ℝ :=
  if (z.1 == z.2) = agree then 1 else 0

theorem guess_payoffs (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (balanced t h0 h1).expect (guess true) = 1 / 2 + t ∧
      (balanced t h0 h1).expect (guess false) = 1 / 2 - t := by
  constructor <;> simp only [FinDist.expect_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool,
    balanced_pmf, smul_eq_mul] <;> norm_num [guess] <;> ring

/-- Both constants are attained for every radius up to one half, with
unchanged state and report marginals. The nominal optimizer has a tie. -/
theorem sharp_bounds (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    let p := balanced 0 (by norm_num) (by norm_num)
    let q := balanced t h0 h1
    (∀ a, p.expect (guess a) ≤ p.expect (guess false)) ∧
      (∀ a, q.expect (guess a) ≤ q.expect (guess true)) ∧
      q.expect (guess true) - p.expect (guess false) = p.tv q ∧
      q.expect (guess true) - q.expect (guess false) = 2 * p.tv q := by
  dsimp only
  rw [balanced_tv]
  obtain ⟨hp₁, hp₀⟩ := guess_payoffs 0 (by norm_num) (by norm_num)
  obtain ⟨hq₁, hq₀⟩ := guess_payoffs t h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · exact le_rfl
    · rw [hp₁, hp₀]
      norm_num
  · intro a
    cases a
    · rw [hq₀, hq₁]
      linarith
    · exact le_rfl
  · rw [hq₁, hp₀]; ring
  · rw [hq₁, hq₀]; ring

end Sharp

end MathEconLib.Examples.ForecastFunding.Chance
