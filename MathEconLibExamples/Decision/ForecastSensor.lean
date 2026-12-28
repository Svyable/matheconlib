/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.GibbsIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certifying forecast quality and pricing a binary sensor

A uniform-start Blahut–Arimoto run yields a lower bound on the rate at any
feasible error target. A feasible iterate also gives the upper bound.
For a fair binary event we solve the one-in-four error target and compare
buying the sensor with every forecast independent of the event.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ForecastSensor

open MathEconLib.Probability MathEconLib.Decision.Channel MathEconLib.Decision.Channel.BA

variable {S A : Type*} [Fintype S] [Fintype A]

private theorem priced_value (π : FinDist S) (d : S → A → ℝ) (p : ℝ) (L : S → FinDist A) :
    value π (fun s a ↦ -p * d s a) L = -p * average π d L - information π L := by
  unfold value average
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- At any nonnegative price, the finite iteration error and the signed
distortion residual together bound the excess rate over an attaining optimum.
The upper endpoint requires a feasible iterate. -/
theorem rate_interval (π : FinDist S) (d : S → A → ℝ) {p D : ℝ} (hp : 0 ≤ p)
    {Q : ℕ → FinDist A} {H : ℕ → S → FinDist A} {Z : ℕ → S → ℝ}
    (run : Run π (fun s a ↦ -p * d s a) Q H Z)
    (init : ∀ a, (Q 0).pmf a = 1 / (Fintype.card A : ℝ))
    (n : ℕ) (hf : average π d (H n) ≤ D) :
    ∃ K, average π d K ≤ D ∧
      (∀ L, average π d L ≤ D → information π K ≤ information π L) ∧
      information π (H n) - p * (D - average π d (H n)) -
        Real.log (Fintype.card A) / ((n : ℝ) + 1) ≤ information π K ∧
      information π K ≤ information π (H n) := by
  obtain ⟨K, hk, ho, _⟩ := rate_distortion_lub π d ⟨H n, hf⟩
  refine ⟨K, hk, ho, ?_, ho _ hf⟩
  have h := run.uniform_bound init n K
  rw [priced_value, priced_value] at h
  linarith [mul_le_mul_of_nonneg_left hk hp]

/-- Unit loss for an incorrect warning, zero for a correct one. -/
def miss (s a : Bool) : ℝ := if s = a then 0 else 1

/-- Symmetric sensor with reliability three quarters. -/
def sensor (s : Bool) : FinDist Bool :=
  ⟨fun a ↦ if s = a then 3 / 4 else 1 / 4, fun a ↦ by dsimp; split <;> norm_num,
    by cases s <;> norm_num [Fintype.sum_bool]⟩

private theorem sensor_pmf (s a : Bool) :
    (sensor s).pmf a = if s = a then 3 / 4 else 1 / 4 := rfl

/-- At price log 3 per mistake, the sensor is exactly one Gibbs step. -/
theorem sensor_step : Step (fun s a ↦ -Real.log 3 * miss s a)
    FinDist.uniform sensor (fun _ ↦ Real.log (2 / 3)) := by
  refine ⟨fun a ↦ by norm_num [FinDist.uniform_pmf], fun s a ↦ ?_, fun s a ↦ ?_⟩
  · rw [sensor_pmf]
    split <;> norm_num
  · rw [sensor_pmf, FinDist.uniform_pmf, Fintype.card_bool]
    have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    by_cases h : s = a <;>
      simp [miss, h, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
        Real.log_inv, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)] <;>
      linarith

/-- A fair event generates equally likely warnings. -/
theorem sensor_fixed : output FinDist.uniform sensor = FinDist.uniform := by
  apply FinDist.ext
  intro a
  change marginal FinDist.uniform sensor a = _
  cases a <;> simp only [marginal, Fintype.sum_bool, sensor_pmf, FinDist.uniform_pmf] <;>
    norm_num

/-- The sensor attains the least information among all forecasts with error at most 1/4. -/
theorem sensor_efficient :
    average FinDist.uniform miss sensor = 1 / 4 ∧
    ∀ L, average FinDist.uniform miss L ≤ 1 / 4 →
      information FinDist.uniform sensor ≤ information FinDist.uniform L := by
  have he : average FinDist.uniform miss sensor = 1 / 4 := by
    simp only [average, Fintype.sum_bool, sensor_pmf, FinDist.uniform_pmf]
    norm_num [miss]
  refine ⟨he, fun L hL ↦ ?_⟩
  have h := sensor_step.optimal _ sensor_fixed L
  rw [priced_value, priced_value, he] at h
  linarith [mul_le_mul_of_nonneg_left hL (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]

/-- The exact rate in nats follows from the log partition at the fixed point. -/
theorem sensor_rate : information FinDist.uniform sensor =
    -Real.log 3 / 4 - Real.log (2 / 3) := by
  have h := sensor_step.gain FinDist.uniform
  rw [sensor_fixed, priced_value, sensor_efficient.1, FinDist.expect_const] at h
  simp only [kl, sub_self, mul_zero, Finset.sum_const_zero] at h
  linarith

/-- With loss c per mistake and a one-time acquisition fee, every blind randomized
forecast breaks even with the sensor at exactly c/4. -/
theorem buy_iff (blind : FinDist Bool) (c fee : ℝ) :
    fee + c * average FinDist.uniform miss sensor ≤
      c * average FinDist.uniform miss (fun _ ↦ blind) ↔ fee ≤ c / 4 := by
  have hb : average FinDist.uniform miss (fun _ ↦ blind) = 1 / 2 := by
    have ht := blind.sum_one
    rw [Fintype.sum_bool, FinDist.pmf_eq_coe, FinDist.pmf_eq_coe] at ht
    norm_num [average, FinDist.uniform_pmf, Fintype.sum_bool, miss]
    linarith
  rw [hb, sensor_efficient.1]
  constructor <;> intro h <;> linarith

end MathEconLib.Examples.ForecastSensor
