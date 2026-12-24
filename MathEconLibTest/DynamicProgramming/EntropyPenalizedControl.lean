/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact two-state regression for the distortion premium.

States are `Bool`. Both reference rows are `μ = (1/3, 2/3)` on `(true, false)`, the penalty
parameter is `γ = 1` and the discount is `β = 1/2`. The reward is `r = (-log 2, log 2)`.

* `V = r` is the robust value, because `E_μ exp(-V) = 1/3 · 2 + 2/3 · 1/2 = 1`.
* The Gibbs row is `q* = (2/3, 1/3)` at both states. It attains `V`.
* The undistorted reference `μ` is not optimal: `KL(μ ‖ q*) = log 2 / 3` at both states, and its
  exact cost is `(1/γ) Σₜ βᵗ⁺¹ · log 2 / 3 = log 2 / 3`. The upper certificate is attained.
* A distortion that charges a state the reference never visits has infinite premium. -/

open MathEconLib.Probability
open MathEconLib.Decision
open MathEconLib.DynamicProgramming.RectangularRobustEvaluation
open MathEconLib.DynamicProgramming.EntropyPenalizedControl
open scoped NNReal ENNReal

set_option linter.privateModule false

noncomputable section

namespace MathEconLibTest.EntropyPenalizedControl

private def μ : FinDist Bool :=
  ⟨fun b ↦ if b then 1 / 3 else 2 / 3,
    fun b ↦ by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩

private theorem μ_true : μ.pmf true = 1 / 3 := rfl
private theorem μ_false : μ.pmf false = 2 / 3 := rfl

private def P (_ : Bool) : FinDist Bool := μ
private def V (s : Bool) : ℝ := if s then -Real.log 2 else Real.log 2
private def β : ℝ≥0 := 1 / 2

private theorem β_coe : (β : ℝ) = 1 / 2 := by simp [β]
private theorem hβ : β < 1 := by rw [← NNReal.coe_lt_coe, β_coe]; norm_num
private theorem hβ0 : 0 < β := by rw [← NNReal.coe_pos, β_coe]; norm_num
private theorem hγ : (0 : ℝ) < 1 := one_pos

private theorem exp_neg_V_true : Real.exp (-1 * V true) = 2 := by
  simp [V, Real.exp_log]

private theorem exp_neg_V_false : Real.exp (-1 * V false) = 1 / 2 := by
  simp [V, Real.exp_neg, Real.exp_log]

/-- The exponential moment of the reference row at `V` is exactly one. -/
private theorem moment_eq_one : μ.expect (fun a ↦ Real.exp (-1 * V a)) = 1 := by
  rw [FinDist.expect_eq_sum, Fintype.sum_bool, smul_eq_mul, smul_eq_mul, μ_true, μ_false,
    exp_neg_V_true, exp_neg_V_false]
  norm_num

private theorem robustStep_V : robustStep P V 1 β V = V := by
  funext s
  simp only [robustStep, P, entropicCE, moment_eq_one, Real.log_one, neg_zero, zero_div, mul_zero,
    add_zero]

/-- `V` is the robust value of the example. -/
private theorem robustValue_eq : robustValue P V β hγ hβ = V :=
  (eq_robustValue P V β hγ hβ robustStep_V).symm

private theorem gibbs_true (s : Bool) : (gibbsRow P 1 V s).pmf true = 2 / 3 := by
  rw [gibbsRow, FinDist.tilt_pmf]
  simp only [P]
  rw [moment_eq_one, μ_true, exp_neg_V_true]
  norm_num

private theorem gibbs_false (s : Bool) : (gibbsRow P 1 V s).pmf false = 1 / 3 := by
  rw [gibbsRow, FinDist.tilt_pmf]
  simp only [P]
  rw [moment_eq_one, μ_false, exp_neg_V_false]
  norm_num

/-- The Gibbs row `q* = (2/3, 1/3)` attains the robust value exactly. -/
example : distortionValue P (gibbsRow P 1 V) (gibbsRow_isSupported P 1 V) V 1 β hβ = V := by
  have h := distortionValue_gibbsRow P V β hγ hβ
  rw [robustValue_eq] at h
  exact h

/-! ### The undistorted reference row is a nonoptimal distortion -/

private theorem hq : IsSupported P P := fun _ ↦ subset_rfl

private theorem kl_self (s : Bool) : FinDist.klDivReal (P s) (P s) (hq s) = 0 :=
  (FinDist.klDivReal_eq_zero_iff _ _ _).2 rfl

private def c : ℝ := Real.log 2 / 3

private theorem rowStep_shift :
    rowStep P (penalizedReward P P hq V 1 β) (β : ℝ) (fun s ↦ V s + c) = fun s ↦ V s + c := by
  funext s
  simp only [rowStep, penalizedReward, kl_self, zero_div, mul_zero, add_zero, β_coe]
  rw [FinDist.expect_eq_sum, Fintype.sum_bool, smul_eq_mul, smul_eq_mul]
  simp only [P, μ_true, μ_false, V, c]
  cases s <;> simp <;> ring

/-- Exact value of the undistorted row: it pays `log 2 / 3` above the robust value. -/
private theorem distortionValue_reference (s : Bool) :
    distortionValue P P hq V 1 β hβ s = V s + c := by
  have h := eq_rowValue β P (penalizedReward P P hq V 1 β) hβ rowStep_shift
  exact (congrFun h s).symm

/-- Its Gibbs gap is `KL(μ ‖ q*) = log 2 / 3` at every state. -/
private theorem gibbsGap_reference (s : Bool) : gibbsGap P P hq 1 V s = c := by
  unfold gibbsGap
  rw [div_one]
  change ∑ a, (P s).pmf a * Real.log ((P s).pmf a / (gibbsRow P 1 V s).pmf a) = c
  rw [Fintype.sum_bool, gibbs_true, gibbs_false]
  simp only [P, μ_true, μ_false, c]
  have h1 : (1 / 3 : ℝ) / (2 / 3) = (2 : ℝ)⁻¹ := by norm_num
  have h2 : (2 / 3 : ℝ) / (1 / 3) = 2 := by norm_num
  rw [h1, h2, Real.log_inv]
  ring

private theorem transport_pow_const (n : ℕ) (a : ℝ) :
    (transport P ^ n) (fun _ ↦ a) = fun _ ↦ a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change transport P ((transport P ^ n) (fun _ : Bool ↦ a)) = fun _ : Bool ↦ a
    rw [ih]
    funext s
    exact FinDist.expect_const (P s) a

/-- The exact distortion-premium identity, evaluated: `J_μ − V = Σₜ (1/2)ᵗ⁺¹ · log 2 / 3`. -/
example (s : Bool) :
    distortionValue P P hq V 1 β hβ s - V s = ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * c := by
  have h := distortionValue_sub_eq_tsum P V β hγ hβ P hq s
  rw [robustValue_eq] at h
  rw [h]
  congr 1
  funext t
  rw [β_coe, show gibbsGap P P hq 1 V = fun _ ↦ c from funext gibbsGap_reference,
    transport_pow_const]

/-- The series sums to `log 2 / 3`, matching the direct evaluation. -/
example : ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * c = c := by
  have h := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * c = (1 / 2 * c) * ∑' t : ℕ, (1 / 2 : ℝ) ^ t := by
        rw [← tsum_mul_left]; congr 1; funext t; ring
    _ = c := by rw [h]; ring

/-- The upper certificate `β M / (1 - β)` is attained here, with `M = log 2 / 3`. -/
example (s : Bool) :
    distortionValue P P hq V 1 β hβ s - V s ≤ (β : ℝ) * c / (1 - (β : ℝ)) := by
  have h := distortionValue_sub_le P V β hγ hβ P hq (M := c)
    (fun t ↦ by rw [robustValue_eq, gibbsGap_reference]) s
  rwa [robustValue_eq] at h

example (s : Bool) : distortionValue P P hq V 1 β hβ s - V s = (β : ℝ) * c / (1 - (β : ℝ)) := by
  rw [distortionValue_reference, β_coe]
  ring

/-- The one-step lower certificate `β · KL(μ ‖ q*)` is strict here. -/
example (s : Bool) : (β : ℝ) * gibbsGap P P hq 1 V s < distortionValue P P hq V 1 β hβ s - V s := by
  rw [gibbsGap_reference, distortionValue_reference, β_coe]
  have : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  linarith

/-- The reference row is therefore not the Gibbs row. -/
example : P ≠ gibbsRow P 1 (robustValue P V β hγ hβ) := by
  intro h
  have h' := (distortionValue_eq_robustValue_iff P V β hγ hβ hβ0 P hq).2 h
  have := congrFun h' true
  rw [robustValue_eq, distortionValue_reference] at this
  have : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  linarith

/-! ### Off-support distortions cost infinity -/

private def P₀ (_ : Bool) : FinDist Bool := FinDist.pure false
private def q₀ (_ : Bool) : FinDist Bool := FinDist.pure true

private theorem not_supported (s : Bool) : ¬ (q₀ s).support ⊆ (P₀ s).support := by
  intro h
  have hmem : true ∈ (q₀ s).support := by
    rw [FinDist.mem_support]
    simp [q₀]
  have := (FinDist.mem_support _).1 (h hmem)
  simp [P₀] at this

example (v : Bool → ℝ) (s : Bool) : distortionPremium P₀ q₀ 1 β v s = ⊤ :=
  distortionPremium_eq_top_self P₀ β hβ0 q₀ v (not_supported s)

/-- Supported distortions have finite premium equal to their exact excess cost. -/
example (s : Bool) :
    distortionPremium P P 1 β (robustValue P V β hγ hβ) s = ENNReal.ofReal c := by
  rw [distortionPremium_eq_ofReal P V β hγ hβ P hq s, robustValue_eq, distortionValue_reference]
  ring_nf

end MathEconLibTest.EntropyPenalizedControl

/-! Public-import pins. -/

#check @MathEconLib.DynamicProgramming.EntropyPenalizedControl.robustStep_contractingWith
#check @MathEconLib.DynamicProgramming.EntropyPenalizedControl.rowStep_gibbsRow_eq_robustStep
#check @MathEconLib.DynamicProgramming.EntropyPenalizedControl.hasSum_distortionValue_sub
#check @MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionPremium_eq_top

#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.robustStep_contractingWith
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionValue_gibbsRow
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.robustValue_le_distortionValue
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.hasSum_distortionValue_sub
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionValue_sub_le
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionValue_eq_robustValue_iff
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionPremium_eq_ofReal
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.distortionPremium_eq_top
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.gibbsPolicyIteration_spec
#print axioms MathEconLib.DynamicProgramming.EntropyPenalizedControl.norm_gibbsPolicyIteration_sub_le
