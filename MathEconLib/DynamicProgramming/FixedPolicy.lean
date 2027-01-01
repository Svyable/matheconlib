/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Fixed-policy evaluation on finite probability rows

A reward vector and a row of the existing finite distribution type determine an affine
discounted update. No decision-problem or game carrier is required. Following Bo Cowgill's
[proposal in #1112](https://github.com/matheconlib/matheconlib/issues/1112#issuecomment-8272401631),
this extracts the common fixed-point and residual proofs from #1023 and fork #252.
The value is unnormalized; equality with a particular behavioral payoff is a separate theorem.

The discount is nonnegative, and only the fixed-point theorems require it to be less than one.
Residual bounds are signed: the one-sided bound also applies to negative residuals.
See Puterman (1994), *Markov Decision Processes*, Chapter 6,
<https://doi.org/10.1002/9780470316887>, and Shapley (1953), *Stochastic Games*,
pp. 1098–1099, <https://doi.org/10.1073/pnas.39.10.1095>.
This prototype is for design review; no upstream interface agreement is assumed.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal Filter

namespace MathEconLib.DynamicProgramming.FixedPolicy

variable {S : Type*} [Fintype S]

/-- The affine update for a fixed reward vector and stochastic transition rows. -/
def step (R : S → ℝ) (K : S → FinDist S) (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ :=
  R s + (β : ℝ) * (K s).expect v

variable (R : S → ℝ) (K : S → FinDist S) (β : ℝ≥0)

/-- The update contracts in the finite-state sup norm. -/
theorem contracts (hβ : β < 1) : ContractingWith β (step R K β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, step, step, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  apply FinDist.abs_expect_sub_le_of_forall
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i

/-- The unique unnormalized fixed point of the discounted update. -/
def value (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint _ (contracts R K β hβ)

/-- The value satisfies the fixed-policy equation. -/
theorem fixed (hβ : β < 1) : step R K β (value R K β hβ) = value R K β hβ :=
  (contracts R K β hβ).fixedPoint_isFixedPt

/-- The fixed-policy equation characterizes the value. -/
theorem eq_value (hβ : β < 1) {v : S → ℝ} (hv : step R K β v = v) :
    v = value R K β hβ :=
  (contracts R K β hβ).fixedPoint_unique hv

/-- The full sup-norm residual controls the distance to the fixed point. -/
theorem dist_value_le (hβ : β < 1) (v : S → ℝ) :
    dist v (value R K β hβ) ≤ dist v (step R K β v) / (1 - (β : ℝ)) :=
  (contracts R K β hβ).dist_fixedPoint_le v

/-- Nonnegative discount makes the update monotone. -/
theorem step_mono : Monotone (step R K β) := by
  intro v w h s
  have he := mul_le_mul_of_nonneg_left ((K s).expect_mono v w h) β.coe_nonneg
  simp only [step]
  linarith only [he]

/-- A uniform shift of continuation enters the update discounted. -/
theorem step_add_const (v : S → ℝ) (c : ℝ) :
    step R K β (fun s ↦ v s + c) = fun s ↦ step R K β v s + (β : ℝ) * c := by
  funext s
  have h : (K s).expect (fun s ↦ v s + c) = (K s).expect v + c := by
    rw [show (fun s ↦ v s + c) = v + (fun _ ↦ c) from rfl, FinDist.expect_add,
      FinDist.expect_const]
  simp only [step, h]
  ring

/-- Any supersolution is above the value. -/
theorem value_le_of_step_le (hβ : β < 1) {w : S → ℝ} (h : step R K β w ≤ w) :
    value R K β hβ ≤ w := by
  have ht := (contracts R K β hβ).tendsto_iterate_fixedPoint w
  apply le_of_tendsto ht
  filter_upwards with n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono R K β ih).trans h

/-- Any subsolution is below the value. -/
theorem le_value_of_le_step (hβ : β < 1) {w : S → ℝ} (h : w ≤ step R K β w) :
    w ≤ value R K β hβ := by
  have ht := (contracts R K β hβ).tendsto_iterate_fixedPoint w
  apply ge_of_tendsto ht
  filter_upwards with n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.trans (step_mono R K β ih)

/-- A signed upper bound on one-step residual gives an upper bound on value at every state.
The trial vector need not be a policy value, and the residual bound need not be positive. -/
theorem value_le_add_of_step_le (hβ : β < 1) (v : S → ℝ) {ε : ℝ}
    (h : ∀ s, step R K β v s ≤ v s + ε) (s : S) :
    value R K β hβ s ≤ v s + ε / (1 - (β : ℝ)) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hne : (1 : ℝ) - β ≠ 0 := by linarith
  have hq : (1 - (β : ℝ)) * (ε / (1 - β)) = ε := mul_div_cancel₀ ε hne
  have key : ε + β * (ε / (1 - β)) = ε / (1 - β) := by linear_combination -hq
  have hw : step R K β (fun s ↦ v s + ε / (1 - β)) ≤
      fun s ↦ v s + ε / (1 - β) := by
    rw [step_add_const R K β v]
    intro t
    change step R K β v t + β * (ε / (1 - β)) ≤ v t + ε / (1 - β)
    linarith only [h t, key]
  exact value_le_of_step_le R K β hβ hw s

/-- A signed lower residual bound gives the companion lower certificate. -/
theorem add_le_value_of_le_step (hβ : β < 1) (v : S → ℝ) {ε : ℝ}
    (h : ∀ s, v s + ε ≤ step R K β v s) (s : S) :
    v s + ε / (1 - (β : ℝ)) ≤ value R K β hβ s := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hne : (1 : ℝ) - β ≠ 0 := by linarith
  have hq : (1 - (β : ℝ)) * (ε / (1 - β)) = ε := mul_div_cancel₀ ε hne
  have key : ε + β * (ε / (1 - β)) = ε / (1 - β) := by linear_combination -hq
  have hw : (fun s ↦ v s + ε / (1 - β)) ≤
      step R K β (fun s ↦ v s + ε / (1 - β)) := by
    rw [step_add_const R K β v]
    intro t
    change v t + ε / (1 - β) ≤ step R K β v t + β * (ε / (1 - β))
    linarith only [h t, key]
  exact le_value_of_le_step R K β hβ hw s

end MathEconLib.DynamicProgramming.FixedPolicy
