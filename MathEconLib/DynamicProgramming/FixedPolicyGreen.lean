/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.FixedPolicy
public import MathEconLib.Probability.FinDist.TotalVariation
public import Mathlib.Algebra.Module.LinearMap.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact state-specific residual sensitivity under a fixed policy

The shared FixedPolicy evaluator is linear and positive in its reward input. Its
indicator-reward values are the entries of a discounted Green response. The same
native FinDist carrier represents the normalized discounted occupancy rows.

For heterogeneous error tolerances, the exact worst-case contrast between two
states is the weighted L1 distance of these Green rows. The sign corner is
attainable even when the original reward is fixed: evaluate the modified reward
R-r to construct a trial table having precisely residual r. This is not a
reoptimizing Bellman or stationary-deviation theorem.

Classical discounted Markov reward evaluation and occupancy; Puterman (1994),
Markov Decision Processes, Ch. 6. The shared evaluator follows Bo Cowgill's
#1112 design and the fixed-policy proof reuse from #1023 and fork #252.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal BigOperators

namespace MathEconLib.DynamicProgramming.FixedPolicy

variable {S : Type*} [Fintype S]
variable (K : S → FinDist S) (β : ℝ≥0) (hβ : β < 1)

/-- Evaluation is additive in the reward, with the transition law held fixed. -/
theorem value_add (R Q : S → ℝ) :
    value (R + Q) K β hβ = value R K β hβ + value Q K β hβ := by
  symm
  apply eq_value (R + Q) K β hβ
  funext i
  have hR := congrFun (fixed R K β hβ) i
  have hQ := congrFun (fixed Q K β hβ) i
  simp only [step] at hR hQ
  simp only [step, Pi.add_apply, FinDist.expect_add]
  linear_combination hR + hQ

/-- Scalar multiplication of rewards scales the evaluated value. -/
theorem value_smul (c : ℝ) (R : S → ℝ) :
    value (c • R) K β hβ = c • value R K β hβ := by
  symm
  apply eq_value (c • R) K β hβ
  funext i
  have h := congrFun (fixed R K β hβ) i
  simp only [step] at h
  simp only [step, Pi.smul_apply, FinDist.expect_smul, smul_eq_mul]
  linear_combination c * h

/-- Native real linear map obtained from the same fixed-policy evaluator. -/
def valueLinear : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun R := value R K β hβ
  map_add' := value_add K β hβ
  map_smul' c R := by simpa using value_smul K β hβ c R

/-- Increasing the reward pointwise cannot lower the fixed-policy value. -/
theorem value_reward_mono : Monotone (fun R : S → ℝ ↦ value R K β hβ) := by
  intro R Q h
  apply le_value_of_le_step Q K β hβ
  intro i
  have hR := congrFun (fixed R K β hβ) i
  simp only [step] at hR ⊢
  linarith only [hR, h i]

/-- A constant reward stream has the ordinary discounted annuity value. -/
theorem value_const (c : ℝ) :
    value (fun _ : S ↦ c) K β hβ = fun _ ↦ c / (1 - (β : ℝ)) := by
  symm
  apply eq_value (fun _ ↦ c) K β hβ
  funext i
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  rw [step, FinDist.expect_const]
  field_simp [hp.ne']
  ring

/-- Unit reward paid only in a named state. -/
def rewardIndicator (s : S) : S → ℝ := by
  classical
  exact fun t ↦ if t = s then 1 else 0

/-- Green response to one unit of reward in the indicated destination state. -/
def green (i s : S) : ℝ := value (rewardIndicator s) K β hβ i

theorem green_nonneg (i s : S) : 0 ≤ green K β hβ i s := by
  classical
  have h : (fun _ : S ↦ (0 : ℝ)) ≤ rewardIndicator s := by
    intro t
    simp only [rewardIndicator]
    split <;> norm_num
  have hh := value_reward_mono K β hβ h i
  change value (fun _ : S ↦ (0 : ℝ)) K β hβ i ≤ value (rewardIndicator s) K β hβ i at hh
  rw [value_const K β hβ 0] at hh
  simpa only [zero_div, green] using hh

/-- The same evaluator is represented by its indicator-reward Green rows. -/
theorem value_green_sum (R : S → ℝ) (i : S) :
    value R K β hβ i = ∑ s, green K β hβ i s * R s := by
  classical
  have hR : (∑ s : S, R s • rewardIndicator s) = R := by
    funext t
    simp [Finset.sum_apply, rewardIndicator, Pi.smul_apply, smul_eq_mul, mul_ite]
  calc
    value R K β hβ i = valueLinear K β hβ (∑ s, R s • rewardIndicator s) i := by
      change value R K β hβ i = value (∑ s, R s • rewardIndicator s) K β hβ i
      rw [hR]
    _ = ∑ s, green K β hβ i s * R s := by
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro s _
      change R s * green K β hβ i s = green K β hβ i s * R s
      exact mul_comm _ _

theorem green_sum (i : S) :
    ∑ s, green K β hβ i s = 1 / (1 - (β : ℝ)) := by
  have h := value_green_sum K β hβ (fun _ ↦ 1) i
  rw [value_const K β hβ 1] at h
  simpa only [mul_one] using h.symm

/-- Discount-normalized Green row, as an actual finite probability distribution. -/
def discountedOccupancy (i : S) : FinDist S :=
  ⟨fun s ↦ (1 - (β : ℝ)) * green K β hβ i s,
    ⟨fun s ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hβ.le))
      (green_nonneg K β hβ i s), by
      rw [← Finset.mul_sum, green_sum]
      exact mul_div_cancel₀ 1 (sub_pos.mpr (by exact_mod_cast hβ : (β : ℝ) < 1)).ne'⟩⟩

theorem discountedOccupancy_pmf (i s : S) :
    (discountedOccupancy K β hβ i).pmf s = (1 - (β : ℝ)) * green K β hβ i s := rfl

/-- The value is the normalized occupancy expectation divided by one minus discount. -/
theorem value_eq_occupancy_expect (R : S → ℝ) (i : S) :
    value R K β hβ i = (discountedOccupancy K β hβ i).expect R / (1 - (β : ℝ)) := by
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  rw [value_green_sum, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, discountedOccupancy_pmf, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hp.ne']

/-- Backward resolvent identity directly from the fixed-policy equation. -/
theorem green_backward (i s : S) :
    green K β hβ i s = rewardIndicator s i + (β : ℝ) *
      ∑ t, (K i).pmf t * green K β hβ t s := by
  have h := congrFun (fixed (rewardIndicator s) K β hβ) i
  simpa only [green, step, FinDist.expect_eq_sum, smul_eq_mul] using h.symm

/-- An indicator reward has one-step expectation equal to the named probability. -/
theorem expect_rewardIndicator (p : FinDist S) (s : S) :
    p.expect (rewardIndicator s) = p.pmf s := by
  classical
  simp [FinDist.expect_eq_sum, rewardIndicator, smul_eq_mul, mul_ite]

/-- The forward Green flow follows by evaluating the reward whose fixed point is
the indicator table itself. No path-space Markov law is required. -/
theorem green_forward (i s : S) :
    green K β hβ i s = rewardIndicator s i + (β : ℝ) *
      ∑ t, green K β hβ i t * (K t).pmf s := by
  classical
  let R : S → ℝ := fun t ↦ rewardIndicator s t - (β : ℝ) * (K t).pmf s
  have hf : step R K β (rewardIndicator s) = rewardIndicator s := by
    funext t
    simp only [step, R, expect_rewardIndicator]
    ring
  have h := congrFun (eq_value R K β hβ hf) i
  rw [value_green_sum] at h
  have hδ : ∑ t : S, green K β hβ i t * rewardIndicator s t = green K β hβ i s := by
    simp [rewardIndicator, mul_ite]
  have hsum : ∑ t : S, green K β hβ i t * ((β : ℝ) * (K t).pmf s) =
      (β : ℝ) * ∑ t, green K β hβ i t * (K t).pmf s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [R, mul_sub, Finset.sum_sub_distrib, hδ, hsum] at h
  linarith only [h]

/-- Normalized discounted occupancy obeys exact source-plus-inflow accounting. -/
theorem discountedOccupancy_balance (i s : S) :
    (discountedOccupancy K β hβ i).pmf s =
      (1 - (β : ℝ)) * rewardIndicator s i + (β : ℝ) *
        ∑ t, (discountedOccupancy K β hβ i).pmf t * (K t).pmf s := by
  simp only [discountedOccupancy_pmf, mul_assoc, ← Finset.mul_sum]
  rw [green_forward K β hβ i s]
  ring

/-- Signed Bellman residual of a trial table for the fixed policy. -/
def residual (R v : S → ℝ) : S → ℝ := step R K β v - v

/-- The full approximation error evaluates the signed residual as a reward. -/
theorem value_residual_eq_error (R v : S → ℝ) :
    value (residual K β R v) K β hβ = value R K β hβ - v := by
  symm
  apply eq_value (residual K β R v) K β hβ
  funext i
  have h := congrFun (fixed R K β hβ) i
  simp only [step] at h
  simp only [residual, step, Pi.sub_apply]
  have he : (K i).expect (value R K β hβ - v) =
      (K i).expect (value R K β hβ) - (K i).expect v :=
    FinDist.expect_sub (K i) (value R K β hβ) v
  rw [he]
  linear_combination h

/-- Every residual vector can be realized by a trial table for the same fixed
original reward. There is no need to vary the economic reward to attain bounds. -/
theorem residual_realized (R r : S → ℝ) :
    residual K β R (value (R - r) K β hβ) = r := by
  funext i
  have h := congrFun (fixed (R - r) K β hβ) i
  simp only [step, Pi.sub_apply] at h
  simp only [residual, step, Pi.sub_apply]
  linear_combination h

/-- Exact error at a single state under heterogeneous residual radii. -/
def stateRadius (ε : S → ℝ) (i : S) : ℝ := ∑ s, green K β hβ i s * ε s

/-- Exact error in the difference between two state values. -/
def contrastRadius (ε : S → ℝ) (i j : S) : ℝ :=
  ∑ s, |green K β hβ i s - green K β hβ j s| * ε s

/-- Linear response of the state contrast. -/
theorem value_contrast_sum (r : S → ℝ) (i j : S) :
    value r K β hβ i - value r K β hβ j =
      ∑ s, (green K β hβ i s - green K β hβ j s) * r s := by
  rw [value_green_sum K β hβ r i, value_green_sum K β hβ r j, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A pointwise bound on the signed residual gives the exact Green-weighted error bound. -/
theorem residual_state_bound (R v ε : S → ℝ) (i : S)
    (he : ∀ s, |residual K β R v s| ≤ ε s) :
    |value R K β hβ i - v i| ≤ stateRadius K β hβ ε i := by
  have hh := congrFun (value_residual_eq_error K β hβ R v) i
  change value (residual K β R v) K β hβ i = value R K β hβ i - v i at hh
  rw [← hh, value_green_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (green_nonneg K β hβ i s)]
  exact mul_le_mul_of_nonneg_left (he s) (green_nonneg K β hβ i s)

/-- The single-state bound is attained for the same original reward. -/
theorem residual_state_attains (R ε : S → ℝ) (i : S) (he : ∀ s, 0 ≤ ε s) :
    ∃ v : S → ℝ, (∀ s, |residual K β R v s| ≤ ε s) ∧
      value R K β hβ i - v i = stateRadius K β hβ ε i := by
  let v := value (R - ε) K β hβ
  have hr : residual K β R v = ε := residual_realized K β hβ R ε
  refine ⟨v, ?_, ?_⟩
  · intro s
    rw [hr, abs_of_nonneg (he s)]
  · have hh := congrFun (value_residual_eq_error K β hβ R v) i
    rw [hr, value_green_sum] at hh
    exact hh.symm

/-- Signed corner of a residual box that maximizes the state contrast. -/
def contrastCorner (ε : S → ℝ) (i j : S) (s : S) : ℝ :=
  if 0 ≤ green K β hβ i s - green K β hβ j s then ε s else -ε s

theorem contrastCorner_abs (ε : S → ℝ) (i j s : S) (he : 0 ≤ ε s) :
    |contrastCorner K β hβ ε i j s| = ε s := by
  unfold contrastCorner
  split <;> simp only [abs_neg, abs_of_nonneg he]

theorem contrastCorner_product (ε : S → ℝ) (i j s : S) :
    (green K β hβ i s - green K β hβ j s) * contrastCorner K β hβ ε i j s =
      |green K β hβ i s - green K β hβ j s| * ε s := by
  unfold contrastCorner
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- Difference-of-errors bound, using the entire exact response rather than a global
action-span or norm residual estimate. -/
theorem residual_contrast_bound (R v ε : S → ℝ) (i j : S)
    (he : ∀ s, |residual K β R v s| ≤ ε s) :
    |(value R K β hβ i - v i) - (value R K β hβ j - v j)| ≤
      contrastRadius K β hβ ε i j := by
  have hi := congrFun (value_residual_eq_error K β hβ R v) i
  have hj := congrFun (value_residual_eq_error K β hβ R v) j
  change value (residual K β R v) K β hβ i = value R K β hβ i - v i at hi
  change value (residual K β R v) K β hβ j = value R K β hβ j - v j at hj
  rw [← hi, ← hj, value_contrast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he s) (abs_nonneg _)

/-- The upper contrast bound is attained by a trial vector for the original reward,
including mixed-sign residuals and zero radii. -/
theorem residual_contrast_attains (R ε : S → ℝ) (i j : S) (he : ∀ s, 0 ≤ ε s) :
    ∃ v : S → ℝ, (∀ s, |residual K β R v s| ≤ ε s) ∧
      (value R K β hβ i - v i) - (value R K β hβ j - v j) =
        contrastRadius K β hβ ε i j := by
  let r := contrastCorner K β hβ ε i j
  let v := value (R - r) K β hβ
  have hr : residual K β R v = r := residual_realized K β hβ R r
  refine ⟨v, ?_, ?_⟩
  · intro s
    rw [hr]
    exact (contrastCorner_abs K β hβ ε i j s (he s)).le
  · have hi := congrFun (value_residual_eq_error K β hβ R v) i
    have hj := congrFun (value_residual_eq_error K β hβ R v) j
    change value (residual K β R v) K β hβ i = value R K β hβ i - v i at hi
    change value (residual K β R v) K β hβ j = value R K β hβ j - v j at hj
    rw [← hi, ← hj, hr, value_contrast_sum]
    unfold contrastRadius
    apply Finset.sum_congr rfl
    intro s _
    exact contrastCorner_product K β hβ ε i j s

/-- The exact absolute state-contrast error is a greatest element, not just an upper bound. -/
theorem residual_contrast_isGreatest (R ε : S → ℝ) (i j : S) (he : ∀ s, 0 ≤ ε s) :
    IsGreatest {z : ℝ | ∃ v : S → ℝ, (∀ s, |residual K β R v s| ≤ ε s) ∧
      z = |(value R K β hβ i - v i) - (value R K β hβ j - v j)|}
      (contrastRadius K β hβ ε i j) := by
  obtain ⟨v, hv, ha⟩ := residual_contrast_attains K β hβ R ε i j he
  have hn : 0 ≤ contrastRadius K β hβ ε i j :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (he s)
  refine ⟨⟨v, hv, ?_⟩, ?_⟩
  · rw [ha, abs_of_nonneg hn]
  · intro z hz
    obtain ⟨w, hw, hz'⟩ := hz
    rw [hz']
    exact residual_contrast_bound K β hβ R w ε i j hw

/-- Uniform residual radii reduce exactly to the native total-variation distance
between discounted occupancies, not the TV of one-step transition rows. -/
theorem contrastRadius_uniform_tv (ε : ℝ) (i j : S) :
    contrastRadius K β hβ (fun _ ↦ ε) i j =
      2 * ε * (discountedOccupancy K β hβ i).tv (discountedOccupancy K β hβ j) /
        (1 - (β : ℝ)) := by
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  unfold contrastRadius FinDist.tv
  simp only [discountedOccupancy_pmf, ← mul_sub, abs_mul, abs_of_pos hp,
    ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [hp.ne']

/-- When two current states have the same row, their continuation contributions cancel
exactly. This does not assert equality of their immediate rewards. -/
theorem value_contrast_of_same_row (R : S → ℝ) (i j : S) (hrows : K i = K j) :
    value R K β hβ i - value R K β hβ j = R i - R j := by
  have hi := congrFun (fixed R K β hβ) i
  have hj := congrFun (fixed R K β hβ) j
  simp only [step, hrows] at hi
  simp only [step] at hj
  linarith only [hi, hj]

end MathEconLib.DynamicProgramming.FixedPolicy
