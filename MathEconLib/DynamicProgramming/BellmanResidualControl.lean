/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanRewardChambers
import Mathlib.Tactic.Ring

/-!
# Canonical residual control

Recenter the reward by a trial continuation table. The optimal error then obeys the original
Bellman recursion in translated coordinates, with the residual minus each action gap as its
reward. The same transformation preserves the entire policy ordering.

The optimum-centered reward table is a complete invariant under potential-based reward shifts
for fixed menus and transitions. This packages classical reward shaping (Ng, Harada and
Russell, 1999) as a compositional interface with the existing reward-chamber API.

## Tags

Bellman equation, residual certificate, potential-based reward shaping, policy invariance
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- The reward is the one-step error after taking an action at a trial continuation. -/
def recenter (β : ℝ≥0) (v : S → ℝ) : FiniteMarkovDecisionProblem S A :=
  D.replaceReward fun s a ↦ D.objective β v s a - v s

/-- The exact coordinate transport before taking maxima. -/
theorem recenter_objective (β : ℝ≥0) (v w : S → ℝ) (s : S) (a : A) :
    (D.recenter β v).objective β w s a =
      D.objective β (fun t ↦ v t + w t) s a - v s := by
  have hx := D.expectedContinuation_affine v w 1 s a
  simp only [one_mul] at hx
  change D.reward s a + (β : ℝ) * D.expectedContinuation v s a - v s +
    (β : ℝ) * D.expectedContinuation w s a =
      D.reward s a + (β : ℝ) * D.expectedContinuation (fun t ↦ v t + w t) s a - v s
  rw [hx]
  ring

/-- Recentered one-step optimum is exactly the translated original operator. -/
theorem recenter_bellman (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    (D.recenter β v).bellman β w s =
      D.bellman β (fun t ↦ v t + w t) s - v s := by
  obtain ⟨a, ha, haeq⟩ := D.exists_bellman_eq β (fun t ↦ v t + w t) s
  obtain ⟨b, hb, hbeq⟩ := (D.recenter β v).exists_bellman_eq β w s
  apply le_antisymm
  · rw [hbeq, D.recenter_objective]
    exact sub_le_sub_right (D.objective_le_bellman β _ s hb) _
  · rw [haeq, ← D.recenter_objective]
    exact (D.recenter β v).objective_le_bellman β w s ha

/-- Every action gap, including ties, is invariant under the coordinate transport. -/
theorem recenter_actionGap (β : ℝ≥0) (v w : S → ℝ) (s : S) (a : A) :
    (D.recenter β v).bellman β w s - (D.recenter β v).objective β w s a =
      D.bellman β (fun t ↦ v t + w t) s - D.objective β (fun t ↦ v t + w t) s a := by
  rw [D.recenter_bellman, D.recenter_objective]
  ring

/-- The residual reward charges the local gap instead of flattening the residual to a norm. -/
theorem recenter_reward_eq_residual_sub_gap (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) :
    (D.recenter β v).reward s a =
      (D.bellman β v s - v s) - (D.bellman β v s - D.objective β v s a) := by
  change D.objective β v s a - v s = _
  ring

/-- The optimal-control error itself is the fixed point of the recentered model. -/
theorem recenter_optimalValue (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    (D.recenter β v).optimalValue β hβ = fun s ↦ D.optimalValue β hβ s - v s := by
  symm
  apply (D.recenter β v).eq_optimalValue β hβ
  funext s
  rw [D.recenter_bellman]
  have hv : (fun t ↦ v t + (D.optimalValue β hβ t - v t)) = D.optimalValue β hβ := by
    funext t
    ring
  rw [hv, D.bellman_optimalValue]

/-- The fixed-policy error is the corresponding linear specialization. -/
theorem recenter_policyValue (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (π : S → A) :
    (D.recenter β v).policyValue π β hβ = fun s ↦ D.policyValue π β hβ s - v s := by
  symm
  apply (D.recenter β v).eq_policyValue π β hβ
  funext s
  change (D.recenter β v).objective β (fun t ↦ D.policyValue π β hβ t - v t) s (π s) = _
  rw [D.recenter_objective]
  have hv : (fun t ↦ v t + (D.policyValue π β hβ t - v t)) = D.policyValue π β hβ := by
    funext t
    ring
  rw [hv]
  have hf := congrFun (D.policyOperator_policyValue π β hβ) s
  change D.objective β (D.policyValue π β hβ) s (π s) = D.policyValue π β hβ s at hf
  rw [hf]

/-- All stationary policies keep their optimality status, not merely one chosen greedy policy. -/
theorem recenter_policyOptimal_iff (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (π : S → A) :
    (D.recenter β v).policyValue π β hβ = (D.recenter β v).optimalValue β hβ ↔
      D.policyValue π β hβ = D.optimalValue β hβ := by
  rw [D.recenter_policyValue, D.recenter_optimalValue]
  constructor
  · intro h
    funext s
    have hs := congrFun h s
    linarith only [hs]
  · intro h
    rw [h]

/-- Upper certify the error at each state through every feasible recentered action. -/
theorem recenter_error_le_of_action_upper (β : ℝ≥0) (hβ : β < 1)
    (v u : S → ℝ)
    (h : ∀ s a, a ∈ D.feasible s → (D.recenter β v).objective β u s a ≤ u s)
    (s : S) : D.optimalValue β hβ s - v s ≤ u s := by
  let R := D.recenter β v
  obtain ⟨π, hπ, hopt⟩ := R.exists_optimal_policy β hβ
  have hb : ∀ t, R.policyOperator π β u t ≤ u t := fun t ↦ h t (π t) (hπ t)
  have hle := R.policyValue_le_of_policyOperator_le π β hβ hb s
  rw [hopt, D.recenter_optimalValue β hβ v] at hle
  exact hle

/-- Lower certify the error by exhibiting one feasible recentered action per state. -/
theorem recenter_error_ge_of_action_lower (β : ℝ≥0) (hβ : β < 1)
    (v l : S → ℝ)
    (h : ∀ s, ∃ a ∈ D.feasible s, l s ≤ (D.recenter β v).objective β l s a)
    (s : S) : l s ≤ D.optimalValue β hβ s - v s := by
  let R := D.recenter β v
  let π := R.greedyPolicy β l
  have hb : ∀ t, l t ≤ R.policyOperator π β l t := by
    intro t
    obtain ⟨a, ha, hle⟩ := h t
    rw [show R.policyOperator π β l = R.bellman β l from R.policyOperator_greedyPolicy β l]
    exact hle.trans (R.objective_le_bellman β l t ha)
  have hl := (R.le_policyValue_of_le_policyOperator π β hβ hb s).trans
    (R.policyValue_le_optimalValue (R.greedyPolicy_feasible β l) β hβ s)
  rw [D.recenter_optimalValue β hβ v] at hl
  exact hl

/-- Two successive coordinate shifts simply add their potentials. -/
theorem recenter_compose_reward (β : ℝ≥0) (v w : S → ℝ) (s : S) (a : A) :
    ((D.recenter β v).recenter β w).reward s a =
      (D.recenter β (fun t ↦ v t + w t)).reward s a := by
  change (D.recenter β v).objective β w s a - w s =
    D.objective β (fun t ↦ v t + w t) s a - (v s + w s)
  rw [D.recenter_objective]
  ring

/-- The optimum-centered reward field, including all declared actions. -/
noncomputable def canonicalResidualReward (β : ℝ≥0) (hβ : β < 1) : S → A → ℝ :=
  (D.recenter β (D.optimalValue β hβ)).reward

theorem canonicalResidualReward_nonpos (β : ℝ≥0) (hβ : β < 1) (s : S)
    {a : A} (ha : a ∈ D.feasible s) : D.canonicalResidualReward β hβ s a ≤ 0 := by
  change D.objective β (D.optimalValue β hβ) s a - D.optimalValue β hβ s ≤ 0
  exact sub_nonpos.mpr ((D.objective_le_bellman β _ s ha).trans_eq
    (congrFun (D.bellman_optimalValue β hβ) s))

/-- The zero entries are exactly the optimal actions, on the feasible menu. -/
theorem canonicalResidualReward_zero_iff (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) :
    D.canonicalResidualReward β hβ s a = 0 ↔
      D.objective β (D.optimalValue β hβ) s a = D.optimalValue β hβ s :=
  sub_eq_zero

theorem canonicalResidualReward_exists_zero (β : ℝ≥0) (hβ : β < 1) (s : S) :
    ∃ a ∈ D.feasible s, D.canonicalResidualReward β hβ s a = 0 := by
  obtain ⟨a, ha, he⟩ := D.exists_bellman_eq β (D.optimalValue β hβ) s
  refine ⟨a, ha, (D.canonicalResidualReward_zero_iff β hβ s a).2 ?_⟩
  exact he.symm.trans (congrFun (D.bellman_optimalValue β hβ) s)

/-- The canonical model has zero optimal value everywhere. -/
theorem canonicalResidual_optimalValue (β : ℝ≥0) (hβ : β < 1) :
    (D.replaceReward (D.canonicalResidualReward β hβ)).optimalValue β hβ = 0 := by
  change (D.recenter β (D.optimalValue β hβ)).optimalValue β hβ = 0
  rw [D.recenter_optimalValue]
  funext s
  simp

/-- The canonical field is invariant under every recentering. -/
theorem canonicalResidualReward_recenter (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    (D.recenter β v).canonicalResidualReward β hβ = D.canonicalResidualReward β hβ := by
  unfold canonicalResidualReward
  rw [D.recenter_optimalValue]
  funext s a
  rw [D.recenter_compose_reward]
  have hv : (fun t ↦ v t + (D.optimalValue β hβ t - v t)) = D.optimalValue β hβ := by
    funext t
    ring
  rw [hv]

/-- For fixed menus and transition probabilities, equality of the entire canonical reward field
is equivalent to a potential shift of the original reward. The statement includes infeasible
actions because the signature retains their declared rewards as well. -/
theorem canonicalResidualReward_eq_iff (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    (D.replaceReward r).canonicalResidualReward β hβ = D.canonicalResidualReward β hβ ↔
      ∃ v : S → ℝ, r = (D.recenter β v).reward := by
  constructor
  · intro h
    let V := D.optimalValue β hβ
    let W := (D.replaceReward r).optimalValue β hβ
    refine ⟨fun s ↦ V s - W s, ?_⟩
    funext s a
    have he := congrFun (congrFun h s) a
    change r s a + (β : ℝ) * D.expectedContinuation W s a - W s =
      D.reward s a + (β : ℝ) * D.expectedContinuation V s a - V s at he
    change r s a = D.reward s a +
      (β : ℝ) * D.expectedContinuation (fun t ↦ V t - W t) s a - (V s - W s)
    have hx : D.expectedContinuation (fun t ↦ V t - W t) s a =
        D.expectedContinuation V s a - D.expectedContinuation W s a := by
      unfold expectedContinuation
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hx]
    linarith only [he]
  · rintro ⟨v, hv⟩
    have hd : D.replaceReward r = D.recenter β v := by
      change D.replaceReward r = D.replaceReward (fun s a ↦ D.objective β v s a - v s)
      exact congrArg D.replaceReward hv
    rw [hd, D.canonicalResidualReward_recenter]

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
