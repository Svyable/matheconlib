/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanOperator
import Mathlib.Tactic.LinearCombination

/-!
# Exact affine reward sensitivity and stationary policy chambers

A reward parameter may change the optimal policy discontinuously even when
the value is continuous. For a fixed transition kernel and a fixed stationary
policy, the value is affine in an affine reward parameter. Consequently the
exact set of parameters at which a policy is optimal is the intersection of
one-step affine inequalities, including ties. Only two policy evaluations are
needed, not a new Bellman solve for each parameter.

This is a finite discounted specialization of classical policy-evaluation and
parametric optimization principles, not a priority claim. It reuses
`FiniteMarkovDecisionProblem` and its existing existence and uniqueness API.
Potential consumers: issue #459 (finite policy verification), #1031
(comparative statics/duality), and #945/#946 (childcare reservation fees and
dynamic costs). In each case the price or reward direction must leave
transition probabilities and feasibility unchanged.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- Change rewards only, keeping feasibility and the transition law. -/
def replaceReward (r : S → A → ℝ) : FiniteMarkovDecisionProblem S A :=
  { D with reward := r }

/-- A one-dimensional affine perturbation of stage rewards. -/
def affineReward (g : S → A → ℝ) (θ : ℝ) : FiniteMarkovDecisionProblem S A :=
  D.replaceReward (fun s a => D.reward s a + θ * g s a)

theorem expectedContinuation_affine (v w : S → ℝ) (θ : ℝ) (s : S) (a : A) :
    D.expectedContinuation (fun t => v t + θ * w t) s a =
      D.expectedContinuation v s a + θ * D.expectedContinuation w s a := by
  unfold expectedContinuation
  calc
    _ = ∑ t, (D.transitionProb s a t * v t + θ * (D.transitionProb s a t * w t)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem affineReward_objective (g : S → A → ℝ) (θ : ℝ) (β : ℝ≥0)
    (v w : S → ℝ) (s : S) (a : A) :
    (D.affineReward g θ).objective β (fun t => v t + θ * w t) s a =
      D.objective β v s a + θ * (D.replaceReward g).objective β w s a := by
  change D.reward s a + θ * g s a + (β : ℝ) *
    D.expectedContinuation (fun t => v t + θ * w t) s a =
      D.reward s a + (β : ℝ) * D.expectedContinuation v s a +
        θ * (g s a + (β : ℝ) * D.expectedContinuation w s a)
  rw [D.expectedContinuation_affine]
  ring

/-- Exactly two evaluations determine the value of a fixed policy over
the whole reward line. No optimal-policy regularity is required. -/
theorem policyValue_affineReward (g : S → A → ℝ) (θ : ℝ) (π : S → A)
    (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ =
      fun s => D.policyValue π β hβ s +
        θ * (D.replaceReward g).policyValue π β hβ s := by
  symm
  apply (D.affineReward g θ).eq_policyValue π β hβ
  funext s
  change (D.affineReward g θ).objective β
    (fun t => D.policyValue π β hβ t + θ * (D.replaceReward g).policyValue π β hβ t)
    s (π s) = _
  rw [D.affineReward_objective]
  have h1 := congrFun (D.policyOperator_policyValue π β hβ) s
  have h2 := congrFun ((D.replaceReward g).policyOperator_policyValue π β hβ) s
  change D.objective β (D.policyValue π β hβ) s (π s) =
    D.policyValue π β hβ s at h1
  change (D.replaceReward g).objective β ((D.replaceReward g).policyValue π β hβ)
    s (π s) = (D.replaceReward g).policyValue π β hβ s at h2
  rw [h1, h2]

/-- Exact one-step test for global stationary optimality. -/
theorem policyValue_eq_optimalValue_iff_oneStep {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) :
    D.policyValue π β hβ = D.optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        D.objective β (D.policyValue π β hβ) s a ≤ D.policyValue π β hβ s := by
  constructor
  · intro h s a ha
    rw [h]
    calc
      _ ≤ D.bellman β (D.optimalValue β hβ) s :=
        D.objective_le_bellman β _ s ha
      _ = _ := congrFun (D.bellman_optimalValue β hβ) s
  · intro h
    apply D.eq_optimalValue β hβ
    funext s
    have hπfix := congrFun (D.policyOperator_policyValue π β hβ) s
    change D.objective β (D.policyValue π β hβ) s (π s) =
      D.policyValue π β hβ s at hπfix
    rw [← hπfix]
    apply D.bellman_eq_of_isMax β _ s (hπ s)
    intro a ha
    rw [hπfix]
    exact h s a ha

/-- The one-step advantage of retaining the policy rather than using an
alternative action, evaluated at the policy's own value. -/
noncomputable def policyGap (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) : ℝ :=
  D.policyValue π β hβ s - D.objective β (D.policyValue π β hβ) s a

/-- Exact policy chamber: all feasible one-step inequalities are affine
in the perturbation, even when the optimal policy switches at a boundary. -/
theorem affineReward_policy_optimal_iff (g : S → A → ℝ) (θ : ℝ)
    {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ = (D.affineReward g θ).optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        0 ≤ D.policyGap π β hβ s a + θ * (D.replaceReward g).policyGap π β hβ s a := by
  rw [(D.affineReward g θ).policyValue_eq_optimalValue_iff_oneStep hπ β hβ]
  rw [D.policyValue_affineReward]
  constructor
  · intro h s a ha
    have hs := h s a ha
    change (D.affineReward g θ).objective β
      (fun t => D.policyValue π β hβ t + θ * (D.replaceReward g).policyValue π β hβ t)
      s a ≤ _ at hs
    rw [D.affineReward_objective] at hs
    unfold policyGap
    linarith
  · intro h s a ha
    have hs := h s a ha
    change a ∈ D.feasible s at ha
    change (D.affineReward g θ).objective β
      (fun t => D.policyValue π β hβ t + θ * (D.replaceReward g).policyValue π β hβ t)
      s a ≤ _
    rw [D.affineReward_objective]
    unfold policyGap at hs
    linarith

/-- For a policy that is optimal at zero, only negative direction gaps
can cause a switch on the nonnegative half-line. This is an exact set of
ratio tests, not a conservative norm bound. -/
theorem affineReward_nonneg_switch_iff (g : S → A → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1)
    (hbase : D.policyValue π β hβ = D.optimalValue β hβ) :
    (D.affineReward g θ).policyValue π β hβ = (D.affineReward g θ).optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        (D.replaceReward g).policyGap π β hβ s a < 0 →
        θ ≤ D.policyGap π β hβ s a / (-(D.replaceReward g).policyGap π β hβ s a) := by
  rw [D.affineReward_policy_optimal_iff g θ hπ β hβ]
  have hb s a (ha : a ∈ D.feasible s) : 0 ≤ D.policyGap π β hβ s a :=
    sub_nonneg.mpr ((D.policyValue_eq_optimalValue_iff_oneStep hπ β hβ).mp hbase s a ha)
  constructor
  · intro h s a ha hn
    apply (le_div_iff₀ (neg_pos.mpr hn)).mpr
    have hh := h s a ha
    linarith
  · intro h s a ha
    by_cases hn : (D.replaceReward g).policyGap π β hβ s a < 0
    · have hh := (le_div_iff₀ (neg_pos.mpr hn)).mp (h s a ha hn)
      linarith
    · exact add_nonneg (hb s a ha) (mul_nonneg hθ (le_of_not_gt hn))

/-- A stationary policy which is optimal at both ends of a reward segment
is optimal everywhere inside it. -/
theorem affineReward_policy_segment (g : S → A → ℝ) (x y t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1)
    (hx : (D.affineReward g x).policyValue π β hβ = (D.affineReward g x).optimalValue β hβ)
    (hy : (D.affineReward g y).policyValue π β hβ = (D.affineReward g y).optimalValue β hβ) :
    (D.affineReward g ((1-t)*x+t*y)).policyValue π β hβ =
      (D.affineReward g ((1-t)*x+t*y)).optimalValue β hβ := by
  apply (D.affineReward_policy_optimal_iff g _ hπ β hβ).mpr
  intro s a ha
  have hx' := (D.affineReward_policy_optimal_iff g x hπ β hβ).mp hx s a ha
  have hy' := (D.affineReward_policy_optimal_iff g y hπ β hβ).mp hy s a ha
  have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx') (mul_nonneg ht hy')
  nlinarith

/-- The optimal value is convex along every affine reward line. This
uses the existing optimal stationary policy theorem, not a new API. -/
theorem affineReward_optimalValue_convex (g : S → A → ℝ) (x y t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    (D.affineReward g ((1-t)*x+t*y)).optimalValue β hβ s ≤
      (1-t)*(D.affineReward g x).optimalValue β hβ s +
        t*(D.affineReward g y).optimalValue β hβ s := by
  obtain ⟨π,hπ,hopt⟩ := (D.affineReward g ((1-t)*x+t*y)).exists_optimal_policy β hβ
  rw [← hopt]
  have hx := (D.affineReward g x).policyValue_le_optimalValue (π:=π) hπ β hβ s
  have hy := (D.affineReward g y).policyValue_le_optimalValue (π:=π) hπ β hβ s
  have h := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hy ht)
  rw [D.policyValue_affineReward g x, D.policyValue_affineReward g y] at h
  rw [D.policyValue_affineReward]
  linarith

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
