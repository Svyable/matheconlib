/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanRewardChambers

/-!
# Exact stationary policy polyhedra for multiple reward instruments

When several fiscal or contractual instruments move rewards affinely but leave
the feasible menus and transition law fixed, one base policy evaluation and
one evaluation per instrument determine the complete region where a stationary
policy is optimal. It is an intersection of finitely many closed halfspaces.
No differentiability or unique maximizing action is assumed.

This is the finite-dimensional composition of the scalar reward chamber API,
not a novelty claim. In particular, simultaneous subsidies and prices can
change policy at a boundary even if either isolated change preserves it.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A I : Type*} [Fintype S] [Fintype I] (D : FiniteMarkovDecisionProblem S A)

/-- Several reward instruments with the same feasible menus and transition law. -/
def multiReward (g : I → S → A → ℝ) (θ : I → ℝ) : FiniteMarkovDecisionProblem S A :=
  D.replaceReward (fun s a => D.reward s a + ∑ i, θ i * g i s a)

theorem expectedContinuation_instruments (v : S → ℝ) (w : I → S → ℝ)
    (θ : I → ℝ) (s : S) (a : A) :
    D.expectedContinuation (fun t => v t + ∑ i, θ i * w i t) s a =
      D.expectedContinuation v s a + ∑ i, θ i * D.expectedContinuation (w i) s a := by
  unfold expectedContinuation
  have h : (∑ t, D.transitionProb s a t * (∑ i, θ i * w i t)) =
      ∑ i, θ i * (∑ t, D.transitionProb s a t * w i t) := by
    calc
      _ = ∑ t, ∑ i, θ i * (D.transitionProb s a t * w i t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ t, θ i * (D.transitionProb s a t * w i t) := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h]

theorem multiReward_objective (g : I → S → A → ℝ) (θ : I → ℝ) (β : ℝ≥0)
    (v : S → ℝ) (w : I → S → ℝ) (s : S) (a : A) :
    (D.multiReward g θ).objective β (fun t => v t + ∑ i, θ i * w i t) s a =
      D.objective β v s a +
        ∑ i, θ i * (D.replaceReward (g i)).objective β (w i) s a := by
  change D.reward s a + (∑ i, θ i * g i s a) +
    (β : ℝ) * D.expectedContinuation (fun t => v t + ∑ i, θ i * w i t) s a =
      D.reward s a + (β : ℝ) * D.expectedContinuation v s a +
        ∑ i, θ i * (g i s a + (β : ℝ) * D.expectedContinuation (w i) s a)
  rw [D.expectedContinuation_instruments]
  have h : (∑ i, θ i * (g i s a + (β : ℝ) * D.expectedContinuation (w i) s a)) =
      (∑ i, θ i * g i s a) +
        (β : ℝ) * (∑ i, θ i * D.expectedContinuation (w i) s a) := by
    rw [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

/-- The affine decomposition is exact for any finite instrument type,
including the empty family, and for arbitrary signed coefficients. -/
theorem policyValue_multiReward (g : I → S → A → ℝ) (θ : I → ℝ) (π : S → A)
    (β : ℝ≥0) (hβ : β < 1) :
    (D.multiReward g θ).policyValue π β hβ =
      fun s => D.policyValue π β hβ s +
        ∑ i, θ i * (D.replaceReward (g i)).policyValue π β hβ s := by
  symm
  apply (D.multiReward g θ).eq_policyValue π β hβ
  funext s
  change (D.multiReward g θ).objective β
      (fun t => D.policyValue π β hβ t +
        ∑ i, θ i * (D.replaceReward (g i)).policyValue π β hβ t) s (π s) = _
  rw [D.multiReward_objective]
  have hbase := congrFun (D.policyOperator_policyValue π β hβ) s
  change D.objective β (D.policyValue π β hβ) s (π s) =
    D.policyValue π β hβ s at hbase
  have hdir (i : I) := congrFun ((D.replaceReward (g i)).policyOperator_policyValue π β hβ) s
  have he (i : I) :
      (D.replaceReward (g i)).objective β ((D.replaceReward (g i)).policyValue π β hβ)
        s (π s) = (D.replaceReward (g i)).policyValue π β hβ s := hdir i
  simp only [hbase, he]

theorem policyGap_multiReward (g : I → S → A → ℝ) (θ : I → ℝ) (π : S → A)
    (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) :
    (D.multiReward g θ).policyGap π β hβ s a =
      D.policyGap π β hβ s a + ∑ i, θ i * (D.replaceReward (g i)).policyGap π β hβ s a := by
  unfold policyGap
  rw [D.policyValue_multiReward, D.multiReward_objective]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Exact optimality polyhedron: intersection of the closed halfspaces
given by feasible one-step deviations. -/
theorem multiReward_policy_optimal_iff (g : I → S → A → ℝ) (θ : I → ℝ)
    {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    (D.multiReward g θ).policyValue π β hβ = (D.multiReward g θ).optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        0 ≤ D.policyGap π β hβ s a +
          ∑ i, θ i * (D.replaceReward (g i)).policyGap π β hβ s a := by
  rw [(D.multiReward g θ).policyValue_eq_optimalValue_iff_oneStep hπ β hβ]
  constructor
  · intro h s a ha
    have hh : 0 ≤ (D.multiReward g θ).policyGap π β hβ s a := sub_nonneg.mpr (h s a ha)
    rwa [D.policyGap_multiReward] at hh
  · intro h s a ha
    have hh := h s a ha
    rw [←D.policyGap_multiReward g θ π β hβ s a] at hh
    exact sub_nonneg.mp hh

/-- The optimality region is convex, with no generic-position hypothesis
and with all tie faces included. -/
theorem multiReward_policy_segment (g : I → S → A → ℝ) (x y : I → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1)
    (hx : (D.multiReward g x).policyValue π β hβ = (D.multiReward g x).optimalValue β hβ)
    (hy : (D.multiReward g y).policyValue π β hβ = (D.multiReward g y).optimalValue β hβ) :
    (D.multiReward g (fun i => (1-t)*x i+t*y i)).policyValue π β hβ =
      (D.multiReward g (fun i => (1-t)*x i+t*y i)).optimalValue β hβ := by
  apply (D.multiReward_policy_optimal_iff g _ hπ β hβ).mpr
  intro s a ha
  have hx' := (D.multiReward_policy_optimal_iff g x hπ β hβ).mp hx s a ha
  have hy' := (D.multiReward_policy_optimal_iff g y hπ β hβ).mp hy s a ha
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx') (mul_nonneg ht hy')
  have he : (∑ i, ((1-t)*x i+t*y i) * (D.replaceReward (g i)).policyGap π β hβ s a) =
      (1-t)*(∑ i, x i * (D.replaceReward (g i)).policyGap π β hβ s a) +
        t*(∑ i, y i * (D.replaceReward (g i)).policyGap π β hβ s a) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  nlinarith

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
