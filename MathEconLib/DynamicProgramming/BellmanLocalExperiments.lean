/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanFeasibleSignature
import Mathlib.Tactic.Ring

/-!
# Single-state policy experiments identify feasible reward equivalence

Keep menus, transition rows and discount fixed. Relative to any feasible baseline
stationary policy, one scalar experiment per feasible action suffices to identify the
entire decision-equivalent reward class. Override the policy at one state and measure
the policy-value improvement only at that state.

The experiment equals the baseline-centered immediate reward multiplied by a
discounted unit-reward response that depends on transitions, not rewards, and is at
least one. Thus neither an optimal baseline nor a full table of policy evaluations is
needed. This is a discounted specialization of the classical performance-difference
identity and potential-based reward shaping (Ng, Harada and Russell, 1999).
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S]

/-- Change a stationary policy at a single state, retaining every other action. -/
noncomputable def singleStatePolicy (π : S → A) (s : S) (a : A) : S → A := by
  classical
  exact fun t ↦ if t = s then a else π t

@[simp] theorem singleStatePolicy_self (π : S → A) (s : S) (a : A) :
    singleStatePolicy π s a s = a := by
  classical
  simp [singleStatePolicy]

theorem singleStatePolicy_of_ne (π : S → A) {s t : S} (a : A) (h : t ≠ s) :
    singleStatePolicy π s a t = π t := by
  classical
  simp [singleStatePolicy, h]

variable (D : FiniteMarkovDecisionProblem S A)

theorem singleStatePolicy_feasible (π : S → A) (hπ : D.IsFeasiblePolicy π)
    (s : S) (a : A) (ha : a ∈ D.feasible s) :
    D.IsFeasiblePolicy (singleStatePolicy π s a) := by
  intro t
  by_cases h : t = s
  · subst t
    simpa using ha
  · rw [singleStatePolicy_of_ne π a h]
    exact hπ t

/-- The scalar observed by changing just one stationary action. -/
noncomputable def singleStateImprovement (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) : ℝ :=
  D.policyValue (singleStatePolicy π s a) β hβ s - D.policyValue π β hβ s

/-- Discounted response to a unit reward paid every time the altered policy visits
the chosen state. This is defined as a value function, without a path-law API. -/
noncomputable def singleStateResponse (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) : S → ℝ := by
  classical
  exact (D.replaceReward (fun t _ ↦ if t = s then 1 else 0)).policyValue
    (singleStatePolicy π s a) β hβ

/-- The response depends only on transition probabilities, menus and the altered policy. -/
theorem singleStateResponse_replaceReward (r : S → A → ℝ) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) :
    (D.replaceReward r).singleStateResponse β hβ π s a =
      D.singleStateResponse β hβ π s a := rfl

/-- Starting at the experimental state earns the unit reward immediately. -/
theorem one_le_singleStateResponse (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) :
    1 ≤ D.singleStateResponse β hβ π s a s := by
  classical
  let Q := D.replaceReward (fun t _ ↦ if t = s then 1 else 0)
  let σ := singleStatePolicy π s a
  let z := Q.policyValue σ β hβ
  have nonneg (t : S) : 0 ≤ z t := by
    apply Q.le_policyValue_of_le_policyOperator σ β hβ (v := fun _ ↦ 0)
    intro u
    change 0 ≤ (if u = s then 1 else 0) +
      (β : ℝ) * D.expectedContinuation (fun _ ↦ 0) u (σ u)
    simp [expectedContinuation] <;> split_ifs <;> norm_num
  have cont := D.expectedContinuation_mono (v := fun _ ↦ 0) (w := z) nonneg s (σ s)
  have hzero : D.expectedContinuation (fun _ ↦ 0) s (σ s) = 0 := by
    simp [expectedContinuation]
  rw [hzero] at cont
  have fixed := congrFun (Q.policyOperator_policyValue σ β hβ) s
  change (if s = s then 1 else 0) +
    (β : ℝ) * D.expectedContinuation z s (σ s) = z s at fixed
  simp only [if_pos rfl] at fixed
  change 1 ≤ z s
  linarith only [fixed, mul_nonneg β.coe_nonneg cont]

/-- The baseline-centered immediate reward is recovered from the scalar
experiment by dividing by the positive unit response. -/
theorem singleStateImprovement_eq_mul_response (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) :
    D.singleStateImprovement β hβ π s a =
      (D.recenter β (D.policyValue π β hβ)).reward s a *
        D.singleStateResponse β hβ π s a s := by
  classical
  let V := D.policyValue π β hβ
  let Q := D.recenter β V
  let σ := singleStatePolicy π s a
  let U := D.replaceReward (fun t _ ↦ if t = s then 1 else 0)
  let z := U.policyValue σ β hβ
  let δ := Q.reward s a
  have fixedBaseline (t : S) : Q.reward t (π t) = 0 := by
    have h := congrFun (D.policyOperator_policyValue π β hβ) t
    change D.objective β V t (π t) = V t at h
    change D.objective β V t (π t) - V t = 0
    rw [h, sub_self]
  have reward (t : S) : Q.reward t (σ t) = δ * U.reward t (σ t) := by
    by_cases ht : t = s
    · subst t
      change Q.reward s (singleStatePolicy π s a s) = δ * (if s = s then 1 else 0)
      simp [δ]
    · change Q.reward t (singleStatePolicy π s a t) = δ * (if t = s then 1 else 0)
      rw [singleStatePolicy_of_ne π a ht, fixedBaseline]
      simp [ht]
  have values : Q.policyValue σ β hβ = fun t ↦ δ * z t := by
    symm
    apply Q.eq_policyValue σ β hβ
    funext t
    have hu := congrFun (U.policyOperator_policyValue σ β hβ) t
    change U.reward t (σ t) + (β : ℝ) * D.expectedContinuation z t (σ t) = z t at hu
    change Q.reward t (σ t) +
      (β : ℝ) * D.expectedContinuation (fun u ↦ δ * z u) t (σ t) = δ * z t
    have scale : D.expectedContinuation (fun u ↦ δ * z u) t (σ t) =
        δ * D.expectedContinuation z t (σ t) := by
      unfold expectedContinuation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [reward, scale]
    calc
      _ = δ * (U.reward t (σ t) + (β : ℝ) * D.expectedContinuation z t (σ t)) := by ring
      _ = _ := by rw [hu]
  have h := congrFun values s
  change (D.recenter β V).policyValue σ β hβ s = δ * z s at h
  rw [D.recenter_policyValue] at h
  exact h

/-- A single scalar per feasible action identifies the feasible canonical
signature, even when the baseline is not optimal. -/
theorem singleStateImprovement_eq_iff_signature (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ)
    (π : S → A) (hπ : D.IsFeasiblePolicy π) :
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).singleStateImprovement β hβ π s a =
        D.singleStateImprovement β hβ π s a) ↔
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).canonicalResidualReward β hβ s a =
        D.canonicalResidualReward β hβ s a) := by
  let R := D.replaceReward r
  constructor
  · intro h
    let V := D.policyValue π β hβ
    let W := R.policyValue π β hβ
    have centered (s : S) (a : A) (ha : a ∈ D.feasible s) :
        (R.recenter β W).reward s a = (D.recenter β V).reward s a := by
      have he := h s a ha
      rw [R.singleStateImprovement_eq_mul_response, D.singleStateImprovement_eq_mul_response,
        D.singleStateResponse_replaceReward] at he
      exact mul_right_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one
        (D.one_le_singleStateResponse β hβ π s a))) he
    apply (D.feasibleSignature_eq_iff β hβ r).2
    refine ⟨fun t ↦ V t - W t, ?_⟩
    intro s a ha
    have he := centered s a ha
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
  · intro h s a ha
    have regret := (D.feasibleSignature_eq_iff_policyRegret β hβ r).1 h
    have hπval := regret π hπ s
    have hσval := regret (singleStatePolicy π s a)
      (D.singleStatePolicy_feasible π hπ s a ha) s
    unfold singleStateImprovement
    linarith only [hπval, hσval]

/-- Equality of the scalar experiments is exactly feasible potential equivalence. -/
theorem singleStateImprovement_eq_iff_potential (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ)
    (π : S → A) (hπ : D.IsFeasiblePolicy π) :
    (∀ s a, a ∈ D.feasible s →
      (D.replaceReward r).singleStateImprovement β hβ π s a =
        D.singleStateImprovement β hβ π s a) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ D.feasible s → r s a = (D.recenter β v).reward s a :=
  (D.singleStateImprovement_eq_iff_signature β hβ r π hπ).trans
    (D.feasibleSignature_eq_iff β hβ r)

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
