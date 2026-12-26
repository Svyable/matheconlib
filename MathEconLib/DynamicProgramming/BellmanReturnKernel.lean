/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanLocalExperiments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discounted return kernels for policy interventions

Fix a baseline and a set of states on which intervention is permitted.
A stopped copy of the existing finite MDP solves the first-entry boundary
problem. The resulting discounted return kernel eliminates every background
state from the policy equation, without deleting feedback among interventions.
The rewards in the smaller equation are recovered from scalar experiments.

This is a finite fixed-policy form of discounted stochastic complementation
and option models (Sutton, Precup and Singh, 1999).
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal
open scoped BigOperators

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- Stop on entering U: the absorbing state's immediate reward is chosen
to make its discounted value precisely the specified boundary value. -/
noncomputable def stopped (U : Finset S) (β : ℝ≥0) (y : S → ℝ) :
    FiniteMarkovDecisionProblem S A := by
  classical
  exact {
    D with
    reward := fun s _ ↦ if s ∈ U then (1 - (β : ℝ)) * y s else 0
    transitionProb := fun s a t ↦ if s ∈ U then (if t = s then 1 else 0)
      else D.transitionProb s a t
    transitionProb_nonneg := by
      intro s a t
      split_ifs <;> simp [D.transitionProb_nonneg]
    transitionProb_sum := by
      intro s a
      by_cases hs : s ∈ U <;> simp [hs, D.transitionProb_sum]
  }

/-- Discounted extension of boundary data under the fixed background policy. -/
noncomputable def entryValue (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (y : S → ℝ) : S → ℝ :=
  (D.stopped U β y).policyValue π β hβ

theorem entryValue_boundary (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (y : S → ℝ) {s : S} (hs : s ∈ U) :
    D.entryValue U β hβ π y s = y s := by
  classical
  have hf := congrFun ((D.stopped U β y).policyOperator_policyValue π β hβ) s
  change (D.stopped U β y).objective β (D.entryValue U β hβ π y) s (π s) =
    D.entryValue U β hβ π y s at hf
  simp [objective, expectedContinuation, stopped, hs] at hf
  have hpos : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  apply (mul_left_cancel₀ (ne_of_gt hpos))
  linarith only [hf]

theorem entryValue_outside (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (y : S → ℝ) {s : S} (hs : s ∉ U) :
    D.entryValue U β hβ π y s =
      (β : ℝ) * D.expectedContinuation (D.entryValue U β hβ π y) s (π s) := by
  classical
  have hf := congrFun ((D.stopped U β y).policyOperator_policyValue π β hβ) s
  change (D.stopped U β y).objective β (D.entryValue U β hβ π y) s (π s) =
    D.entryValue U β hβ π y s at hf
  simpa [objective, expectedContinuation, stopped, hs] using hf.symm

/-- Boundary equations and outside harmonicity determine the entire lift. -/
theorem eq_entryValue (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (y v : S → ℝ)
    (hin : ∀ s ∈ U, v s = y s)
    (hout : ∀ s ∉ U, v s = (β : ℝ) * D.expectedContinuation v s (π s)) :
    v = D.entryValue U β hβ π y := by
  classical
  apply (D.stopped U β y).eq_policyValue π β hβ
  funext s
  change (D.stopped U β y).objective β v s (π s) = v s
  by_cases hs : s ∈ U
  · simp [objective, expectedContinuation, stopped, hs, hin s hs]
    ring
  · simpa [objective, expectedContinuation, stopped, hs] using (hout s hs).symm

/-- Column of the discounted first-entry kernel; zero for targets outside U. -/
noncomputable def entryKernel (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s t : S) : ℝ := by
  classical
  exact D.entryValue U β hβ π (fun u ↦ if u = t then 1 else 0) s

theorem entryKernel_zero_of_not_mem (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s t : S) (ht : t ∉ U) :
    D.entryKernel U β hβ π s t = 0 := by
  classical
  have h : (fun _ : S ↦ (0 : ℝ)) =
      D.entryValue U β hβ π (fun u ↦ if u = t then 1 else 0) := by
    apply D.eq_entryValue U β hβ π
    · intro u hu
      have hn : u ≠ t := fun he ↦ ht (he ▸ hu)
      simp [hn]
    · intro u _
      simp [expectedContinuation]
  exact (congrFun h s).symm

theorem entryKernel_nonneg (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s t : S) :
    0 ≤ D.entryKernel U β hβ π s t := by
  classical
  unfold entryKernel entryValue
  apply (D.stopped U β (fun u ↦ if u = t then 1 else 0)).le_policyValue_of_le_policyOperator
    π β hβ (v := fun _ ↦ 0)
  intro u
  change 0 ≤ (D.stopped U β (fun u ↦ if u = t then 1 else 0)).objective β 0 u (π u)
  have hpos : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr (by exact_mod_cast hβ.le)
  simp only [objective, expectedContinuation, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, stopped]
  split_ifs <;> positivity

/-- The lift is linear in boundary values, with explicitly defined entry columns. -/
theorem entryValue_eq_sum (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (y : S → ℝ) :
    D.entryValue U β hβ π y =
      fun s ↦ ∑ t, D.entryKernel U β hβ π s t * y t := by
  classical
  symm
  apply D.eq_entryValue U β hβ π y
  · intro s hs
    change (∑ t, D.entryValue U β hβ π (fun u ↦ if u = t then 1 else 0) s * y t) = y s
    simp_rw [D.entryValue_boundary U β hβ π _ hs]
    simp [ite_mul]
  · intro s hs
    change (∑ t, D.entryValue U β hβ π (fun u ↦ if u = t then 1 else 0) s * y t) = _
    simp_rw [D.entryValue_outside U β hβ π _ hs]
    unfold expectedContinuation
    simp only [entryKernel]
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply congrArg ((β : ℝ) * ·)
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem entryKernel_sum_le_one (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) :
    (∑ t, D.entryKernel U β hβ π s t) ≤ 1 := by
  classical
  have he := congrFun (D.entryValue_eq_sum U β hβ π (fun _ ↦ 1)) s
  simp only [mul_one] at he
  rw [← he]
  unfold entryValue
  apply (D.stopped U β (fun _ ↦ 1)).policyValue_le_of_policyOperator_le π β hβ
    (v := fun _ ↦ 1)
  intro u
  change (D.stopped U β (fun _ ↦ 1)).objective β (fun _ ↦ 1) u (π u) ≤ 1
  have hle : (β : ℝ) ≤ 1 := by exact_mod_cast hβ.le
  unfold objective expectedContinuation
  simp only [mul_one]
  rw [(D.stopped U β (fun _ ↦ 1)).transitionProb_sum]
  by_cases hu : u ∈ U <;> simp [stopped, hu] <;> linarith

/-- Positive-time return to the intervention set: take the new action once,
then follow the background policy until reaching the set. -/
noncomputable def returnKernel (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) (t : S) : ℝ :=
  (β : ℝ) * D.expectedContinuation (fun x ↦ D.entryKernel U β hβ π x t) s a

theorem returnKernel_zero_of_not_mem (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) (t : S) (ht : t ∉ U) :
    D.returnKernel U β hβ π s a t = 0 := by
  unfold returnKernel expectedContinuation
  simp [D.entryKernel_zero_of_not_mem U β hβ π _ t ht]

theorem returnKernel_sum_le_discount (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) :
    (∑ t, D.returnKernel U β hβ π s a t) ≤ (β : ℝ) := by
  unfold returnKernel expectedContinuation
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right β.coe_nonneg
  calc
    _ ≤ ∑ x, D.transitionProb s a x * 1 := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (D.entryKernel_sum_le_one U β hβ π x)
        (D.transitionProb_nonneg s a x)
    _ = 1 := by simp [D.transitionProb_sum]

theorem returnKernel_nonneg (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) (t : S) :
    0 ≤ D.returnKernel U β hβ π s a t := by
  unfold returnKernel expectedContinuation
  exact mul_nonneg β.coe_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (D.transitionProb_nonneg s a x) (D.entryKernel_nonneg U β hβ π x t))

theorem returnKernel_eq_continuation (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (s : S) (a : A) (y : S → ℝ) :
    (∑ t, D.returnKernel U β hβ π s a t * y t) =
      (β : ℝ) * D.expectedContinuation (D.entryValue U β hβ π y) s a := by
  rw [D.entryValue_eq_sum U β hβ π y]
  unfold returnKernel expectedContinuation
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg ((β : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Exact restriction and lift for an intervention supported on U. Values
outside U are reconstructed rather than included in the smaller solve. -/
theorem relativeValue_eq_entryValue_iff (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π σ : S → A) (hσ : ∀ s ∉ U, σ s = π s) (y : S → ℝ) :
    (fun s ↦ D.policyValue σ β hβ s - D.policyValue π β hβ s) =
      D.entryValue U β hβ π y ↔
    ∀ s ∈ U, y s = D.singleStateImprovement β hβ π s (σ s) /
      D.singleStateResponse β hβ π s (σ s) s +
        ∑ t, D.returnKernel U β hβ π s (σ s) t * y t := by
  let Q := D.recenter β (D.policyValue π β hβ)
  let v := D.entryValue U β hβ π y
  have hrel : Q.policyValue σ β hβ =
      fun s ↦ D.policyValue σ β hβ s - D.policyValue π β hβ s := by
    exact D.recenter_policyValue β hβ _ σ
  have hbase (s : S) : Q.reward s (π s) = 0 := by
    have hf := congrFun (D.policyOperator_policyValue π β hβ) s
    change D.objective β (D.policyValue π β hβ) s (π s) = _ at hf
    change D.objective β (D.policyValue π β hβ) s (π s) - _ = 0
    rw [hf, sub_self]
  have hreward (s : S) : D.singleStateImprovement β hβ π s (σ s) /
      D.singleStateResponse β hβ π s (σ s) s = Q.reward s (σ s) := by
    rw [D.singleStateImprovement_eq_mul_response]
    exact mul_div_cancel_right₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (D.one_le_singleStateResponse β hβ π s (σ s))))
  rw [← hrel]
  constructor
  · intro he s hs
    have hf := congrFun (Q.policyOperator_policyValue σ β hβ) s
    rw [he] at hf
    change Q.reward s (σ s) + (β : ℝ) * D.expectedContinuation v s (σ s) = v s at hf
    rw [hreward, D.returnKernel_eq_continuation, ← D.entryValue_boundary U β hβ π y hs]
    exact hf.symm
  · intro hy
    symm
    apply Q.eq_policyValue σ β hβ
    funext s
    change Q.reward s (σ s) + (β : ℝ) * D.expectedContinuation v s (σ s) = v s
    by_cases hs : s ∈ U
    · rw [← hreward, ← D.returnKernel_eq_continuation]
      exact (hy s hs).symm.trans (D.entryValue_boundary U β hβ π y hs).symm
    · rw [hσ s hs, hbase, zero_add]
      exact (D.entryValue_outside U β hβ π y hs).symm

/-- Every full policy evaluation has the required boundary solution. -/
theorem relativeValue_eq_entryValue (U : Finset S) (β : ℝ≥0) (hβ : β < 1)
    (π σ : S → A) (hσ : ∀ s ∉ U, σ s = π s) :
    (fun s ↦ D.policyValue σ β hβ s - D.policyValue π β hβ s) =
      D.entryValue U β hβ π (fun s ↦ D.policyValue σ β hβ s - D.policyValue π β hβ s) := by
  let Q := D.recenter β (D.policyValue π β hβ)
  have hrel : Q.policyValue σ β hβ =
      fun s ↦ D.policyValue σ β hβ s - D.policyValue π β hβ s :=
    D.recenter_policyValue β hβ _ σ
  rw [← hrel]
  apply D.eq_entryValue U β hβ π
  · intro s _
    rfl
  · intro s hs
    have hf := congrFun (Q.policyOperator_policyValue σ β hβ) s
    change Q.reward s (σ s) + (β : ℝ) * D.expectedContinuation
      (Q.policyValue σ β hβ) s (σ s) = _ at hf
    rw [hσ s hs] at hf
    have hbase := congrFun (D.policyOperator_policyValue π β hβ) s
    change D.objective β (D.policyValue π β hβ) s (π s) = _ at hbase
    have hzero : Q.reward s (π s) = 0 := by
      change D.objective β (D.policyValue π β hβ) s (π s) - _ = 0
      rw [hbase, sub_self]
    rw [hzero, zero_add] at hf
    exact hf.symm

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
