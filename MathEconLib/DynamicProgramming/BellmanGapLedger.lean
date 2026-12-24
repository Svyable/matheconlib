/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanResidualControl
import Mathlib.Tactic.FieldSimp

/-!
# State-by-state regret ledger

The canonical residual field supplies the action gaps. Evaluate indicator rewards with
the same policy operator to obtain their discounted state prices. The entire policy
regret is a finite sum of those prices times gaps, with an exact local zero test.
This is the fixed-point, finite-state version of the performance-difference identity
(#165, strategic profile API). No alternate path law or policy evaluator is introduced:
the price is defined using the existing policyValue. It is not an ever-hitting
probability. The classical performance-difference mechanism is not a novelty claim.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S] [DecidableEq S] (D : FiniteMarkovDecisionProblem S A)

/-- The discounted price of visiting target state t, starting from s, under policy π. -/
noncomputable def policyStatePrice (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s t : S) : ℝ :=
  (D.replaceReward (fun u _ ↦ if u = t then 1 else 0)).policyValue π β hβ s

theorem policyStatePrice_fixed (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s t : S) :
    D.policyStatePrice π β hβ s t =
      (if s = t then 1 else 0) + (β : ℝ) *
        ∑ u, D.transitionProb s (π s) u * D.policyStatePrice π β hβ u t := by
  have h := congrFun
    ((D.replaceReward (fun u _ ↦ if u = t then 1 else 0)).policyOperator_policyValue π β hβ) s
  exact h.symm

theorem policyStatePrice_nonneg (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s t : S) :
    0 ≤ D.policyStatePrice π β hβ s t := by
  let R := D.replaceReward (fun u _ ↦ if u = t then 1 else 0)
  change 0 ≤ R.policyValue π β hβ s
  refine R.le_policyValue_of_le_policyOperator π β hβ (v := 0) (fun u ↦ ?_) s
  change 0 ≤ (if u = t then (1 : ℝ) else 0) + (β : ℝ) *
    ∑ w, D.transitionProb u (π u) w * 0
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  split <;> norm_num

/-- A state visited at date zero already has a full unit of its own price. -/
theorem one_le_policyStatePrice_self (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    1 ≤ D.policyStatePrice π β hβ s s := by
  rw [D.policyStatePrice_fixed, ite_eq_left rfl]
  exact le_add_of_nonneg_right (mul_nonneg β.coe_nonneg
    (Finset.sum_nonneg fun u _ ↦ mul_nonneg (D.transitionProb_nonneg s (π s) u)
      (D.policyStatePrice_nonneg π β hβ u s)))

/-- The finite linear response of a policy to any state-dependent reward. -/
theorem policyValue_stateReward_eq_sum (π : S → A) (β : ℝ≥0) (hβ : β < 1)
    (g : S → ℝ) :
    (D.replaceReward (fun s _ ↦ g s)).policyValue π β hβ =
      fun s ↦ ∑ t, g t * D.policyStatePrice π β hβ s t := by
  symm
  apply (D.replaceReward (fun s _ ↦ g s)).eq_policyValue π β hβ
  funext s
  change g s + (β : ℝ) * (∑ u, D.transitionProb s (π s) u *
    (∑ t, g t * D.policyStatePrice π β hβ u t)) =
      ∑ t, g t * D.policyStatePrice π β hβ s t
  have hswap : (∑ u, D.transitionProb s (π s) u *
    (∑ t, g t * D.policyStatePrice π β hβ u t)) =
      ∑ t, g t * ∑ u, D.transitionProb s (π s) u * D.policyStatePrice π β hβ u t := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hind : (∑ t, g t * (if s = t then (1 : ℝ) else 0)) = g s := by
    simp [mul_ite]
  rw [hswap, Finset.mul_sum]
  calc
    _ = (∑ t, g t * (if s = t then (1 : ℝ) else 0)) +
      ∑ t, (β : ℝ) * (g t * ∑ u, D.transitionProb s (π s) u *
        D.policyStatePrice π β hβ u t) := by rw [hind]
    _ = ∑ t, g t * ((if s = t then 1 else 0) + (β : ℝ) *
        ∑ u, D.transitionProb s (π s) u * D.policyStatePrice π β hβ u t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← D.policyStatePrice_fixed π β hβ s t]

/-- The normalization is the full discounted horizon, regardless of the policy. -/
theorem sum_policyStatePrice (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    ∑ t, D.policyStatePrice π β hβ s t = 1 / (1 - (β : ℝ)) := by
  let R := D.replaceReward (fun _ _ ↦ 1)
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hden : 1 - (β : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hβ')
  have hv : (fun _ : S ↦ 1 / (1 - (β : ℝ))) = R.policyValue π β hβ := by
    apply R.eq_policyValue π β hβ
    funext u
    change 1 + (β : ℝ) * (∑ t, D.transitionProb u (π u) t *
      (1 / (1 - (β : ℝ)))) = 1 / (1 - (β : ℝ))
    rw [← Finset.sum_mul, D.transitionProb_sum, one_mul]
    field_simp [hden]
    ring
  have hs := congrFun (D.policyValue_stateReward_eq_sum π β hβ (fun _ ↦ 1)) s
  change R.policyValue π β hβ s = ∑ t, 1 * D.policyStatePrice π β hβ s t at hs
  simp only [one_mul] at hs
  rw [← hs, ← hv]

/-- The nonnegative cost of each feasible action at the actual optimum. -/
noncomputable def canonicalActionGap (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) : ℝ :=
  -D.canonicalResidualReward β hβ s a

omit [DecidableEq S] in
theorem canonicalActionGap_nonneg (β : ℝ≥0) (hβ : β < 1) (s : S)
    {a : A} (ha : a ∈ D.feasible s) : 0 ≤ D.canonicalActionGap β hβ s a :=
  neg_nonneg.mpr (D.canonicalResidualReward_nonpos β hβ s ha)

/-- Exact statewise regret ledger, not a uniform error bound. -/
theorem optimalValue_sub_policyValue_eq_gapLedger (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.optimalValue β hβ s - D.policyValue π β hβ s =
      ∑ t, D.canonicalActionGap β hβ t (π t) * D.policyStatePrice π β hβ s t := by
  let V := D.optimalValue β hβ
  let R := D.replaceReward (fun t _ ↦ D.canonicalResidualReward β hβ t (π t))
  have hsame : R.policyValue π β hβ = (D.recenter β V).policyValue π β hβ := by
    apply (D.recenter β V).eq_policyValue π β hβ
    exact R.policyOperator_policyValue π β hβ
  have hshift := congrFun (D.recenter_policyValue β hβ V π) s
  have hsum := congrFun (D.policyValue_stateReward_eq_sum π β hβ
    (fun t ↦ D.canonicalResidualReward β hβ t (π t))) s
  change R.policyValue π β hβ s = _ at hsum
  rw [hsame] at hsum
  rw [hshift] at hsum
  calc
    _ = -(∑ t, D.canonicalResidualReward β hβ t (π t) *
      D.policyStatePrice π β hβ s t) := by dsimp [V] at hsum; linarith only [hsum]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t _
      simp [canonicalActionGap]

/-- Zero regret at a particular start requires optimal actions only at states with positive
discounted occupancy from that start. In particular zero discount ignores all later visits. -/
theorem optimalValue_eq_policyValue_at_iff (π : S → A) (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.optimalValue β hβ s = D.policyValue π β hβ s ↔
      ∀ t, 0 < D.policyStatePrice π β hβ s t → D.canonicalActionGap β hβ t (π t) = 0 := by
  have hn t : 0 ≤ D.canonicalActionGap β hβ t (π t) *
    D.policyStatePrice π β hβ s t :=
    mul_nonneg (D.canonicalActionGap_nonneg β hβ t (hπ t))
      (D.policyStatePrice_nonneg π β hβ s t)
  rw [← sub_eq_zero, D.optimalValue_sub_policyValue_eq_gapLedger]
  constructor
  · intro h t ht
    have hm := Finset.single_le_sum (f := fun u ↦ D.canonicalActionGap β hβ u (π u) *
      D.policyStatePrice π β hβ s u) (fun u _ ↦ hn u) (Finset.mem_univ t)
    rw [h] at hm
    exact (mul_eq_zero.mp (le_antisymm hm (hn t))).resolve_right (ne_of_gt ht)
  · intro h
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : 0 < D.policyStatePrice π β hβ s t
    · rw [h t ht, zero_mul]
    · have hz := le_antisymm (le_of_not_gt ht) (D.policyStatePrice_nonneg π β hβ s t)
      rw [hz, mul_zero]

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
