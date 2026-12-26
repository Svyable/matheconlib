/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanLocalExperiments
import Mathlib.Tactic.FieldSimp

/-!
# Robust identification by scalar policy experiments

The single-state response is at least one. Thus an error of at most ε in every
scalar experiment cannot hide a larger error in a baseline-centered feasible
reward. Propagating this error through the discounted value equation gives
ε/(1−β) for each baseline-relative policy value and 2ε/(1−β) for regret.
The latter is sharp even in a three-state deterministic model.

The baseline need not be optimal. The equations themselves apply to any
baseline policy; when it is feasible the single-state experiments are feasible.
This is a quantitative finite specialization of classical discounted
performance-difference and reward-perturbation estimates.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- The scalar response does not amplify measurement error when recovering the
baseline-centered immediate reward. -/
theorem centeredReward_abs_sub_le_of_localExperiments (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (π : S → A) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s →
      |(D.replaceReward r).singleStateImprovement β hβ π s a -
        D.singleStateImprovement β hβ π s a| ≤ ε)
    (s : S) (a : A) (ha : a ∈ D.feasible s) :
    |((D.replaceReward r).recenter β ((D.replaceReward r).policyValue π β hβ)).reward s a -
      (D.recenter β (D.policyValue π β hβ)).reward s a| ≤ ε := by
  let R := D.replaceReward r
  let δ := (R.recenter β (R.policyValue π β hβ)).reward s a -
    (D.recenter β (D.policyValue π β hβ)).reward s a
  let z := D.singleStateResponse β hβ π s a s
  have hz : 1 ≤ z := D.one_le_singleStateResponse β hβ π s a
  have hs := h s a ha
  rw [R.singleStateImprovement_eq_mul_response, D.singleStateImprovement_eq_mul_response,
    D.singleStateResponse_replaceReward, ← sub_mul] at hs
  change |δ * z| ≤ ε at hs
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hz)] at hs
  change |δ| ≤ ε
  calc
    _ = |δ| * 1 := by ring
    _ ≤ |δ| * z := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ ≤ ε := hs

private theorem policyValue_le_of_reward_le_add (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s → r s a ≤ D.reward s a + ε)
    (σ : S → A) (hσ : D.IsFeasiblePolicy σ) (s : S) :
    (D.replaceReward r).policyValue σ β hβ s ≤
      D.policyValue σ β hβ s + ε / (1 - (β : ℝ)) := by
  let c := ε / (1 - (β : ℝ))
  have hden : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have c_eq : (1 - (β : ℝ)) * c = ε := by
    dsimp [c]
    field_simp [ne_of_gt hden]
  let V := D.policyValue σ β hβ
  change (D.replaceReward r).policyValue σ β hβ s ≤ V s + c
  apply (D.replaceReward r).policyValue_le_of_policyOperator_le σ β hβ
    (v := fun t ↦ V t + c)
  intro t
  have hf := congrFun (D.policyOperator_policyValue σ β hβ) t
  change D.reward t (σ t) + (β : ℝ) * D.expectedContinuation V t (σ t) = V t at hf
  change r t (σ t) + (β : ℝ) * D.expectedContinuation (fun u ↦ V u + c) t (σ t) ≤ V t + c
  rw [D.expectedContinuation_add_const]
  linarith only [hf, h t (σ t) (hσ t), c_eq]

private theorem policyValue_abs_sub_le_of_reward_close (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s → |r s a - D.reward s a| ≤ ε)
    (σ : S → A) (hσ : D.IsFeasiblePolicy σ) (s : S) :
    |(D.replaceReward r).policyValue σ β hβ s - D.policyValue σ β hβ s| ≤
      ε / (1 - (β : ℝ)) := by
  let R := D.replaceReward r
  have h₁ := D.policyValue_le_of_reward_le_add β hβ r ε
    (fun t a ha ↦ by linarith only [(abs_le.mp (h t a ha)).2]) σ hσ s
  have h₂ := R.policyValue_le_of_reward_le_add β hβ D.reward ε
    (fun t a ha ↦ by
      change D.reward t a ≤ r t a + ε
      linarith only [(abs_le.mp (h t a ha)).1]) σ hσ s
  change D.policyValue σ β hβ s ≤ R.policyValue σ β hβ s + ε / (1 - (β : ℝ)) at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem optimalValue_le_of_reward_le_add (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s → r s a ≤ D.reward s a + ε) (s : S) :
    (D.replaceReward r).optimalValue β hβ s ≤
      D.optimalValue β hβ s + ε / (1 - (β : ℝ)) := by
  obtain ⟨σ, hσ, hopt⟩ := (D.replaceReward r).exists_optimal_policy β hβ
  rw [← hopt]
  exact (D.policyValue_le_of_reward_le_add β hβ r ε h σ hσ s).trans
    (add_le_add (D.policyValue_le_optimalValue hσ β hβ s) le_rfl)

private theorem optimalValue_abs_sub_le_of_reward_close (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s → |r s a - D.reward s a| ≤ ε) (s : S) :
    |(D.replaceReward r).optimalValue β hβ s - D.optimalValue β hβ s| ≤
      ε / (1 - (β : ℝ)) := by
  let R := D.replaceReward r
  have h₁ := D.optimalValue_le_of_reward_le_add β hβ r ε
    (fun t a ha ↦ by linarith only [(abs_le.mp (h t a ha)).2]) s
  have h₂ := R.optimalValue_le_of_reward_le_add β hβ D.reward ε
    (fun t a ha ↦ by
      change D.reward t a ≤ r t a + ε
      linarith only [(abs_le.mp (h t a ha)).1]) s
  change D.optimalValue β hβ s ≤ R.optimalValue β hβ s + ε / (1 - (β : ℝ)) at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Local scalar measurements control every feasible policy's value relative
to the chosen baseline, not only policies used in the measurements. -/
theorem relativePolicyValue_abs_sub_le_of_localExperiments (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (π : S → A) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s →
      |(D.replaceReward r).singleStateImprovement β hβ π s a -
        D.singleStateImprovement β hβ π s a| ≤ ε)
    (σ : S → A) (hσ : D.IsFeasiblePolicy σ) (s : S) :
    |((D.replaceReward r).policyValue σ β hβ s - (D.replaceReward r).policyValue π β hβ s) -
      (D.policyValue σ β hβ s - D.policyValue π β hβ s)| ≤ ε / (1 - (β : ℝ)) := by
  let R := D.replaceReward r
  let K := D.recenter β (D.policyValue π β hβ)
  let L := R.recenter β (R.policyValue π β hβ)
  have close (t : S) (a : A) (ha : a ∈ K.feasible t) :
      |L.reward t a - K.reward t a| ≤ ε :=
    D.centeredReward_abs_sub_le_of_localExperiments β hβ r π ε h t a ha
  have bound := K.policyValue_abs_sub_le_of_reward_close β hβ L.reward ε close σ hσ s
  change |L.policyValue σ β hβ s - K.policyValue σ β hβ s| ≤ ε / (1 - (β : ℝ)) at bound
  change |(R.recenter β (R.policyValue π β hβ)).policyValue σ β hβ s -
    (D.recenter β (D.policyValue π β hβ)).policyValue σ β hβ s| ≤ ε / (1 - (β : ℝ)) at bound
  rw [R.recenter_policyValue, D.recenter_policyValue] at bound
  exact bound

/-- A uniform ε tolerance on the scalar experiments certifies every feasible
stationary policy's regret to within 2ε/(1−β). No optimal-baseline premise. -/
theorem policyRegret_abs_sub_le_of_localExperiments (β : ℝ≥0) (hβ : β < 1)
    (r : S → A → ℝ) (π : S → A) (ε : ℝ)
    (h : ∀ s a, a ∈ D.feasible s →
      |(D.replaceReward r).singleStateImprovement β hβ π s a -
        D.singleStateImprovement β hβ π s a| ≤ ε)
    (σ : S → A) (hσ : D.IsFeasiblePolicy σ) (s : S) :
    |((D.replaceReward r).optimalValue β hβ s - (D.replaceReward r).policyValue σ β hβ s) -
      (D.optimalValue β hβ s - D.policyValue σ β hβ s)| ≤ 2 * ε / (1 - (β : ℝ)) := by
  let R := D.replaceReward r
  let K := D.recenter β (D.policyValue π β hβ)
  let L := R.recenter β (R.policyValue π β hβ)
  have close (t : S) (a : A) (ha : a ∈ K.feasible t) :
      |L.reward t a - K.reward t a| ≤ ε :=
    D.centeredReward_abs_sub_le_of_localExperiments β hβ r π ε h t a ha
  have opt := K.optimalValue_abs_sub_le_of_reward_close β hβ L.reward ε close s
  have pol := K.policyValue_abs_sub_le_of_reward_close β hβ L.reward ε close σ hσ s
  change |L.optimalValue β hβ s - K.optimalValue β hβ s| ≤ ε / (1 - (β : ℝ)) at opt
  change |L.policyValue σ β hβ s - K.policyValue σ β hβ s| ≤ ε / (1 - (β : ℝ)) at pol
  have eqR : R.optimalValue β hβ s - R.policyValue σ β hβ s =
      L.optimalValue β hβ s - L.policyValue σ β hβ s := by
    change _ = (R.recenter β (R.policyValue π β hβ)).optimalValue β hβ s -
      (R.recenter β (R.policyValue π β hβ)).policyValue σ β hβ s
    rw [R.recenter_optimalValue, R.recenter_policyValue]
    ring
  have eqD : D.optimalValue β hβ s - D.policyValue σ β hβ s =
      K.optimalValue β hβ s - K.policyValue σ β hβ s := by
    change _ = (D.recenter β (D.policyValue π β hβ)).optimalValue β hβ s -
      (D.recenter β (D.policyValue π β hβ)).policyValue σ β hβ s
    rw [D.recenter_optimalValue, D.recenter_policyValue]
    ring
  change |(R.optimalValue β hβ s - R.policyValue σ β hβ s) -
    (D.optimalValue β hβ s - D.policyValue σ β hβ s)| ≤ _
  rw [eqR, eqD]
  calc
    _ = |(L.optimalValue β hβ s - K.optimalValue β hβ s) -
      (L.policyValue σ β hβ s - K.policyValue σ β hβ s)| := by congr 1; ring
    _ ≤ |L.optimalValue β hβ s - K.optimalValue β hβ s| +
      |L.policyValue σ β hβ s - K.policyValue σ β hβ s| := by
      have htri := abs_add_le (L.optimalValue β hβ s - K.optimalValue β hβ s)
        (-(L.policyValue σ β hβ s - K.policyValue σ β hβ s))
      rw [abs_neg] at htri
      simpa only [sub_eq_add_neg] using htri
    _ ≤ ε / (1 - (β : ℝ)) + ε / (1 - (β : ℝ)) := add_le_add opt pol
    _ = _ := by ring

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
