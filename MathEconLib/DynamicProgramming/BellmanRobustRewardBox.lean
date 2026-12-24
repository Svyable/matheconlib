/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanInstrumentPolyhedra

/-!
# Sharp robust policy certificates for simultaneous reward uncertainty

A box of permissible changes to fiscal or contractual instruments can be
checked exactly, without resolving the Bellman problem for its corners.
For every feasible one-step deviation, the base gap needs to pay the
weighted absolute sum of all directional gaps. This condition is both
necessary and sufficient: if one gap fails, its signs give an explicit
adversarial corner of the box.

The result applies to finite discounted problems with fixed feasibility and
transition law. It is the support-function calculation for a box applied to
the exact optimality polyhedron, not a new mathematical priority claim.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal

variable {S A I : Type*} [Fintype S] [Fintype I] (D : FiniteMarkovDecisionProblem S A)

/-- The reward instruments lie in a coordinatewise uncertainty box.
The individual radii need not be equal. -/
def RewardBox (c r θ : I → ℝ) : Prop := ∀ i, |θ i-c i|≤r i

/-- The exact robust optimality certificate for a fixed stationary policy.
It has no regularity or unique-action premise and allows zero radii and ties. -/
theorem multiReward_robustBox_iff (g : I → S → A → ℝ) (c r : I → ℝ)
    (hr : ∀ i,0≤r i) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) :
    (∀ θ, RewardBox c r θ →
      (D.multiReward g θ).policyValue π β hβ = (D.multiReward g θ).optimalValue β hβ) ↔
    ∀ s a, a∈D.feasible s →
      (∑ i,r i * |(D.replaceReward (g i)).policyGap π β hβ s a|) ≤
        D.policyGap π β hβ s a +
          ∑ i,c i * (D.replaceReward (g i)).policyGap π β hβ s a := by
  constructor
  · intro h s a ha
    let d : I → ℝ := fun i => (D.replaceReward (g i)).policyGap π β hβ s a
    let θ : I → ℝ := fun i => c i + if 0≤d i then -r i else r i
    have hθ : RewardBox c r θ := by
      intro i
      dsimp [θ]
      rw [add_sub_cancel_left]
      split_ifs <;> simp [abs_of_nonneg (hr i)]
    have hh := (D.multiReward_policy_optimal_iff g θ hπ β hβ).mp (h θ hθ) s a ha
    have he (i : I) : θ i*d i=c i*d i-r i*|d i| := by
      dsimp [θ]
      split_ifs with hi
      · rw [abs_of_nonneg hi]
        ring
      · rw [abs_of_nonpos (le_of_not_ge hi)]
        ring
    change 0≤D.policyGap π β hβ s a+∑ i,θ i*d i at hh
    simp only [he,Finset.sum_sub_distrib] at hh
    change (∑ i,r i*|d i|)≤D.policyGap π β hβ s a+∑ i,c i*d i
    linarith
  · intro h θ hθ
    apply (D.multiReward_policy_optimal_iff g θ hπ β hβ).mpr
    intro s a ha
    let d : I → ℝ := fun i => (D.replaceReward (g i)).policyGap π β hβ s a
    have hterm (i : I) : c i*d i-r i*|d i|≤θ i*d i := by
      have habs : |(θ i-c i)*d i|≤r i*|d i| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
      have hlow := (abs_le.mp habs).1
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I))=> hterm i)
    rw [Finset.sum_sub_distrib] at hsum
    have hm := h s a ha
    change (∑ i,r i*|d i|)≤D.policyGap π β hβ s a+∑ i,c i*d i at hm
    change 0≤D.policyGap π β hβ s a+∑ i,θ i*d i
    linarith

/-- A failed gap certificate produces a specific admissible adversarial
corner where the policy is not optimal. -/
theorem exists_badRewardCorner_of_gap_lt (g : I → S → A → ℝ) (c r : I → ℝ)
    (hr : ∀ i,0≤r i) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) {s : S} {a : A} (ha : a∈D.feasible s)
    (hbad : D.policyGap π β hβ s a+
      ∑ i,c i*(D.replaceReward (g i)).policyGap π β hβ s a <
        ∑ i,r i*|(D.replaceReward (g i)).policyGap π β hβ s a|) :
    ∃ θ : I→ℝ, (∀ i, |θ i-c i|=r i) ∧
      (D.multiReward g θ).policyValue π β hβ ≠ (D.multiReward g θ).optimalValue β hβ := by
  let d : I → ℝ := fun i => (D.replaceReward (g i)).policyGap π β hβ s a
  let θ : I → ℝ := fun i => c i + if 0≤d i then -r i else r i
  refine ⟨θ,?_,?_⟩
  · intro i
    dsimp [θ]
    rw [add_sub_cancel_left]
    split_ifs <;> simp [abs_of_nonneg (hr i)]
  · intro hopt
    have hh := (D.multiReward_policy_optimal_iff g θ hπ β hβ).mp hopt s a ha
    have he (i : I) : θ i*d i=c i*d i-r i*|d i| := by
      dsimp [θ]
      split_ifs with hi
      · rw [abs_of_nonneg hi]
        ring
      · rw [abs_of_nonpos (le_of_not_ge hi)]
        ring
    change 0≤D.policyGap π β hβ s a+∑ i,θ i*d i at hh
    simp only [he,Finset.sum_sub_distrib] at hh
    change D.policyGap π β hβ s a+∑ i,c i*d i < ∑ i,r i*|d i| at hbad
    linarith

/-- The adverse corner of a reward box for one deviation, whose
directional gap coefficients are `d`: each coordinate sits at the
endpoint of its interval that minimises the affine gap. Checking a
constraint at this single point checks it on the whole box. -/
noncomputable def adverseRewardCorner (d c r : I → ℝ) : I → ℝ :=
  fun i => c i + if 0 ≤ d i then -r i else r i

omit [Fintype I] in
/-- The adverse corner is an exact corner of the box: every coordinate
is at distance exactly its radius from the centre. -/
theorem adverseRewardCorner_abs (d c r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (i : I) :
    |adverseRewardCorner d c r i - c i| = r i := by
  have h : adverseRewardCorner d c r i - c i = if 0 ≤ d i then -r i else r i := by
    simp [adverseRewardCorner, add_sub_cancel_left]
  rw [h]
  split_ifs with hi
  · rw [abs_neg, abs_of_nonneg (hr i)]
  · exact abs_of_nonneg (hr i)

omit [Fintype I] in
/-- The adverse corner lies in the reward box. -/
theorem adverseRewardCorner_mem (d c r : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    RewardBox c r (adverseRewardCorner d c r) :=
  fun i => le_of_eq (adverseRewardCorner_abs d c r hr i)

/-- The gap of one deviation, evaluated at its adverse corner, equals
the centre gap minus the radius-weighted absolute directional gaps:
one exact corner evaluation carries the whole box. -/
theorem multiReward_gap_adverseRewardCorner (g : I → S → A → ℝ) (c r : I → ℝ)
    (π : S → A) (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) :
    (D.multiReward g
      (adverseRewardCorner
        (fun i => (D.replaceReward (g i)).policyGap π β hβ s a) c r)).policyGap
        π β hβ s a =
      D.policyGap π β hβ s a +
        (∑ i, c i * (D.replaceReward (g i)).policyGap π β hβ s a) -
          ∑ i, r i * |(D.replaceReward (g i)).policyGap π β hβ s a| := by
  rw [D.policyGap_multiReward]
  have he (i : I) : adverseRewardCorner
        (fun i => (D.replaceReward (g i)).policyGap π β hβ s a) c r i *
        (D.replaceReward (g i)).policyGap π β hβ s a =
      c i * (D.replaceReward (g i)).policyGap π β hβ s a -
        r i * |(D.replaceReward (g i)).policyGap π β hβ s a| := by
    by_cases hi : 0 ≤ (D.replaceReward (g i)).policyGap π β hβ s a
    · have hθ : adverseRewardCorner
          (fun i => (D.replaceReward (g i)).policyGap π β hβ s a) c r i =
          c i - r i := by
        show c i + (if 0 ≤ (D.replaceReward (g i)).policyGap π β hβ s a
          then -r i else r i) = c i - r i
        rw [ite_eq_left hi, sub_eq_add_neg]
      rw [hθ, abs_of_nonneg hi]
      ring
    · have hθ : adverseRewardCorner
          (fun i => (D.replaceReward (g i)).policyGap π β hβ s a) c r i =
          c i + r i := by
        show c i + (if 0 ≤ (D.replaceReward (g i)).policyGap π β hβ s a
          then -r i else r i) = c i + r i
        rw [ite_eq_right hi]
      rw [hθ, abs_of_nonpos (le_of_not_ge hi)]
      ring
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_sub_distrib]
  ring

/-- Robustness as finitely many exact corner evaluations: a policy is
optimal at every point of a reward box iff, for every feasible one-step
deviation, its gap is nonnegative at that deviation's adverse corner.
This is the checkable certificate form of `multiReward_robustBox_iff`:
one corner evaluation per deviation, and no re-solving of the dynamic
program inside the box. -/
theorem multiReward_robustBox_corner_iff (g : I → S → A → ℝ) (c r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) :
    (∀ θ, RewardBox c r θ →
      (D.multiReward g θ).policyValue π β hβ =
        (D.multiReward g θ).optimalValue β hβ) ↔
    ∀ s a, a ∈ D.feasible s →
      0 ≤ (D.multiReward g
        (adverseRewardCorner
          (fun i => (D.replaceReward (g i)).policyGap π β hβ s a) c r)).policyGap
          π β hβ s a := by
  rw [D.multiReward_robustBox_iff g c r hr hπ β hβ]
  constructor
  · intro h s a ha
    rw [D.multiReward_gap_adverseRewardCorner g c r π β hβ s a]
    have hm := h s a ha
    linarith
  · intro h s a ha
    have hh := h s a ha
    rw [D.multiReward_gap_adverseRewardCorner g c r π β hβ s a] at hh
    linarith

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
