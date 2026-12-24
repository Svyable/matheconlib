/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public API pins and a two-state reservation-wage switch, including
the failed policy at a wage beyond its exact chamber. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanRewardChambers

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (g : S → A → ℝ) (θ : ℝ) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ =
      fun s => D.policyValue π β hβ s +
        θ * (D.replaceReward g).policyValue π β hβ s :=
  D.policyValue_affineReward g θ π β hβ

example (g : S → A → ℝ) (θ : ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) :
    (D.affineReward g θ).policyValue π β hβ = (D.affineReward g θ).optimalValue β hβ ↔
      ∀ s a, a ∈ D.feasible s →
        0 ≤ D.policyGap π β hβ s a + θ * (D.replaceReward g).policyGap π β hβ s a :=
  D.affineReward_policy_optimal_iff g θ hπ β hβ

/-- False state: unemployed. True state: employed. False action: wait.
True action: accept. Waiting in unemployment pays one; employment and
acceptance pay the wage, and employment is absorbing. -/
private def jobSearch : FiniteMarkovDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun s a => if s || a then 0 else 1
  transitionProb := fun s a t => if t = (s || a) then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private def wageDirection (s a : Bool) : ℝ := if s || a then 1 else 0
private def waitPolicy (s : Bool) : Bool := s
private noncomputable def half : ℝ≥0 := 1/2
private theorem half_lt_one : half < 1 := by norm_num [half]

private theorem wait_feasible : jobSearch.IsFeasiblePolicy waitPolicy := by
  intro s
  simp [jobSearch]

private theorem wait_base_value :
    jobSearch.policyValue waitPolicy half half_lt_one = fun s => if s then 0 else 2 := by
  symm
  apply jobSearch.eq_policyValue waitPolicy half half_lt_one
  funext s
  cases s <;> norm_num [jobSearch, waitPolicy, half,
    FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation]

private theorem wait_wage_value :
    (jobSearch.replaceReward wageDirection).policyValue waitPolicy half half_lt_one =
      fun s => if s then 2 else 0 := by
  symm
  apply (jobSearch.replaceReward wageDirection).eq_policyValue waitPolicy half half_lt_one
  funext s
  cases s <;> norm_num [jobSearch, waitPolicy, half, wageDirection,
    FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.policyOperator,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

/-- The wait policy is optimal exactly up to the reservation wage one;
there is equality at the tie and failure strictly above it. This applies
the general chamber theorem rather than solving Bellman again. -/
private theorem wait_optimal_iff (wage : ℝ) :
    (jobSearch.affineReward wageDirection wage).policyValue waitPolicy half half_lt_one =
      (jobSearch.affineReward wageDirection wage).optimalValue half half_lt_one ↔ wage ≤ 1 := by
  rw [jobSearch.affineReward_policy_optimal_iff wageDirection wage wait_feasible half half_lt_one]
  unfold FiniteMarkovDecisionProblem.policyGap
  rw [wait_base_value, wait_wage_value]
  constructor
  · intro h
    have hh := h false true (Finset.mem_univ _)
    norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation] at hh
    linarith
  · intro h s a _
    cases s <;> cases a <;> norm_num [jobSearch, half, wageDirection,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation]; linarith

example :
    (jobSearch.affineReward wageDirection 1).policyValue waitPolicy half half_lt_one =
      (jobSearch.affineReward wageDirection 1).optimalValue half half_lt_one :=
  (wait_optimal_iff 1).mpr le_rfl

example :
    (jobSearch.affineReward wageDirection 2).policyValue waitPolicy half half_lt_one ≠
      (jobSearch.affineReward wageDirection 2).optimalValue half half_lt_one := by
  intro h
  have := (wait_optimal_iff 2).mp h
  norm_num at this

#print axioms FiniteMarkovDecisionProblem.expectedContinuation_affine
#print axioms FiniteMarkovDecisionProblem.affineReward_objective
#print axioms FiniteMarkovDecisionProblem.policyValue_eq_optimalValue_iff_oneStep
#print axioms FiniteMarkovDecisionProblem.policyValue_affineReward
#print axioms FiniteMarkovDecisionProblem.affineReward_policy_optimal_iff
#print axioms FiniteMarkovDecisionProblem.affineReward_nonneg_switch_iff
#print axioms FiniteMarkovDecisionProblem.affineReward_policy_segment
#print axioms FiniteMarkovDecisionProblem.affineReward_optimalValue_convex
#print axioms wait_optimal_iff


/-- Wages and waiting benefits can change simultaneously. The base
waiting reward is one, so the benefit instrument changes it to 1+b. -/
private def twoInstruments (i : Fin 2) : Bool → Bool → ℝ :=
  if i=0 then wageDirection else jobSearch.reward

private def twoPrices (w b : ℝ) (i : Fin 2) : ℝ := if i=0 then w else b

private theorem replace_own_reward : jobSearch.replaceReward jobSearch.reward = jobSearch := rfl

private theorem wait_polyhedron_iff (w b : ℝ) :
    (jobSearch.multiReward twoInstruments (twoPrices w b)).policyValue waitPolicy half half_lt_one =
      (jobSearch.multiReward twoInstruments (twoPrices w b)).optimalValue half half_lt_one ↔
    w ≤ 1+b := by
  rw [jobSearch.multiReward_policy_optimal_iff twoInstruments (twoPrices w b)
    wait_feasible half half_lt_one]
  simp only [Fin.sum_univ_two]
  have hg0 : twoInstruments 0 = wageDirection := by rfl
  have hg1 : twoInstruments 1 = jobSearch.reward := by rfl
  have hp0 : twoPrices w b 0 = w := by rfl
  have hp1 : twoPrices w b 1 = b := by rfl
  simp only [hg0,hg1,hp0,hp1,replace_own_reward]
  unfold FiniteMarkovDecisionProblem.policyGap
  rw [wait_base_value,wait_wage_value]
  constructor
  · intro h
    have hh := h false true (Finset.mem_univ _)
    norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation] at hh
    linarith
  · intro h s a _
    cases s <;> cases a <;> norm_num [jobSearch, half, wageDirection,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation]; linarith

/-- Separate changes can each preserve a policy at the tie boundary,
while their combination forces a switch. A rectangle of independent
one-instrument certificates is not a valid joint certificate. -/
private theorem wait_joint_switch :
    (jobSearch.multiReward twoInstruments (twoPrices 1 0)).policyValue waitPolicy half half_lt_one =
      (jobSearch.multiReward twoInstruments (twoPrices 1 0)).optimalValue half half_lt_one ∧
    (jobSearch.multiReward twoInstruments (twoPrices 0 (-1))).policyValue waitPolicy half half_lt_one =
      (jobSearch.multiReward twoInstruments (twoPrices 0 (-1))).optimalValue half half_lt_one ∧
    (jobSearch.multiReward twoInstruments (twoPrices 1 (-1))).policyValue waitPolicy half half_lt_one ≠
      (jobSearch.multiReward twoInstruments (twoPrices 1 (-1))).optimalValue half half_lt_one := by
  refine ⟨(wait_polyhedron_iff 1 0).mpr (by norm_num),
    (wait_polyhedron_iff 0 (-1)).mpr (by norm_num),?_⟩
  intro h
  have hh := (wait_polyhedron_iff 1 (-1)).mp h
  norm_num at hh

#print axioms FiniteMarkovDecisionProblem.expectedContinuation_instruments
#print axioms FiniteMarkovDecisionProblem.multiReward_objective
#print axioms FiniteMarkovDecisionProblem.policyValue_multiReward
#print axioms FiniteMarkovDecisionProblem.policyGap_multiReward
#print axioms FiniteMarkovDecisionProblem.multiReward_policy_optimal_iff
#print axioms FiniteMarkovDecisionProblem.multiReward_policy_segment
#print axioms wait_polyhedron_iff
#print axioms wait_joint_switch


/-- Exact robust rectangular certificate: the two independent radii
share a single budget; there is no need to re-solve the Bellman system. -/
private theorem wait_robust_box_iff (rw rb : ℝ) (hw : 0≤rw) (hb : 0≤rb) :
    (∀ θ : Fin 2→ℝ, FiniteMarkovDecisionProblem.RewardBox (fun _=>0) (twoPrices rw rb) θ →
      (jobSearch.multiReward twoInstruments θ).policyValue waitPolicy half half_lt_one =
        (jobSearch.multiReward twoInstruments θ).optimalValue half half_lt_one) ↔
    rw+rb≤1 := by
  have hr (i : Fin 2) : 0≤twoPrices rw rb i := by
    fin_cases i
    · simpa [twoPrices] using hw
    · simpa [twoPrices] using hb
  rw [jobSearch.multiReward_robustBox_iff twoInstruments (fun _=>0) (twoPrices rw rb)
    hr wait_feasible half half_lt_one]
  simp only [Fin.sum_univ_two]
  have hg0 : twoInstruments 0 = wageDirection := by rfl
  have hg1 : twoInstruments 1 = jobSearch.reward := by rfl
  have hp0 : twoPrices rw rb 0 = rw := by rfl
  have hp1 : twoPrices rw rb 1 = rb := by rfl
  simp only [hg0,hg1,hp0,hp1,replace_own_reward,zero_mul,add_zero]
  unfold FiniteMarkovDecisionProblem.policyGap
  rw [wait_base_value,wait_wage_value]
  constructor
  · intro h
    have hh := h false true (by simp [jobSearch])
    norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation] at hh
    linarith
  · intro h s a _
    cases s <;> cases a <;> norm_num [jobSearch, half, wageDirection,
      FiniteMarkovDecisionProblem.replaceReward, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation]; linarith

example : ∀ θ : Fin 2→ℝ,
    FiniteMarkovDecisionProblem.RewardBox (fun _=>0) (twoPrices (1/2) (1/2)) θ →
      (jobSearch.multiReward twoInstruments θ).policyValue waitPolicy half half_lt_one =
        (jobSearch.multiReward twoInstruments θ).optimalValue half half_lt_one :=
  (wait_robust_box_iff (1/2) (1/2) (by norm_num) (by norm_num)).mpr (by norm_num)

example : ¬ (∀ θ : Fin 2→ℝ,
    FiniteMarkovDecisionProblem.RewardBox (fun _=>0) (twoPrices 1 1) θ →
      (jobSearch.multiReward twoInstruments θ).policyValue waitPolicy half half_lt_one =
        (jobSearch.multiReward twoInstruments θ).optimalValue half half_lt_one) := by
  intro h
  have := (wait_robust_box_iff 1 1 (by norm_num) (by norm_num)).mp h
  norm_num at this

#print axioms FiniteMarkovDecisionProblem.multiReward_robustBox_iff
#print axioms FiniteMarkovDecisionProblem.exists_badRewardCorner_of_gap_lt
#print axioms wait_robust_box_iff

/-- The binding deviation's gap at the joint-switch corner: at
(wage, benefit) = (1, -1), deviating from waiting at the unemployed
state `false` to accepting (`true`) has gap exactly -2, so the waiting
policy is strictly beaten there. -/
private theorem wait_corner_gap :
    (jobSearch.multiReward twoInstruments (twoPrices 1 (-1))).policyGap
        waitPolicy half half_lt_one false true = -2 := by
  rw [jobSearch.policyGap_multiReward]
  simp only [Fin.sum_univ_two]
  have hg0 : twoInstruments 0 = wageDirection := by rfl
  have hg1 : twoInstruments 1 = jobSearch.reward := by rfl
  have hp0 : twoPrices 1 (-1) 0 = 1 := by rfl
  have hp1 : twoPrices 1 (-1) 1 = -1 := by rfl
  simp only [hg0, hg1, hp0, hp1, replace_own_reward]
  unfold FiniteMarkovDecisionProblem.policyGap
  rw [wait_base_value, wait_wage_value]
  norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
    FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation]

/-- Witness extraction on the consumer: for the unit box (both radii
one) around the base prices, the extraction theorem returns a corner
of the box at which waiting fails. The corner is forced to be exactly
(wage, benefit) = (1, -1) — the joint-switch corner of
`wait_joint_switch` — because the other three corners satisfy
`w ≤ 1 + b` and keep the waiting policy optimal. The failing deviation
is the one used in the extraction hypothesis: accepting at the
unemployed state. -/
private theorem wait_bad_corner :
    ∃ θ : Fin 2 → ℝ, θ = twoPrices 1 (-1) ∧
      (jobSearch.multiReward twoInstruments θ).policyValue waitPolicy half half_lt_one ≠
        (jobSearch.multiReward twoInstruments θ).optimalValue half half_lt_one := by
  have hr (i : Fin 2) : 0 ≤ twoPrices 1 1 i := by
    fin_cases i <;> norm_num [twoPrices]
  obtain ⟨θ, hcorner, hne⟩ := jobSearch.exists_badRewardCorner_of_gap_lt
    twoInstruments (fun _ => 0) (twoPrices 1 1) hr wait_feasible half half_lt_one
    (s := false) (a := true) (Finset.mem_univ _) (by
      simp only [Fin.sum_univ_two]
      have hg0 : twoInstruments 0 = wageDirection := by rfl
      have hg1 : twoInstruments 1 = jobSearch.reward := by rfl
      have hp0 : twoPrices 1 1 0 = 1 := by rfl
      have hp1 : twoPrices 1 1 1 = 1 := by rfl
      simp only [hg0, hg1, hp0, hp1, replace_own_reward, zero_mul, add_zero]
      unfold FiniteMarkovDecisionProblem.policyGap
      rw [wait_base_value, wait_wage_value]
      norm_num [jobSearch, half, wageDirection, FiniteMarkovDecisionProblem.replaceReward,
        FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation])
  refine ⟨θ, ?_, hne⟩
  have htp : twoPrices 1 1 = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num [twoPrices]
  have hsgn (i : Fin 2) : θ i = 1 ∨ θ i = -1 := by
    have h := hcorner i
    rw [htp] at h
    simp only [Pi.zero_apply, sub_zero] at h
    exact (abs_eq (by norm_num)).mp h
  have hθ : θ = twoPrices (θ 0) (θ 1) := by
    funext i
    fin_cases i <;> simp [twoPrices]
  rcases hsgn 0 with h0 | h0 <;> rcases hsgn 1 with h1 | h1
  · exfalso
    apply hne
    rw [hθ, h0, h1]
    exact (wait_polyhedron_iff 1 1).mpr (by norm_num)
  · rw [hθ, h0, h1]
  · exfalso
    apply hne
    rw [hθ, h0, h1]
    exact (wait_polyhedron_iff (-1) 1).mpr (by norm_num)
  · exfalso
    apply hne
    rw [hθ, h0, h1]
    exact (wait_polyhedron_iff (-1) (-1)).mpr (by norm_num)

#print axioms FiniteMarkovDecisionProblem.adverseRewardCorner_abs
#print axioms FiniteMarkovDecisionProblem.multiReward_gap_adverseRewardCorner
#print axioms FiniteMarkovDecisionProblem.multiReward_robustBox_corner_iff
#print axioms wait_corner_gap
#print axioms wait_bad_corner

end MathEconLibTest.BellmanRewardChambers


