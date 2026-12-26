/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib

/-!
# Scalar stationary-policy experiments

A single absorbing state pays either zero or one forever. At discount 1/2,
overriding a nonoptimal baseline gains exactly two. Adding three to both rewards
changes levels but not this experiment. Measuring the baseline action alone
cannot distinguish the zero-reward model from the unit-bonus model.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest

/-- A unit bonus for choosing the second action in a single absorbing state. -/
def scalarBonusModel : Model Unit Bool where
  menu := fun _ ↦ Finset.univ
  available := fun _ ↦ Finset.univ_nonempty
  row := fun _ _ ↦ FinDist.pure ()
  reward := fun _ a ↦ if a then 1 else 0

private def halfDiscount : ℝ≥0 := 1 / 2
private theorem halfDiscount_lt_one : halfDiscount < 1 := by norm_num [halfDiscount]
private def baseline (_ : Unit) : Bool := false

theorem scalarBonus_baseline_value :
    policyValue scalarBonusModel halfDiscount halfDiscount_lt_one baseline = 0 := by
  symm
  apply eq_policyValue scalarBonusModel halfDiscount halfDiscount_lt_one baseline
  funext s
  cases s
  norm_num [policyStep, score, scalarBonusModel, baseline, FinDist.expect_pure]

theorem scalarBonus_override_value :
    policyValue scalarBonusModel halfDiscount halfDiscount_lt_one (singleStatePolicy baseline () true) =
      fun _ ↦ 2 := by
  symm
  apply eq_policyValue scalarBonusModel halfDiscount halfDiscount_lt_one _
  funext s
  cases s
  norm_num [policyStep, score, scalarBonusModel, FinDist.expect_pure, halfDiscount]

theorem scalarBonus_gain_two :
    singleStateImprovement scalarBonusModel halfDiscount halfDiscount_lt_one baseline () true = 2 := by
  unfold singleStateImprovement
  rw [scalarBonus_override_value, scalarBonus_baseline_value]
  simp

theorem scalarBonus_response_two :
    singleStateResponse scalarBonusModel halfDiscount halfDiscount_lt_one baseline () true () = 2 := by
  have h := singleStateImprovement_eq_mul_response scalarBonusModel halfDiscount
    halfDiscount_lt_one baseline () true
  rw [scalarBonus_gain_two, scalarBonus_baseline_value] at h
  norm_num [score, scalarBonusModel, FinDist.expect_pure, halfDiscount] at h
  exact h.symm

/-- Apply the potential-equivalence theorem to a common level shift. -/
theorem scalarBonus_uniform_shift (s : Unit) (a : Bool) :
    singleStateImprovement
        {scalarBonusModel with reward := fun t b ↦ scalarBonusModel.reward t b + 3}
        halfDiscount halfDiscount_lt_one baseline s a =
      singleStateImprovement scalarBonusModel halfDiscount halfDiscount_lt_one baseline s a := by
  have he := (singleStateImprovement_eq_iff_potential scalarBonusModel halfDiscount halfDiscount_lt_one
    (fun t b ↦ scalarBonusModel.reward t b + 3) baseline (by intro t; simp [scalarBonusModel])).2
    ⟨fun _ ↦ -6, by
      intro t b _
      cases t
      simp [score, scalarBonusModel, FinDist.expect_pure, halfDiscount]
      ring⟩
  exact he s a (by simp [scalarBonusModel])

/-- Omitting the unchosen action leaves an experiment that cannot identify
the other reward, even with fixed menus and dynamics. -/
theorem scalarBonus_omitted_action :
    singleStateImprovement {scalarBonusModel with reward := fun _ _ ↦ 0}
        halfDiscount halfDiscount_lt_one baseline () false =
      singleStateImprovement scalarBonusModel halfDiscount halfDiscount_lt_one baseline () false ∧
    singleStateImprovement {scalarBonusModel with reward := fun _ _ ↦ 0}
        halfDiscount halfDiscount_lt_one baseline () true ≠
      singleStateImprovement scalarBonusModel halfDiscount halfDiscount_lt_one baseline () true := by
  let Z : Model Unit Bool := {scalarBonusModel with reward := fun _ _ ↦ 0}
  have hz (π : Unit → Bool) : policyValue Z halfDiscount halfDiscount_lt_one π = 0 := by
    symm
    apply eq_policyValue Z halfDiscount halfDiscount_lt_one π
    funext t
    cases t
    simp [policyStep, score, Z, scalarBonusModel, FinDist.expect_pure]
  change singleStateImprovement Z halfDiscount halfDiscount_lt_one baseline () false = _ ∧
    singleStateImprovement Z halfDiscount halfDiscount_lt_one baseline () true ≠ _
  rw [scalarBonus_gain_two]
  unfold singleStateImprovement
  have hbase : singleStatePolicy baseline () false = baseline := by
    funext t
    cases t
    simp [baseline]
  rw [hbase, hz, hz, scalarBonus_baseline_value]
  simp

#print axioms policy_contracts
#print axioms policy_fixed
#print axioms one_le_singleStateResponse
#print axioms singleStateImprovement_eq_mul_response
#print axioms singleStateImprovement_eq_iff_potential
#print axioms singleStateImprovement_eq_iff_relativePolicyValue
#print axioms scalarBonus_gain_two
#print axioms scalarBonus_response_two
#print axioms scalarBonus_uniform_shift
#print axioms scalarBonus_omitted_action

end MathEconLibTest
