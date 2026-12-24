/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Monotone Gibbs budget through the public import

Compile-time pins for `MathEconLib.Decision.GibbsBudgetMonotone`, reached only through the public
root `MathEconLib`, and a premise-removal control: monotonicity fails on negative `γ`.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.Decision

section Pins

variable {α : Type} [Fintype α] (d : FinDist α) (x : α → ℝ)

example (γ : ℝ) :
    HasDerivAt (fun g ↦ gibbsBudget g d x) (γ * gibbsVar d x γ) γ :=
  hasDerivAt_gibbsBudget d x γ

example (γ : ℝ) : 0 ≤ gibbsVar d x γ := gibbsVar_nonneg d x γ

example : MonotoneOn (fun g ↦ gibbsBudget g d x) (Set.Ici 0) := monotoneOn_gibbsBudget d x

example : Continuous fun g ↦ gibbsBudget g d x := continuous_gibbsBudget d x

example (γ c : ℝ) : gibbsBudget γ d (fun _ ↦ c) = 0 := gibbsBudget_const d γ c

example (γ : ℝ) :
    gibbsBudget γ d x = -γ * (gibbsN d x γ / gibbsZ d x γ) - Real.log (gibbsZ d x γ) :=
  gibbsBudget_eq d x γ

end Pins

/-! ### Premise-removal control -/

/-- Indicator payoff on `Bool`. -/
noncomputable def bit : Bool → ℝ
  | true => 1
  | false => 0

/-- A fair coin. -/
noncomputable def fairCoin : FinDist Bool := bernoulliBool (1 / 2) (by norm_num) (by norm_num)

lemma gibbsN_fairCoin_pos (γ : ℝ) : 0 < gibbsN fairCoin bit γ := by
  rw [gibbsN, Fintype.sum_bool]
  simp only [bit, fairCoin, bernoulliBool_pmf_true, bernoulliBool_pmf_false]
  norm_num
  positivity

lemma gibbsN_lt_gibbsZ_fairCoin (γ : ℝ) : gibbsN fairCoin bit γ < gibbsZ fairCoin bit γ := by
  rw [gibbsN, gibbsZ, Fintype.sum_bool, Fintype.sum_bool]
  simp only [bit, fairCoin, bernoulliBool_pmf_true, bernoulliBool_pmf_false]
  norm_num

lemma gibbsVar_fairCoin_pos (γ : ℝ) : 0 < gibbsVar fairCoin bit γ := by
  have hMN : gibbsM fairCoin bit γ = gibbsN fairCoin bit γ := by
    rw [gibbsM, gibbsN, Fintype.sum_bool, Fintype.sum_bool]
    simp only [bit]
    ring
  have hZ := gibbsZ_pos fairCoin bit γ
  have ht0 : 0 < gibbsN fairCoin bit γ / gibbsZ fairCoin bit γ :=
    div_pos (gibbsN_fairCoin_pos γ) hZ
  have ht1 : gibbsN fairCoin bit γ / gibbsZ fairCoin bit γ < 1 :=
    (div_lt_one hZ).2 (gibbsN_lt_gibbsZ_fairCoin γ)
  rw [gibbsVar, hMN]
  nlinarith

/-- **Monotonicity needs `γ ≥ 0`.** For a fair coin and an indicator payoff, the tilted variance
is positive, so the budget strictly decreases on `γ ≤ 0`: it is not monotone on all of `ℝ`. -/
example : ¬ MonotoneOn (fun g ↦ gibbsBudget g fairCoin bit) Set.univ := by
  intro hmono
  have hanti : StrictAntiOn (fun g ↦ gibbsBudget g fairCoin bit) (Set.Iic 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun g ↦ g * gibbsVar fairCoin bit g)
      (convex_Iic 0) (continuous_gibbsBudget fairCoin bit).continuousOn
      (fun g _ ↦ (hasDerivAt_gibbsBudget fairCoin bit g).hasDerivWithinAt) ?_
    intro g hg
    rw [interior_Iic] at hg
    exact mul_neg_of_neg_of_pos hg (gibbsVar_fairCoin_pos g)
  have hlt := hanti (Set.mem_Iic.2 (by norm_num : (-1 : ℝ) ≤ 0)) (Set.mem_Iic.2 le_rfl)
    (by norm_num : (-1 : ℝ) < 0)
  have hle := hmono (Set.mem_univ (-1 : ℝ)) (Set.mem_univ 0) (by norm_num)
  exact absurd hle (not_le.2 hlt)
