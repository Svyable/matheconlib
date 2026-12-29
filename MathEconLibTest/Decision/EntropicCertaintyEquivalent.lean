/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Entropic certainty equivalents through the public import

Compile-time pins for `MathEconLib.Decision.EntropicCertaintyEquivalent`, reached only through
the public root `MathEconLib`. The worked examples are the equal-probability lottery of #500
and the strict concavity comparison of #525, together with concrete Gibbs attainment.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision Real

variable {α : Type*} [Fintype α]

/-! ### Public-import pins -/

example (γ : ℝ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x = -Real.log (d.expect (fun a ↦ Real.exp (-γ * x a))) / γ :=
  rfl

example (γ : ℝ) (d : FinDist α) (x : α → ℝ) :
    0 < d.expect (fun a ↦ Real.exp (-γ * x a)) :=
  expect_exp_neg_mul_pos γ d x

example {γ : ℝ} (hγ : γ ≠ 0) (d : FinDist α) (x : α → ℝ) :
    IsCertaintyEquivalent (fun z ↦ -Real.exp (-γ * z)) Set.univ d x (entropicCE γ d x) :=
  entropicCE_isCertaintyEquivalent hγ d x

example {γ : ℝ} (hγ : 0 < γ) {q d : FinDist α} (h : q.support ⊆ d.support) (x : α → ℝ) :
    entropicCE γ d x ≤ q.expect x + FinDist.klDivReal q d h / γ :=
  entropicCE_le_variational hγ h x

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x =
      (d.tilt (fun a ↦ -γ * x a)).expect x +
        FinDist.klDivReal (d.tilt (fun a ↦ -γ * x a)) d
          (FinDist.support_tilt_subset d _) / γ :=
  entropicCE_eq_tilt_objective hγ d x

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    IsLeast
      { r : ℝ | ∃ (q : FinDist α) (h : q.support ⊆ d.support),
          r = q.expect x + FinDist.klDivReal q d h / γ }
      (entropicCE γ d x) :=
  entropicCE_isLeast_variational hγ d x

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x ≤ d.expect x :=
  entropicCE_le_expect hγ d x

example {γ : ℝ} (hγ : γ ≠ 0) (d : FinDist α) (x : α → ℝ) (c : ℝ) :
    entropicCE γ d (fun a ↦ x a + c) = entropicCE γ d x + c :=
  entropicCE_add_const hγ d x c

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) :
    ConcaveOn ℝ (Set.univ : Set (α → ℝ)) (fun x ↦ entropicCE γ d x) :=
  concaveOn_entropicCE hγ d

/-! ### #500: equal-probability payoffs `-log 2` and `log 2` -/

/-- Fair coin used in the #500 and #525 examples. -/
noncomputable def coin : FinDist Bool :=
  FinDist.uniform

/-- Payoffs `-log 2` at `true` and `log 2` at `false`. -/
noncomputable def payoff500 : Bool → ℝ :=
  fun b ↦ if b then -Real.log 2 else Real.log 2

lemma coin_expect_payoff500 : coin.expect payoff500 = 0 := by
  simp only [coin, payoff500, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    Fintype.card_bool, smul_eq_mul]
  norm_num

lemma coin_expect_exp_neg_payoff500 :
    coin.expect (fun a ↦ Real.exp (-(1 : ℝ) * payoff500 a)) = 5 / 4 := by
  simp only [coin, payoff500, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    Fintype.card_bool, smul_eq_mul]
  have htwo : (0 : ℝ) < 2 := by norm_num
  simp [Real.exp_neg, Real.exp_log htwo]
  norm_num

/-- #500: the entropic certainty equivalent is `-log (5/4)`. -/
example : entropicCE 1 coin payoff500 = -Real.log (5 / 4) := by
  simp only [entropicCE, coin_expect_exp_neg_payoff500]
  norm_num

/-- #500: the mean payoff is zero, so the risk premium is strictly positive. -/
example : entropicCE 1 coin payoff500 < coin.expect payoff500 := by
  rw [coin_expect_payoff500]
  have hCE : entropicCE 1 coin payoff500 = -Real.log (5 / 4) := by
    simp only [entropicCE, coin_expect_exp_neg_payoff500]
    norm_num
  rw [hCE]
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  linarith

/-- #500: a sure payment shifts the certainty equivalent by that payment. -/
example (c : ℝ) :
    entropicCE 1 coin (fun a ↦ payoff500 a + c) = entropicCE 1 coin payoff500 + c :=
  entropicCE_add_const (by norm_num) coin payoff500 c

/-- #500: the CARA certainty-equivalent predicate holds at the entropic value. -/
example :
    IsCertaintyEquivalent (fun z ↦ -Real.exp (-(1 : ℝ) * z)) Set.univ coin payoff500
      (entropicCE 1 coin payoff500) :=
  entropicCE_isCertaintyEquivalent (by norm_num) coin payoff500

/-! ### Gibbs attainment on the #500 lottery -/

/-- The Gibbs optimizer of the #500 lottery attains the variational objective. -/
example :
    entropicCE 1 coin payoff500 =
      (coin.tilt (fun a ↦ -(1 : ℝ) * payoff500 a)).expect payoff500 +
        FinDist.klDivReal (coin.tilt (fun a ↦ -(1 : ℝ) * payoff500 a)) coin
          (FinDist.support_tilt_subset coin _) / 1 :=
  entropicCE_eq_tilt_objective (by norm_num) coin payoff500

/-- The #500 tilt puts mass `4/5` on the high-utility state `true`. -/
example : (coin.tilt (fun a ↦ -(1 : ℝ) * payoff500 a)).pmf true = 4 / 5 := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  rw [FinDist.tilt_pmf, coin_expect_exp_neg_payoff500]
  simp [coin, payoff500, Fintype.card_bool, Real.exp_log htwo]

/-! ### #525: strict concavity on the equal mixture of `x` and `-x` -/

/-- Opposite payoffs `log 2` at `true` and `-log 2` at `false`. -/
noncomputable def payoff525 : Bool → ℝ :=
  fun b ↦ -payoff500 b

lemma coin_expect_exp_neg_payoff525 :
    coin.expect (fun a ↦ Real.exp (-(1 : ℝ) * payoff525 a)) = 5 / 4 := by
  simp only [coin, payoff525, payoff500, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf, Fintype.card_bool, smul_eq_mul]
  have htwo : (0 : ℝ) < 2 := by norm_num
  simp [Real.exp_log htwo, Real.exp_neg]
  norm_num

example : entropicCE 1 coin payoff525 = -Real.log (5 / 4) := by
  simp only [entropicCE, coin_expect_exp_neg_payoff525]
  norm_num

lemma coin_expect_exp_zero :
    coin.expect (fun _ ↦ Real.exp (-(1 : ℝ) * (0 : ℝ))) = 1 := by
  simp [coin, FinDist.expect_const, Real.exp_zero]

example : entropicCE 1 coin (fun _ ↦ (0 : ℝ)) = 0 := by
  simp only [entropicCE, coin_expect_exp_zero, Real.log_one]
  norm_num

/-- #525: the equal mixture of the two payoff vectors is the zero lottery, and the concavity
inequality is strict. -/
example :
    entropicCE 1 coin (fun a ↦ (1 / 2 : ℝ) * payoff500 a + (1 / 2 : ℝ) * payoff525 a) >
      (1 / 2 : ℝ) * entropicCE 1 coin payoff500 +
        (1 / 2 : ℝ) * entropicCE 1 coin payoff525 := by
  have hmix : (fun a ↦ (1 / 2 : ℝ) * payoff500 a + (1 / 2 : ℝ) * payoff525 a) =
      fun _ ↦ (0 : ℝ) := by
    funext a
    simp [payoff525]
  have hCE0 : entropicCE 1 coin (fun _ ↦ (0 : ℝ)) = 0 := by
    simp only [entropicCE, coin_expect_exp_zero, Real.log_one]
    norm_num
  have hCEx : entropicCE 1 coin payoff500 = -Real.log (5 / 4) := by
    simp only [entropicCE, coin_expect_exp_neg_payoff500]
    norm_num
  have hCEy : entropicCE 1 coin payoff525 = -Real.log (5 / 4) := by
    simp only [entropicCE, coin_expect_exp_neg_payoff525]
    norm_num
  rw [hmix, hCE0, hCEx, hCEy]
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  linarith
