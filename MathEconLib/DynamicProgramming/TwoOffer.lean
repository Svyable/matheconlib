/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hiring with one past observation

A firm must hire one of two applicants in a fixed order. It compares the first
productivity x with an independent historical draw z from the first population.
If x = z a fair coin selects the applicant. The second productivity y is unknown
when the first decision is made. We condition on any fixed y independent of
both first-population draws.

Inspired by OpenAI, *One Sample Suffices for Matroid Prophet Inequalities
against an Almighty Adversary* (2026), family 111 in github.com/openai/math.
This elementary two-offer proof uses a fixed order and a different rule.
See also Rubinstein, Wang and Weinberg, *Optimal Single-Choice Prophet Inequalities
from Samples* (https://arxiv.org/abs/1911.07945). Their general single-choice
setting allows a sample from each distribution. Here only the first is sampled.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.TwoOffer

/-- Expected realized productivity, averaging only over the tie-breaking coin. -/
noncomputable def payoff (x z y : ℝ) : ℝ :=
  if z < x then x else if x < z then y else (x + y) / 2

private theorem pair (x z y : ℝ) :
    payoff x z y + payoff z x y = max x z + y := by
  rcases lt_trichotomy x z with h | h | h
  · simp [payoff, h, h.not_gt, max_eq_right h.le, add_comm]
  · subst z
    simp only [payoff, lt_self_iff_false, ite_false, max_self]
    ring
  · simp [payoff, h, h.not_gt, max_eq_left h.le]

variable {I : Type*} [Fintype I] (p : FinDist I) (f : I → ℝ) (y : ℝ)

/-- Doubling the expected hire gives the expected better of two first-population
draws plus the second productivity. This accounting identity allows signed payoffs. -/
theorem two_mul_expected_payoff :
    2 * p.expect (fun i => p.expect fun j => payoff (f i) (f j) y) =
      p.expect (fun i => p.expect fun j => max (f i) (f j) + y) := by
  let g (i j : I) := payoff (f i) (f j) y
  have swap : p.expect (fun i => p.expect (g i)) =
      p.expect (fun i => p.expect fun j => g j i) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change 2 * p.expect (fun i => p.expect (g i)) = _
  rw [two_mul]
  calc
    _ = p.expect (fun i => p.expect (g i)) + p.expect (fun i => p.expect fun j => g j i) :=
      congrArg (_ + ·) swap
    _ = _ := by
      rw [← p.expect_add]
      apply congrArg p.expect
      funext i
      rw [Pi.add_apply, ← p.expect_add]
      apply congrArg p.expect
      funext j
      exact pair _ _ _

/-- Relative to a blind fair coin, the observation adds one quarter of the
mean absolute difference between two independent first-population draws. -/
theorem sample_premium :
    p.expect (fun i => p.expect fun j => payoff (f i) (f j) y) - (p.expect f + y) / 2 =
      p.expect (fun i => p.expect fun j => |f i - f j|) / 4 := by
  have expand (x z : ℝ) : |x - z| = (max x z + y) + (max x z + y) - (x + z + (y + y)) := by
    rcases le_total x z with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]
      ring
  have plus (a b : I → ℝ) : p.expect (fun i => a i + b i) = p.expect a + p.expect b :=
    p.expect_add a b
  have minus (a b : I → ℝ) : p.expect (fun i => a i - b i) = p.expect a - p.expect b :=
    p.expect_sub a b
  have h := two_mul_expected_payoff p f y
  simp only [expand, minus, plus, FinDist.expect_const] at h ⊢
  linarith only [h]

/-- The one-sample rule earns at least half the expected full-information payoff. -/
theorem half_prophet (hf : ∀ i, 0 ≤ f i) (hy : 0 ≤ y) :
    p.expect (fun i => max (f i) y) / 2 ≤
      p.expect (fun i => p.expect fun j => payoff (f i) (f j) y) := by
  rw [div_le_iff₀ (zero_lt_two : (0 : ℝ) < 2), mul_comm, two_mul_expected_payoff]
  apply p.expect_mono
  intro i
  calc
    _ = p.expect (fun _ => max (f i) y) := (p.expect_const _).symm
    _ ≤ _ := p.expect_mono _ _ fun j =>
      max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hy))
        (le_add_of_nonneg_left ((hf i).trans (le_max_left _ _)))

/-- Independent second applicant from any finite population. The historical
sample and first applicant are drawn independently from the same population. -/
theorem prophet_le_twice_payoff {J : Type*} [Fintype J] (q : FinDist J) (g : J → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ k, 0 ≤ g k) :
    q.expect (fun k => p.expect fun i => max (f i) (g k)) ≤
      2 * q.expect (fun k => p.expect fun i => p.expect fun j => payoff (f i) (f j) (g k)) := by
  rw [← smul_eq_mul, ← q.expect_smul]
  apply q.expect_mono
  intro k
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact (div_le_iff₀ zero_lt_two).mp (half_prophet p f (g k) hf (hg k))

end MathEconLib.DynamicProgramming.TwoOffer
