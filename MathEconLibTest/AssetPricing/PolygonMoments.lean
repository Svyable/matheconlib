/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PolygonMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moment-only realization versus fixed marginal distributions

The four-state example cancels standard deviations three, four and five.
If each marginal is instead the symmetric two-point law at precisely its
two specified endpoints, cancellation is impossible and the minimum
variance is four.
-/

@[expose] public noncomputable section

open BigOperators
open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.PolygonMoments

namespace MathEconLibTest.PolygonMoments

variable {Ω : Type*} [Fintype Ω]

/-- Even with unrestricted dependence, the fixed symmetric two-point
marginals cannot give variance below four: every realized sum has
magnitude at least two. Zero mean is explicitly supplied for each. -/
theorem fixed_three_four_five_lower (p : FinDist Ω) (x y z : Ω → ℝ)
    (hx : p.expect x = 0) (hy : p.expect y = 0) (hz : p.expect z = 0)
    (vx : ∀ s, x s = 3 ∨ x s = -3)
    (vy : ∀ s, y s = 4 ∨ y s = -4)
    (vz : ∀ s, z s = 5 ∨ z s = -5) :
    4 ≤ cov p (x+y+z) (x+y+z) := by
  have he : p.expect (x+y+z) = 0 := by
    rw [FinDist.expect_add,FinDist.expect_add,hx,hy,hz,zero_add,zero_add]
  rw [variance_eq,he,← p.expect_const (4 : ℝ)]
  apply p.expect_mono
  intro s
  rcases vx s with h₁|h₁ <;> rcases vy s with h₂|h₂ <;> rcases vz s with h₃|h₃ <;>
    norm_num [Pi.add_apply,h₁,h₂,h₃]

def X (s : Bool × Bool) : ℝ := 3*sign s.1
def Y (s : Bool × Bool) : ℝ := 4*sign s.2
def Z (s : Bool × Bool) : ℝ := -3*sign s.1-4*sign s.2

/-- The moment-only construction has means zero, variances 9, 16, 25,
and an identically zero total. -/
theorem moment_only_three_four_five :
    fourLaw.expect X = 0 ∧ fourLaw.expect Y = 0 ∧ fourLaw.expect Z = 0 ∧
    cov fourLaw X X = 9 ∧ cov fourLaw Y Y = 16 ∧ cov fourLaw Z Z = 25 ∧
    X+Y+Z = 0 := by
  have hx : fourLaw.expect X = 0 := by
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [X,sign,Fintype.sum_bool,Fintype.card_prod]
  have hy : fourLaw.expect Y = 0 := by
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Y,sign,Fintype.sum_bool,Fintype.card_prod]
  have hz : fourLaw.expect Z = 0 := by
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Z,sign,Fintype.sum_bool,Fintype.card_prod]
  refine ⟨hx,hy,hz,?_,?_,?_,?_⟩
  · rw [variance_eq,hx]
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [X,sign,Fintype.sum_bool,Fintype.card_prod]
  · rw [variance_eq,hy]
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Y,sign,Fintype.sum_bool,Fintype.card_prod]
  · rw [variance_eq,hz]
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Z,sign,Fintype.sum_bool,Fintype.card_prod]
  · funext s
    simp only [X,Y,Z,Pi.add_apply,Pi.zero_apply]
    ring

def Yfixed (s : Bool × Bool) : ℝ := 4*sign s.1
def Zfixed (s : Bool × Bool) : ℝ := -5*sign s.1

/-- Fixed two-point marginals attain the lower bound by a common sign and
opposite sign on the five-unit exposure. -/
theorem fixed_three_four_five_attained :
    fourLaw.expect X = 0 ∧ fourLaw.expect Yfixed = 0 ∧ fourLaw.expect Zfixed = 0 ∧
    (∀ s, X s = 3 ∨ X s = -3) ∧
    (∀ s, Yfixed s = 4 ∨ Yfixed s = -4) ∧
    (∀ s, Zfixed s = 5 ∨ Zfixed s = -5) ∧
    cov fourLaw (X+Yfixed+Zfixed) (X+Yfixed+Zfixed) = 4 := by
  have hx := moment_only_three_four_five.1
  have hy : fourLaw.expect Yfixed = 0 := by
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Yfixed,sign,Fintype.sum_bool,Fintype.card_prod]
  have hz : fourLaw.expect Zfixed = 0 := by
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [Zfixed,sign,Fintype.sum_bool,Fintype.card_prod]
  refine ⟨hx,hy,hz,?_,?_,?_,?_⟩
  · intro s
    rcases s with ⟨b,c⟩
    cases b <;> norm_num [X,sign]
  · intro s
    rcases s with ⟨b,c⟩
    cases b <;> norm_num [Yfixed,sign]
  · intro s
    rcases s with ⟨b,c⟩
    cases b <;> norm_num [Zfixed,sign]
  · have hm : fourLaw.expect (X+Yfixed+Zfixed) = 0 := by
      rw [FinDist.expect_add,FinDist.expect_add,hx,hy,hz,zero_add,zero_add]
    rw [variance_eq,hm]
    unfold fourLaw
    rw [FinDist.expect_uniform,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    norm_num [X,Yfixed,Zfixed,sign,Fintype.sum_bool,Fintype.card_prod,Pi.add_apply]

end MathEconLibTest.PolygonMoments
