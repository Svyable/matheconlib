/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TotalVariationSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative endpoint errors in finite total variation bounds

The oriented payoff-slack identity controls the absolute signed mass of cells
whose payoff is far from its maximizing endpoint. This is a weighted tail
certificate, not a bound on the number of cells or on their ordinary probability
under either law. It uses the half-L1 convention of #804 and the exact slack
identity of #2036.
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- Distance from the maximizing endpoint for the oriented difference of expectations.
On equal-mass cells the convention does not affect any weighted conclusion. -/
def endpointError (p q : FinDist α) (f : α → ℝ) (l u : ℝ) (x : α) : ℝ :=
  if q.pmf x ≤ p.pmf x then u - f x else f x - l

/-- Absolute signed mass on cells whose endpoint error is at least the threshold. -/
def endpointErrorMass (p q : FinDist α) (f : α → ℝ) (l u η : ℝ) : ℝ :=
  ∑ x, if η ≤ endpointError p q f l u x then |p.pmf x - q.pmf x| else 0

/-- The endpoint error weighted by absolute signed mass is exactly the oriented payoff slack. -/
theorem sum_abs_mul_endpointError (p q : FinDist α) (f : α → ℝ) (l u : ℝ) :
    ∑ x, |p.pmf x - q.pmf x| * endpointError p q f l u x =
      p.tv q * (u - l) - (p.expect f - q.expect f) := by
  rw [tv_mul_sub_expect_sub_eq p q f l u]
  apply Finset.sum_congr rfl
  intro x _
  unfold endpointError
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_sub]

/-- Bad signed mass is bounded both by total absolute signed mass and by slack divided
by the positive error threshold. No probability normalization of the signed mass is used. -/
theorem endpointErrorMass_le (p q : FinDist α) (f : α → ℝ) (l u η : ℝ)
    (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u) (hη : 0 < η) :
    endpointErrorMass p q f l u η ≤
      min (2 * p.tv q) ((p.tv q * (u - l) - (p.expect f - q.expect f)) / η) := by
  have htotal : endpointErrorMass p q f l u η ≤ ∑ x, |p.pmf x - q.pmf x| := by
    unfold endpointErrorMass
    apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hnonneg (x : α) : 0 ≤ endpointError p q f l u x := by
    unfold endpointError
    split_ifs
    · exact sub_nonneg.mpr (hu x)
    · exact sub_nonneg.mpr (hl x)
  have hscaled : endpointErrorMass p q f l u η * η ≤
      ∑ x, |p.pmf x - q.pmf x| * endpointError p q f l u x := by
    unfold endpointErrorMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    · rw [zero_mul]
      exact mul_nonneg (abs_nonneg _) (hnonneg x)
  rw [sum_abs_mul_endpointError p q f l u] at hscaled
  refine le_min ?_ ((le_div_iff₀ hη).mpr hscaled)
  unfold tv
  linarith only [htotal]

/-- An approximately maximizing bounded payoff has little signed mass on cells far from
their maximizing endpoints. The comparison ranges over every payoff in the same interval;
the existing attaining payoff eliminates any separate assumption about the optimum value. -/
theorem endpointErrorMass_le_of_nearOptimal (p q : FinDist α) (f : α → ℝ)
    (l u η ε : ℝ) (hlu : l ≤ u) (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u)
    (hη : 0 < η)
    (hopt : ∀ g : α → ℝ, (∀ x, l ≤ g x) → (∀ x, g x ≤ u) →
      p.expect g - q.expect g ≤ p.expect f - q.expect f + ε) :
    endpointErrorMass p q f l u η ≤ min (2 * p.tv q) (ε / η) := by
  obtain ⟨g, hgl, hgu, hg⟩ := exists_expect_sub_eq_tv_mul p q l u hlu
  have h := hopt g hgl hgu
  rw [hg] at h
  have hgap : p.tv q * (u - l) - (p.expect f - q.expect f) ≤ ε := by
    linarith only [h]
  exact (endpointErrorMass_le p q f l u η hl hu hη).trans
    (min_le_min_left _ (div_le_div_of_nonneg_right hgap hη.le))

end MathEconLib.Probability.FinDist
