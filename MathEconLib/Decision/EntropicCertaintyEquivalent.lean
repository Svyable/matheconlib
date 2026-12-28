/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.CertaintyEquivalent
public import MathEconLib.Probability.FinDist.KullbackLeibler

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropic certainty equivalents of finite payoff lotteries

For a risk-aversion coefficient `γ > 0`, the entropic certainty equivalent of a finite payoff
lottery `(d, x)` is
`C_γ(d, x) = -log (E_d[exp (-γ x)]) / γ`.
It is the unique certainty equivalent of the CARA utility `z ↦ -exp (-γ z)` on `ℝ`.

The Donsker–Varadhan formula identifies the same number with the variational minimum
`min { E_q[x] + KL(q ‖ d) / γ : q.support ⊆ d.support }`,
attained at the Gibbs optimizer `d.tilt (fun a ↦ -γ * x a)`. The inequality `C_γ ≤ E_d[x]`,
translation equivariance, and concavity in the payoff vector all follow from that identity.

## Main definitions

* `MathEconLib.Decision.entropicCE`: Entropic certainty equivalent of a finite payoff lottery.

## Main statements

* `entropicCE_isCertaintyEquivalent`: The entropic value is a certainty equivalent of CARA utility.
* `entropicCE_eq_tilt_objective`: Exact attainment at the Gibbs optimizer for `γ > 0`.
* `entropicCE_isLeast_variational`: The entropic value is the least variational objective.
* `entropicCE_le_expect`: The entropic certainty equivalent is at most the expected payoff.
* `entropicCE_add_const`: Adding a sure payment shifts the certainty equivalent by that payment.
* `concaveOn_entropicCE`: For fixed `d` and `γ > 0`, the certainty equivalent is concave in `x`.

## References

* T. Sargent and J. Stachurski, *Dynamic Programming*, Vol. 1, Example 7.3.2 and Exercise 7.3.8.
* H. Föllmer and A. Schied, *Stochastic Finance*, 4th ed., §4.2.
* Robert Kirkby, `CertaintyEquivalents.lean`, Apache-2.0, as cited in issues #500 and #525.

## Tags

certainty equivalent, entropic, CARA, Donsker–Varadhan, Gibbs optimizer, risk aversion
-/

@[expose] public section

open MathEconLib.Probability Real

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α]

/-- Entropic certainty equivalent of the finite payoff lottery `(d, x)` at risk aversion `γ`.
The defining formula uses the natural exponential and logarithm. The economic theorems below
require `γ > 0`. -/
noncomputable def entropicCE (γ : ℝ) (d : FinDist α) (x : α → ℝ) : ℝ :=
  -Real.log (d.expect (fun a ↦ Real.exp (-γ * x a))) / γ

/-- The exponential moment appearing in the entropic certainty equivalent is positive. -/
lemma expect_exp_neg_mul_pos (γ : ℝ) (d : FinDist α) (x : α → ℝ) :
    0 < d.expect (fun a ↦ Real.exp (-γ * x a)) :=
  FinDist.expect_exp_pos d _

/-- The entropic certainty equivalent is a certainty equivalent of CARA utility
`z ↦ -exp (-γ z)` on `ℝ`, for every `γ ≠ 0`. -/
lemma entropicCE_isCertaintyEquivalent {γ : ℝ} (hγ : γ ≠ 0) (d : FinDist α) (x : α → ℝ) :
    IsCertaintyEquivalent (fun z ↦ -Real.exp (-γ * z)) Set.univ d x (entropicCE γ d x) := by
  refine ⟨Set.mem_univ _, ?_⟩
  have hpos := expect_exp_neg_mul_pos γ d x
  have hmul : -γ * entropicCE γ d x =
      Real.log (d.expect (fun a ↦ Real.exp (-γ * x a))) := by
    simp [entropicCE]
    field_simp [hγ]
  have hexp : Real.exp (-γ * entropicCE γ d x) =
      d.expect (fun a ↦ Real.exp (-γ * x a)) := by
    rw [hmul, Real.exp_log hpos]
  have hneg : d.expect (fun a ↦ -Real.exp (-γ * x a)) =
      -d.expect (fun a ↦ Real.exp (-γ * x a)) := by
    simp [FinDist.expect, Finset.sum_neg_distrib, mul_neg]
  change -Real.exp (-γ * entropicCE γ d x) =
    d.expect ((fun z ↦ -Real.exp (-γ * z)) ∘ x)
  rw [hexp]
  simpa [Function.comp_def] using hneg.symm

/-- For `γ > 0`, every posterior supported on `d` has variational objective at least the
entropic certainty equivalent. -/
lemma entropicCE_le_variational {γ : ℝ} (hγ : 0 < γ) {q d : FinDist α}
    (h : q.support ⊆ d.support) (x : α → ℝ) :
    entropicCE γ d x ≤ q.expect x + FinDist.klDivReal q d h / γ := by
  have hDV := FinDist.expect_le_klDivReal_add_log_expect_exp h (fun a ↦ -γ * x a)
  have hexpect : q.expect (fun a ↦ -γ * x a) = -γ * q.expect x := by
    simp [FinDist.expect, Finset.mul_sum, mul_left_comm, smul_eq_mul]
  have hbound : -γ * q.expect x ≤
      FinDist.klDivReal q d h + Real.log (d.expect fun a ↦ Real.exp (-γ * x a)) := by
    rwa [hexpect] at hDV
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hCE : γ * entropicCE γ d x =
      -Real.log (d.expect fun a ↦ Real.exp (-γ * x a)) := by
    rw [entropicCE, mul_div_cancel₀ _ hγ0]
  have hobj : γ * (q.expect x + FinDist.klDivReal q d h / γ) =
      γ * q.expect x + FinDist.klDivReal q d h := by
    field_simp [hγ0]
  refine (mul_le_mul_iff_of_pos_left hγ).1 ?_
  rw [hCE, hobj]
  linarith

/-- For `γ > 0`, the Gibbs optimizer `d.tilt (fun a ↦ -γ * x a)` attains the entropic
certainty equivalent. -/
lemma entropicCE_eq_tilt_objective {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x =
      (d.tilt (fun a ↦ -γ * x a)).expect x +
        FinDist.klDivReal (d.tilt (fun a ↦ -γ * x a)) d
          (FinDist.support_tilt_subset d _) / γ := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hattain := FinDist.tilt_expect_sub_klDivReal d (fun a ↦ -γ * x a)
  have hexpect : (d.tilt (fun a ↦ -γ * x a)).expect (fun a ↦ -γ * x a) =
      -γ * (d.tilt (fun a ↦ -γ * x a)).expect x := by
    simp [FinDist.expect, Finset.mul_sum, mul_left_comm, smul_eq_mul]
  rw [hexpect] at hattain
  have hCE : γ * entropicCE γ d x =
      -Real.log (d.expect fun a ↦ Real.exp (-γ * x a)) := by
    rw [entropicCE, mul_div_cancel₀ _ hγ0]
  have hobj : γ * ((d.tilt (fun a ↦ -γ * x a)).expect x +
      FinDist.klDivReal (d.tilt (fun a ↦ -γ * x a)) d
        (FinDist.support_tilt_subset d _) / γ) =
      γ * (d.tilt (fun a ↦ -γ * x a)).expect x +
        FinDist.klDivReal (d.tilt (fun a ↦ -γ * x a)) d
          (FinDist.support_tilt_subset d _) := by
    field_simp [hγ0]
  refine mul_left_cancel₀ hγ0 ?_
  rw [hCE, hobj]
  linarith

/-- For `γ > 0`, the entropic certainty equivalent is the least variational objective over
posteriors supported on the prior. -/
lemma entropicCE_isLeast_variational {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    IsLeast
      { r : ℝ | ∃ (q : FinDist α) (h : q.support ⊆ d.support),
          r = q.expect x + FinDist.klDivReal q d h / γ }
      (entropicCE γ d x) := by
  refine ⟨⟨d.tilt (fun a ↦ -γ * x a), FinDist.support_tilt_subset d _,
      entropicCE_eq_tilt_objective hγ d x⟩, ?_⟩
  rintro r ⟨q, h, rfl⟩
  exact entropicCE_le_variational hγ h x

/-- For `γ > 0`, the entropic certainty equivalent is at most the expected payoff. -/
lemma entropicCE_le_expect {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x ≤ d.expect x := by
  have h := entropicCE_le_variational hγ (q := d) (Finset.Subset.refl _) x
  simpa [FinDist.klDivReal_self] using h

/-- Adding a sure payment `c` shifts the entropic certainty equivalent by `c`. -/
lemma entropicCE_add_const {γ : ℝ} (hγ : γ ≠ 0) (d : FinDist α) (x : α → ℝ) (c : ℝ) :
    entropicCE γ d (fun a ↦ x a + c) = entropicCE γ d x + c := by
  have hpos := expect_exp_neg_mul_pos γ d x
  have hexp : d.expect (fun a ↦ Real.exp (-γ * (x a + c))) =
      Real.exp (-γ * c) * d.expect (fun a ↦ Real.exp (-γ * x a)) := by
    simp only [FinDist.expect, smul_eq_mul]
    have : ∀ a, Real.exp (-γ * (x a + c)) =
        Real.exp (-γ * c) * Real.exp (-γ * x a) := fun a ↦ by
      rw [← Real.exp_add]
      ring_nf
    simp_rw [this, mul_left_comm, ← Finset.mul_sum]
  have hlog : Real.log (d.expect (fun a ↦ Real.exp (-γ * (x a + c)))) =
      -γ * c + Real.log (d.expect (fun a ↦ Real.exp (-γ * x a))) := by
    rw [hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  simp only [entropicCE]
  have hleft : (fun a ↦ Real.exp (-γ * (fun a ↦ x a + c) a)) =
      fun a ↦ Real.exp (-γ * (x a + c)) := rfl
  have hright : (fun a ↦ Real.exp (-γ * x a)) = fun a ↦ Real.exp (-γ * x a) := rfl
  rw [hleft, hright, hlog]
  field_simp [hγ]
  ring

/-- For fixed `d` and `γ > 0`, the entropic certainty equivalent is concave in the payoff
vector. -/
lemma concaveOn_entropicCE {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) :
    ConcaveOn ℝ (Set.univ : Set (α → ℝ)) (fun x ↦ entropicCE γ d x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin (q : FinDist α) :
      q.expect (a • x + b • y) = a * q.expect x + b * q.expect y := by
    simp [FinDist.expect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm]
  have hforall : ∀ (q : FinDist α) (h : q.support ⊆ d.support),
      a * entropicCE γ d x + b * entropicCE γ d y ≤
        q.expect (a • x + b • y) + FinDist.klDivReal q d h / γ := by
    intro q h
    have hxle := entropicCE_le_variational hγ h x
    have hyle := entropicCE_le_variational hγ h y
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hxle ha)
      (mul_le_mul_of_nonneg_left hyle hb)
    have hobj :
        a * (q.expect x + FinDist.klDivReal q d h / γ) +
          b * (q.expect y + FinDist.klDivReal q d h / γ) =
        q.expect (a • x + b • y) + FinDist.klDivReal q d h / γ := by
      rw [hlin]
      calc
        a * (q.expect x + FinDist.klDivReal q d h / γ) +
            b * (q.expect y + FinDist.klDivReal q d h / γ)
            = a * q.expect x + b * q.expect y + (a + b) * (FinDist.klDivReal q d h / γ) := by
              ring
        _ = a * q.expect x + b * q.expect y + FinDist.klDivReal q d h / γ := by
              rw [hab, one_mul]
    linarith
  have htilt := hforall (d.tilt (fun t ↦ -γ * (a • x + b • y) t))
    (FinDist.support_tilt_subset d _)
  rwa [← entropicCE_eq_tilt_objective hγ d (a • x + b • y)] at htilt

end MathEconLib.Decision
