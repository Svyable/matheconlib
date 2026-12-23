/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular robust policy evaluation

A finite discounted row evaluation provides an upper certificate for a
continuation operator that is bounded above by every admissible affine row.
This is the minimization-side comparison principle needed for entropy-penalized
robust control (#1032), independent of a particular divergence implementation.

The row reward can include a fixed penalty. When a row attains the envelope at
a supersolution, its exact evaluation lies between the robust fixed point and
one Bellman update; it is itself a supersolution. This is a policy-evaluation
result, not a claim about action optimization, dynamic consistency of
nonrectangular ambiguity sets, or history-dependent equilibria.

The exact transport identity exposes the row-wise defect as a separate
discounted reward; in entropy-penalized evaluation the Gibbs identity
identifies this defect as a KL divergence to the optimal tilted row.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.RectangularRobustEvaluation

variable {S : Type*} [Fintype S]

/-- An affine discounted update with fixed transition rows and rewards.
Rewards may include a fixed row penalty. -/
def rowStep (P : S → FinDist S) (r : S → ℝ) (β : ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  r s + β * (P s).expect v

/-- A fixed row update preserves pointwise order for a nonnegative discount. -/
theorem rowStep_mono (P : S → FinDist S) (r : S → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {v w : S → ℝ} (h : ∀ s, v s ≤ w s) (s : S) :
    rowStep P r β v s ≤ rowStep P r β w s := by
  unfold rowStep
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((P s).expect_mono v w h) hβ) _

/-- Finite discounted comparison principle. No fixed-point existence
assumption is needed: any subsolution is below any supersolution. -/
theorem rowStep_comparison (P : S → FinDist S) (r : S → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {v w : S → ℝ}
    (hv : ∀ s, v s ≤ rowStep P r β v s)
    (hw : ∀ s, rowStep P r β w s ≤ w s) :
    ∀ s, v s ≤ w s := by
  classical
  intro s₀
  by_contra hn
  have hbad : w s₀ < v s₀ := lt_of_not_ge hn
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun t : S => v t - w t) ⟨s₀, Finset.mem_univ _⟩
  have hc : 0 < v s - w s :=
    (sub_pos.mpr hbad).trans_le (hmax s₀ (Finset.mem_univ _))
  have hbound (t : S) : v t ≤ (v s - w s) + w t := by
    have ht := hmax t (Finset.mem_univ _)
    linarith
  have he := (P s).expect_mono v (fun t => (v s - w s) + w t) hbound
  rw [FinDist.expect_const_add] at he
  have hmul := mul_le_mul_of_nonneg_left he hβ₀
  rw [mul_add] at hmul
  have hlo := hv s
  have hhi := hw s
  unfold rowStep at hlo hhi
  have hgap : v s - w s ≤ β * (v s - w s) := by
    linarith only [hlo, hhi, hmul]
  have hpos : 0 < (1 - β) * (v s - w s) :=
    mul_pos (sub_pos.mpr hβ₁) hc
  nlinarith only [hgap, hpos]

/-- Every affine row evaluation dominating the robust operator supplies an
upper certificate for its fixed point. This includes a nonoptimal supported
distortion in the entropy-penalized case. -/
theorem evaluation_upper (T : (S → ℝ) → S → ℝ)
    (P : S → FinDist S) (r : S → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {V J : S → ℝ}
    (hdom : ∀ x s, T x s ≤ rowStep P r β x s)
    (hV : ∀ s, T V s = V s)
    (hJ : ∀ s, rowStep P r β J s = J s) :
    ∀ s, V s ≤ J s := by
  apply rowStep_comparison P r hβ₀ hβ₁
  · intro s
    exact (hV s).symm.le.trans (hdom V s)
  · intro s
    exact (hJ s).le

/-- An arbitrary affine row evaluation dominating the robust operator is
already a robust supersolution, even when the starting table was not. -/
theorem evaluation_supersolution (T : (S → ℝ) → S → ℝ)
    (P : S → FinDist S) (r : S → ℝ) (β : ℝ) {J : S → ℝ}
    (hdom : ∀ x s, T x s ≤ rowStep P r β x s)
    (hJ : ∀ s, rowStep P r β J s = J s) :
    ∀ s, T J s ≤ J s := by
  intro s
  exact (hdom J s).trans (hJ s).le

/-- If the chosen row realizes the robust envelope at a supersolution, exact
row evaluation lies between the robust value and one ordinary robust update.
In particular, repeated evaluation is monotone from the first supersolution. -/
theorem improvement_sandwich (T : (S → ℝ) → S → ℝ)
    (P : S → FinDist S) (r : S → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {V v J : S → ℝ}
    (hdom : ∀ x s, T x s ≤ rowStep P r β x s)
    (hV : ∀ s, T V s = V s)
    (hJ : ∀ s, rowStep P r β J s = J s)
    (hchoose : ∀ s, rowStep P r β v s = T v s)
    (hupper : ∀ s, T v s ≤ v s) :
    ∀ s, V s ≤ J s ∧ J s ≤ T v s ∧ T J s ≤ J s := by
  have hVJ := evaluation_upper T P r hβ₀ hβ₁ hdom hV hJ
  have hJv : ∀ s, J s ≤ v s :=
    rowStep_comparison P r hβ₀ hβ₁
      (fun s => (hJ s).symm.le)
      (fun s => (hchoose s).le.trans (hupper s))
  intro s
  refine ⟨hVJ s, ?_, evaluation_supersolution T P r β hdom hJ s⟩
  exact (hJ s).symm.le.trans
    ((rowStep_mono P r hβ₀ hJv s).trans (hchoose s).le)

/-- The improvement step inherits a pointwise evaluation error bound from
one robust update. For a β-contraction, use ε = sup state error. -/
theorem improvement_error (T : (S → ℝ) → S → ℝ)
    (P : S → FinDist S) (r : S → ℝ) {β ε : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {V v J : S → ℝ}
    (hdom : ∀ x s, T x s ≤ rowStep P r β x s)
    (hV : ∀ s, T V s = V s)
    (hJ : ∀ s, rowStep P r β J s = J s)
    (hchoose : ∀ s, rowStep P r β v s = T v s)
    (hupper : ∀ s, T v s ≤ v s)
    (hbound : ∀ s, T v s - T V s ≤ β * ε) :
    ∀ s, 0 ≤ J s - V s ∧ J s - V s ≤ β * ε := by
  intro s
  have h := improvement_sandwich T P r hβ₀ hβ₁ hdom hV hJ hchoose hupper s
  have hb := hbound s
  rw [hV s] at hb
  exact ⟨sub_nonneg.mpr h.1, (sub_le_sub_right h.2.1 _).trans hb⟩

/-- The performance difference of a fixed row evaluation is exactly the
discounted transport of the table gap plus the supplied row defect.
For an entropy-penalized row, the Gibbs decomposition supplies
`defect s = KL(q_s || q*_s) / γ`. No KL API is assumed here. -/
theorem evaluation_gap_transport
    (P : S → FinDist S) (r : S → ℝ) (β : ℝ) {J V defect : S → ℝ}
    (hJ : ∀ s, rowStep P r β J s = J s)
    (hdefect : ∀ s, rowStep P r β V s - V s = β * defect s)
    (s : S) :
    J s - V s = β * ((P s).expect (J - V) + defect s) := by
  have hs := (P s).expect_add (J - V) V
  rw [show (J - V) + V = J from sub_add_cancel J V] at hs
  have he : (P s).expect (J - V) = (P s).expect J - (P s).expect V := by
    linarith
  calc
    J s - V s = rowStep P r β J s - V s := by rw [hJ s]
    _ = (rowStep P r β V s - V s) + β * (P s).expect (J - V) := by
      unfold rowStep
      rw [he]
      ring
    _ = β * ((P s).expect (J - V) + defect s) := by
      rw [hdefect s]
      ring

end MathEconLib.DynamicProgramming.RectangularRobustEvaluation
