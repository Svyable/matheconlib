/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Serial affine feedback with nonlinear upstream responses

Each block solves a scalar balance conditional on earlier blocks. An
acyclic (well-founded) dependence relation permits successive solution,
whether or not an individual coefficient defines a contraction.

Inspired by the triangular fixed-point argument of Qian Peng and Peiwei Wu,
*The Auslander Conjecture in All Dimensions via Semisimple Projection
Dimension Bounds*, December 30, 2026, §13.5, source revision
a28d063dbd330ac43581f19115c4ab4234adc830. This is an independently derived
scalar economic application of the local algebra and Lean's existing
well-founded recursion, not a port of the manuscript's dimension theorem.

Feedback coefficients can be signed; this is not an entrywise nonnegative
Leontief model. Solvability neither asserts dynamic convergence nor guarantees
nonnegative quantities. The two-block residual bound states precisely how
errors propagate if the earlier-to-later response has a supplied Lipschitz
bound. There is no statistical or empirical calibration claim.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.SerialFeedback

/-- A single solvable affine balance, with no smallness or positivity
condition on its coefficient. -/
theorem local_balance_iff {a b x : ℝ} (ha : a ≠ 1) :
    x = a * x + b ↔ x = b / (1 - a) := by
  have hn : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  constructor
  · intro h
    apply (eq_div_iff hn).2
    nlinarith
  · intro h
    have h' := (eq_div_iff hn).1 h
    nlinarith

variable {I : Type*} {r : I → I → Prop}

/-- The successive equilibrium response evaluated by native well-founded
recursion. The nonlinear intercept may inspect precisely the earlier blocks. -/
def serialSolution (wf : WellFounded r) (a : I → ℝ)
    (b : (i : I) → (∀ j, r j i → ℝ) → ℝ) : I → ℝ :=
  wf.fix (fun i earlier => b i earlier / (1 - a i))

/-- The computed response satisfies its native local formula. -/
theorem serialSolution_eq (wf : WellFounded r) (a : I → ℝ)
    (b : (i : I) → (∀ j, r j i → ℝ) → ℝ) (i : I) :
    serialSolution wf a b i =
      b i (fun j _ => serialSolution wf a b j) / (1 - a i) := by
  exact wf.fix_eq (fun i earlier => b i earlier / (1 - a i)) i

/-- A well-founded network of locally invertible affine balances has a
unique full equilibrium, even with arbitrary nonlinear upstream responses. -/
theorem serial_equilibrium_existsUnique (wf : WellFounded r) (a : I → ℝ)
    (b : (i : I) → (∀ j, r j i → ℝ) → ℝ) (ha : ∀ i, a i ≠ 1) :
    ∃! x : I → ℝ, ∀ i, x i = a i * x i + b i (fun j _ => x j) := by
  refine ⟨serialSolution wf a b, ?_, ?_⟩
  · intro i
    exact (local_balance_iff (ha i)).2 (serialSolution_eq wf a b i)
  · intro y hy
    funext i
    refine wf.induction i ?_
    intro i ih
    rw [(local_balance_iff (ha i)).1 (hy i), serialSolution_eq]
    have he : (fun j (_ : r j i) => y j) =
        (fun j (_ : r j i) => serialSolution wf a b j) := by
      funext j h
      exact ih j h
    rw [he]

/-- Singularity of a local balance causes genuine failure of uniqueness:
it has a solution exactly when its intercept vanishes. -/
theorem singular_exists_iff (b : ℝ) :
    (∃ x : ℝ, x = 1 * x + b) ↔ b = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    linarith
  · rintro rfl
    exact ⟨0, by simp⟩

/-- Invertibility is exactly the condition for unique local solvability at
every possible supplied intercept. -/
theorem local_unique_for_all_iff (a : ℝ) :
    (∀ b : ℝ, ∃! x : ℝ, x = a * x + b) ↔ a ≠ 1 := by
  constructor
  · intro h ha
    subst a
    obtain ⟨x, hx, _⟩ := h 1
    linarith
  · intro ha b
    refine ⟨b / (1 - a), (local_balance_iff ha).2 rfl, ?_⟩
    intro x hx
    exact (local_balance_iff ha).1 hx

/-- The residual is an exact scalar error measurement, not just a bound. -/
theorem local_residual_exact {a b x y : ℝ} (ha : a ≠ 1)
    (hx : x = a * x + b) :
    |y - x| = |y - a * y - b| / |1 - a| := by
  have hn : 0 < |1 - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have he : (y - x) * (1 - a) = y - a * y - b := by nlinarith
  apply (eq_div_iff hn.ne').2
  rw [← abs_mul, he]

/-- A changed upstream intercept contributes additively to the error budget
before rescaling by the absolute local balance denominator. -/
theorem local_residual_with_intercept {a b c x y : ℝ} (ha : a ≠ 1)
    (hx : x = a * x + b) :
    |y - x| ≤ (|y - a * y - c| + |c - b|) / |1 - a| := by
  have hn : 0 < |1 - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have he : (y - x) * (1 - a) = (y - a * y - c) + (c - b) := by nlinarith
  apply (le_div_iff₀ hn).2
  rw [← abs_mul, he]
  exact abs_add_le _ _

/-- Sharp two-block error propagation with a supplied upstream response bound.
The residuals are evaluated at the proposed profile itself. -/
theorem two_block_residual_bound {a₀ a₁ b₀ x₀ x₁ y₀ y₁ L : ℝ}
    (b₁ : ℝ → ℝ) (h₀ : a₀ ≠ 1) (h₁ : a₁ ≠ 1)
    (hx₀ : x₀ = a₀ * x₀ + b₀) (hx₁ : x₁ = a₁ * x₁ + b₁ x₀)
    (hL : |b₁ y₀ - b₁ x₀| ≤ L * |y₀ - x₀|) :
    |y₀ - x₀| = |y₀ - a₀ * y₀ - b₀| / |1 - a₀| ∧
      |y₁ - x₁| ≤ (|y₁ - a₁ * y₁ - b₁ y₀| +
        L * (|y₀ - a₀ * y₀ - b₀| / |1 - a₀|)) / |1 - a₁| := by
  have he := local_residual_exact (y := y₀) h₀ hx₀
  refine ⟨he, ?_⟩
  have hb := local_residual_with_intercept (y := y₁) (c := b₁ y₀) h₁ hx₁
  rw [he] at hL
  exact hb.trans (div_le_div_of_nonneg_right (add_le_add_left hL _) (abs_nonneg _))

end MathEconLibExamples.SerialFeedback
