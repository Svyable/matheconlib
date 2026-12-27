/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Tactic.Linarith

/-!
# Bounded decisions under uncertain finite laws

For a common family of feasible policies, each with a score in the unit
interval, attained optimal values move by at most total variation. A
policy optimal at the nominal law can incur twice that much regret under
the true law. The nominal chance margin uses only one total variation.
The policy type can encode arbitrary fixed constraints; attainment is
explicit rather than assumed for infinite menus. No monetary units are
implicit in these normalized score bounds.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {X A : Type*} [Fintype X]

/-- Optimal scores at two laws, over the same policy family, differ by at
most their total variation. The policies are attaining maximizers. -/
theorem abs_optimal_expect_sub_le_tv (p q : FinDist X) (f : A → X → ℝ)
    (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1) (a b : A)
    (ha : ∀ c, p.expect (f c) ≤ p.expect (f a))
    (hb : ∀ c, q.expect (f c) ≤ q.expect (f b)) :
    |p.expect (f a) - q.expect (f b)| ≤ p.tv q := by
  have h₁ := abs_le.mp (p.abs_expect_sub_le_tv q (f a)
    (fun x ↦ (hf a x).1) (fun x ↦ (hf a x).2))
  have h₂ := abs_le.mp (p.abs_expect_sub_le_tv q (f b)
    (fun x ↦ (hf b x).1) (fun x ↦ (hf b x).2))
  exact abs_le.mpr ⟨by linarith [ha b, h₂.1], by linarith [hb a, h₁.2]⟩

/-- Any competing policy that is no better nominally can improve the
true score by at most twice the total variation. No true optimizer
or finiteness of the policy family is needed. -/
theorem expect_regret_le_two_tv (p q : FinDist X) (f g : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (h : p.expect g ≤ p.expect f) :
    q.expect g - q.expect f ≤ 2 * p.tv q := by
  have h₁ := abs_le.mp (p.abs_expect_sub_le_tv q f
    (fun x ↦ (hf x).1) (fun x ↦ (hf x).2))
  have h₂ := abs_le.mp (p.abs_expect_sub_le_tv q g
    (fun x ↦ (hg x).1) (fun x ↦ (hg x).2))
  linarith [h₁.2, h₂.1]

/-- A nominal score exceeding the required score by the law-error budget
guarantees the same policy's true score. In particular this applies to
a success indicator with target `1 - ε`. -/
theorem expect_ge_of_tv_margin (p q : FinDist X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {δ t : ℝ}
    (hδ : p.tv q ≤ δ) (h : t + δ ≤ p.expect f) :
    t ≤ q.expect f := by
  have hh := (abs_le.mp (p.abs_expect_sub_le_tv q f
    (fun x ↦ (hf x).1) (fun x ↦ (hf x).2))).2
  linarith

end MathEconLib.Probability.FinDist
