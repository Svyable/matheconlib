/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.SerialFeedback
import Mathlib.Tactic

/-! Two-sector serial feedback: exact nonlinear upstream response without
a contraction, singular failures, and sharp residual propagation. -/

@[expose] public noncomputable section
namespace MathEconLibTest.SerialFeedback

open MathEconLibExamples.SerialFeedback

/-- Only the first sector precedes the second. -/
def earlier (j i : Bool) : Prop := j = false ∧ i = true

/-- The two-sector dependency relation is well-founded. -/
theorem earlier_wf : WellFounded earlier := by
  refine ⟨fun i => ?_⟩
  cases i
  · apply Acc.intro
    intro j h
    simp [earlier] at h
  · apply Acc.intro
    intro j h
    have hj : j = false := h.1
    subst j
    apply Acc.intro
    intro k hk
    simp [earlier] at hk

/-- The first feedback coefficient is greater than one. The second is one half. -/
def coefficient : Bool → ℝ
  | false => 2
  | true => 1 / 2

/-- The second sector depends nonlinearly on the first sector's solution. -/
def intercept (i : Bool) : (∀ j, earlier j i → ℝ) → ℝ :=
  match i with
  | false => fun _ => -1
  | true => fun p => (p false ⟨rfl, rfl⟩)^2 + 1

/-- The exact equilibrium profile, with strictly positive quantities. -/
def profile : Bool → ℝ
  | false => 1
  | true => 4

/-- Native serial theorem supplies existence and uniqueness, and the
equilibrium is exactly (1,4), notwithstanding the first slope two. -/
theorem nonlinear_two_sector :
    (∀ i, profile i = coefficient i * profile i + intercept i (fun j _ => profile j)) ∧
    ∀ x : Bool → ℝ, (∀ i, x i = coefficient i * x i + intercept i (fun j _ => x j)) →
      x = profile := by
  have ha : ∀ i, coefficient i ≠ 1 := by
    intro i
    cases i <;> norm_num [coefficient]
  have hp : ∀ i, profile i = coefficient i * profile i + intercept i (fun j _ => profile j) := by
    intro i
    cases i <;> norm_num [profile, coefficient, intercept]
  obtain ⟨x, _, hu⟩ := serial_equilibrium_existsUnique earlier_wf coefficient intercept ha
  exact ⟨hp, fun y hy => (hu y hy).trans (hu profile hp).symm⟩

/-- A unit feedback coefficient at nonzero intercept gives no solution,
while at zero intercept there are distinct solutions zero and one. -/
theorem singular_controls :
    (¬∃ x : ℝ, x = 1 * x + 1) ∧
      ((0 : ℝ) = 1 * 0 + 0) ∧ ((1 : ℝ) = 1 * 1 + 0) ∧ (0 : ℝ) ≠ 1 := by
  constructor
  · rw [singular_exists_iff]
    norm_num
  · norm_num

/-- A concrete linear upstream response attains both error tariffs exactly:
the true profile is (1,4), the proposed profile is (2,10), with first
residual −1, second residual +1 and response slope two. -/
theorem residual_attains :
    |(2 : ℝ) - 1| = |2 - 2 * 2 - (-1)| / |1 - 2| ∧
    |(10 : ℝ) - 4| = (|10 - (1 / 2 : ℝ) * 10 - 2 * 2| +
      2 * (|2 - 2 * 2 - (-1)| / |1 - 2|)) / |1 - (1 / 2 : ℝ)| := by
  norm_num

/-- The same exact fixture actually satisfies the general certified error
bound's premises and invokes its native theorem. -/
theorem residual_native_bound :
    |(2 : ℝ) - 1| = |2 - 2 * 2 - (-1)| / |1 - 2| ∧
    |(10 : ℝ) - 4| ≤ (|10 - (1 / 2 : ℝ) * 10 - 2 * 2| +
      2 * (|2 - 2 * 2 - (-1)| / |1 - 2|)) / |1 - (1 / 2 : ℝ)| := by
  exact two_block_residual_bound (fun t => 2 * t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathEconLibTest.SerialFeedback
