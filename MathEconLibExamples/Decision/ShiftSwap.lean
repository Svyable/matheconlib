/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing a default shift before childcare needs are known

After observing payoffs the worker can switch either way for the same fee.
For scheduling context see the Shift Project, Parenting without Predictability.
Full recourse and equal switching fees are assumptions of this example.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.Decision.ShiftSwap

variable {α : Type*} [Fintype α] (d : FinDist α) (X Y : α → ℝ) (c : ℝ)

/-- Expected net pay from booking X with the option to switch to Y. -/
def book : ℝ := d.expect fun i ↦ max (X i) (Y i - c)

private theorem clipped (hc : 0 ≤ c) (x y : ℝ) :
    max x (y - c) - max y (x - c) = max (-c) (min c (x - y)) := by
  rcases le_total x (y - c) with h | h
  · rw [max_eq_right h, max_eq_left (show x - c ≤ y by linarith),
      min_eq_right (show x - y ≤ c by linarith), max_eq_left (by linarith)]
    ring
  rw [max_eq_left h]
  rcases le_total y (x - c) with e | e
  · rw [max_eq_right e, min_eq_left (show c ≤ x - y by linarith),
      max_eq_right (by linarith)]
    ring
  rw [max_eq_left e, min_eq_right (show x - y ≤ c by linarith),
    max_eq_right (by linarith)]

/-- After optimal switching, each state's contribution to the gap is capped in both directions. -/
theorem default_gap_eq_clipped_expect (hc : 0 ≤ c) :
    book d X Y c - book d Y X c = d.expect (fun i ↦ max (-c) (min c (X i - Y i))) := by
  unfold book
  rw [← d.expect_sub]
  exact congrArg d.expect (funext fun i ↦ clipped c hc (X i) (Y i))

/-- The worker weakly prefers the early default exactly when the clipped mean is nonnegative. -/
theorem early_optimal_iff (hc : 0 ≤ c) :
    book d Y X c ≤ book d X Y c ↔ 0 ≤ d.expect (fun i ↦ max (-c) (min c (X i - Y i))) := by
  rw [← default_gap_eq_clipped_expect d X Y c hc, sub_nonneg]

/-- Free switching makes the default irrelevant. -/
theorem free_swap : book d X Y 0 = book d Y X 0 := by
  unfold book
  exact congrArg d.expect (funext fun i ↦ by simp [max_comm])

private theorem no_swap (h : ∀ i ∈ d.support, Y i - c ≤ X i) :
    book d X Y c = d.expect X := by
  exact le_antisymm (d.expect_mono_of_support _ _ fun i hi ↦ max_le le_rfl (h i hi))
    (d.expect_mono _ _ fun i ↦ le_max_left _ _)

/-- It suffices to bound the earnings gaps on positive-probability states. -/
theorem expensive_swap (h : ∀ i ∈ d.support, |X i - Y i| ≤ c) :
    book d X Y c - book d Y X c = d.expect X - d.expect Y := by
  rw [no_swap d X Y c (fun i hi ↦ by linarith [(abs_le.mp (h i hi)).1]),
    no_swap d Y X c (fun i hi ↦ by linarith [(abs_le.mp (h i hi)).2])]

end MathEconLibExamples.Decision.ShiftSwap
