/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Paying to recover a finer report

After seeing a coarse report, a decision maker may pay a fee to recover the original
signal. The gain before costs is the joint-weighted regret at that report. In a binary
decision it is the smaller of the two pooled gains. The fee is charged per occurrence.
There is no shared capacity constraint. All results use joint weights without division.
-/

@[expose] public section

namespace MathEconLib.Decision

variable {Z : Type*} [Fintype Z]

/-- Ex ante improvement over never buying review under a deterministic policy. -/
def reviewGain (loss mass : Z → ℝ) (fee : ℝ) (buy : Z → Bool) : ℝ :=
  ∑ z, if buy z then loss z - mass z * fee else 0

/-- Buy only when the recovered payoff strictly exceeds the weighted fee. -/
noncomputable def buyReview (loss mass : Z → ℝ) (fee : ℝ) (z : Z) : Bool :=
  decide (mass z * fee < loss z)

/-- The threshold policy realizes the sum of positive net gains. -/
theorem reviewGain_buyReview (loss mass : Z → ℝ) (fee : ℝ) :
    reviewGain loss mass fee (buyReview loss mass fee) =
      ∑ z, max (loss z - mass z * fee) 0 := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : mass z * fee < loss z
  · simp [buyReview, h, max_eq_left (sub_nonneg.mpr h.le)]
  · simp [buyReview, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Any policy can be compared to the threshold without conditional probabilities. -/
theorem reviewGain_le (loss mass : Z → ℝ) (fee : ℝ) (buy : Z → Bool) :
    reviewGain loss mass fee buy ≤ reviewGain loss mass fee (buyReview loss mass fee) := by
  rw [reviewGain_buyReview]
  apply Finset.sum_le_sum
  intro z _
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Every optimal policy buys on strict gains and declines on strict losses.
Both choices are optimal at equality, including null reports with zero loss. -/
theorem reviewGain_eq_iff (loss mass : Z → ℝ) (fee : ℝ) (buy : Z → Bool) :
    reviewGain loss mass fee buy = reviewGain loss mass fee (buyReview loss mass fee) ↔
      ∀ z, if buy z then mass z * fee ≤ loss z else loss z ≤ mass z * fee := by
  rw [reviewGain_buyReview, reviewGain, Finset.sum_eq_sum_iff_of_le]
  · simp only [Finset.mem_univ, forall_const]
    apply forall_congr'
    intro z
    split
    · rw [eq_comm, max_eq_left_iff, sub_nonneg]
    · rw [eq_comm, max_eq_right_iff, sub_nonpos]
  · intro z _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

-- A rare report warrants review even though its weighted loss is below the fee.
example : buyReview (fun _ : Unit ↦ 2) (fun _ ↦ 1 / 10) 10 () = true := by
  norm_num [buyReview]

-- A null report never triggers the strict rule, even at a zero fee.
example : buyReview (fun _ : Unit ↦ 0) (fun _ ↦ 0) 0 () = false := by
  simp [buyReview]

end MathEconLib.Decision
