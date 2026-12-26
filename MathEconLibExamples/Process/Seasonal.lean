/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.HeatRecovery
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared heat recovery capacity across two seasons

Both seasons run at the maximum compatible duty for the installed size. Margins
include operating hours and are nonnegative in the intended application. A single
capital charge covers both seasons. Negative margins would require reconsidering
the dispatch assumption.
-/

@[expose] public section

namespace MathEconLibExamples.Seasonal

open MathEconLibExamples.HeatRecovery

/-- Net savings for size `k`, charging for the exchanger just once. -/
noncomputable def savings (lo hi a b rate fee k : ℝ) : ℝ :=
  gain a rate fee (k, min k lo) + gain b 0 0 (k, min k hi)

variable {lo hi a b rate fee : ℝ}

/-- With the peak margin below the capacity charge and combined margins above it,
the low season's load is an optimal design even over an unbounded size menu. -/
theorem base_optimal (h : lo ≤ hi) (hb : 0 ≤ b) (hp : b ≤ rate)
    (hc : rate ≤ a + b) (fee k : ℝ) :
    savings lo hi a b rate fee k ≤ savings lo hi a b rate fee lo := by
  simp only [savings, gain, min_self, min_eq_left h]
  rcases le_total k lo with hk | hk
  · rw [min_eq_left hk, min_eq_left (hk.trans h)]
    nlinarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hc)]
  · rw [min_eq_right hk]
    nlinarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left (min_le_left k hi) hb]

/-- A single fee threshold decides whether any nonnegative size yields a gain. -/
theorem profitable_iff (hl : 0 ≤ lo) (h : lo ≤ hi) (hb : 0 ≤ b) (hp : b ≤ rate)
    (hc : rate ≤ a + b) :
    (∃ k, 0 ≤ k ∧ 0 < savings lo hi a b rate fee k) ↔ fee < (a + b - rate) * lo := by
  have he : savings lo hi a b rate fee lo = (a + b - rate) * lo - fee := by
    simp only [savings, gain, min_self, min_eq_left h]
    linarith
  constructor
  · rintro ⟨k, _, hk⟩
    have hu := base_optimal h hb hp hc fee k
    rw [he] at hu
    exact sub_pos.mp (hk.trans_le hu)
  · intro hf
    exact ⟨lo, hl, he.symm ▸ sub_pos.mpr hf⟩

/-- Sizing for the peak loses money while sizing for the base earns six. -/
example : savings 4 10 5 1 3 6 4 = 6 ∧ savings 4 10 5 1 3 6 10 = -6 := by
  norm_num [savings, gain, min_def]

end MathEconLibExamples.Seasonal
