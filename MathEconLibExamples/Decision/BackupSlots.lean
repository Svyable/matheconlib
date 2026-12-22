/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reserving backup childcare places

Each served request avoids the same loss L. Each reserved place costs c even if
unused. The discrete newsvendor calculation depends only on aggregate demand.
For background see the single-period inventory model in the UT Dallas notes
(https://personal.utdallas.edu/~metin/SuNet/01inventory.pdf).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.Decision.BackupSlots

variable {α : Type*} [Fintype α] (d : FinDist α) (D : α → ℕ) (L c : ℝ)

/-- Expected avoided loss net of all reservation costs. -/
def surplus (k : ℕ) : ℝ :=
  L * d.expect (fun i ↦ ((min (D i) k : ℕ) : ℝ)) - c * k

/-- Another place is used exactly when demand exceeds current capacity. -/
theorem slot_gain_eq_tail (k : ℕ) :
    surplus d D L c (k + 1) - surplus d D L c k =
      L * d.probEvent {i | k < D i} - c := by
  have he : d.expect (fun i ↦ ((min (D i) (k + 1) : ℕ) : ℝ)) -
      d.expect (fun i ↦ ((min (D i) k : ℕ) : ℝ)) = d.probEvent {i | k < D i} := by
    rw [← d.expect_sub, FinDist.expect, FinDist.probEvent_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : k < D i
    · simp [h, min_eq_right (show k + 1 ≤ D i from h), min_eq_right h.le,
        smul_eq_mul]
    · have hn := le_of_not_gt h
      simp [h, min_eq_left hn, min_eq_left (hn.trans (Nat.le_succ k))]
  unfold surplus
  rw [← he]
  rw [Nat.cast_add, Nat.cast_one]
  ring

private theorem rising (W : ℕ → ℝ) {i j : ℕ} (h : i ≤ j)
    (step : ∀ n, i ≤ n → n < j → W n ≤ W (n + 1)) : W i ≤ W j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    exact (ih fun n hn hnj ↦ step n hn (by omega)).trans (step j hj (by omega))

/-- All maximizers subject to a capacity cap. A missing neighbor imposes no constraint. -/
theorem optimal_slots_iff (hL : 0 ≤ L) {k N : ℕ} (hk : k ≤ N) :
    (∀ j, j ≤ N → surplus d D L c j ≤ surplus d D L c k) ↔
      (0 < k → c ≤ L * d.probEvent {i | k ≤ D i}) ∧
      (k < N → L * d.probEvent {i | k < D i} ≤ c) := by
  constructor
  · intro h
    constructor
    · intro hpos
      cases k with
      | zero => omega
      | succ k =>
        have he := sub_nonneg.mpr (h k (by omega))
        rw [slot_gain_eq_tail] at he
        exact sub_nonneg.mp he
    · intro hlt
      have he := sub_nonpos.mpr (h (k + 1) hlt)
      rw [slot_gain_eq_tail] at he
      exact sub_nonpos.mp he
  · rintro ⟨hl, hu⟩ j hj
    rcases le_total j k with h | h
    · apply rising _ h
      intro n _ hn
      apply sub_nonneg.mp
      rw [slot_gain_eq_tail]
      apply sub_nonneg.mpr
      exact (hl (by omega)).trans (mul_le_mul_of_nonneg_left
        (d.probEvent_mono (fun i hi ↦ lt_of_lt_of_le hn hi)) hL)
    · have hd := rising (fun n ↦ -surplus d D L c n) h (by
        intro n hn hnj
        apply neg_le_neg
        apply sub_nonpos.mp
        rw [slot_gain_eq_tail]
        apply sub_nonpos.mpr
        exact (mul_le_mul_of_nonneg_left
          (d.probEvent_mono (fun i hi ↦ lt_of_le_of_lt hn hi)) hL).trans (hu (by omega)))
      exact neg_le_neg_iff.mp hd

end MathEconLibExamples.Decision.BackupSlots
