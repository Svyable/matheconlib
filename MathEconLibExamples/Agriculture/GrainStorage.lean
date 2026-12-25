/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sell grain now or store for a contracted bid?

Adapted from the budgeting question in Iowa State Extension, Ag Decision Maker A2-33,
https://www.extension.iastate.edu/AgDM/crops/html/a2-33.html.
Prices are per saleable bushel. Carry includes interest per original bushel, with existing
bin ownership sunk. Retention is the fraction still saleable. All figures are illustrative.
-/

@[expose] public section

namespace MathEconLib.Examples.GrainStorage

open Preferences

/-- Receipts net of incremental costs when storing x of the harvested bushels. -/
noncomputable def receipts (crop spot bid keep carry x : ℝ) : ℝ :=
  (crop - x) * spot + x * (keep * bid - carry)

/-- A higher contracted net price forces full use of available storage and a lower one
forces immediate sale. At equality both implications are vacuous. -/
theorem optimal_iff (crop space spot bid keep carry x : ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (receipts crop spot bid keep carry))
      (Set.Icc 0 (min crop space)) ↔
    x ∈ Set.Icc 0 (min crop space) ∧
      (spot < keep * bid - carry → x = min crop space) ∧
      (keep * bid - carry < spot → x = 0) := by
  rw [Choice.mem_maximizers_ofUtility]
  refine and_congr_right fun hx => ?_
  have h := hx.1.trans hx.2
  constructor
  · intro hm
    constructor
    · intro hp
      have hu := hm (show min crop space ∈ Set.Icc 0 (min crop space) from ⟨h, le_rfl⟩)
      unfold receipts at hu
      simp only [Set.mem_ofPred_eq] at hu
      exact hx.2.eq_or_lt.resolve_right fun hl => by
        linarith only [hu, mul_pos (sub_pos.mpr hl) (sub_pos.mpr hp)]
    · intro hp
      have hz := hm (show (0 : ℝ) ∈ Set.Icc 0 (min crop space) from ⟨le_rfl, h⟩)
      unfold receipts at hz
      simp only [Set.mem_ofPred_eq] at hz
      exact (hx.1.eq_or_lt.resolve_right fun hl => by
        linarith only [hz, mul_pos hl (sub_pos.mpr hp)]).symm
  · rintro ⟨up, down⟩ y hy
    change receipts _ _ _ _ _ y ≤ receipts _ _ _ _ _ x
    unfold receipts
    rcases lt_trichotomy spot (keep * bid - carry) with hp | hp | hp
    · rw [up hp]
      linarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hp.le)]
    · rw [← hp]
      exact le_of_eq (by ring)
    · rw [down hp]
      linarith only [mul_nonneg hy.1 (sub_nonneg.mpr hp.le)]

/-- The bid needed to carry any positive feasible lot instead of selling it now. -/
theorem breakEven_iff (crop spot bid keep carry x : ℝ) (hk : 0 < keep) (hx : 0 < x) :
    receipts crop spot bid keep carry 0 ≤ receipts crop spot bid keep carry x ↔
      (spot + carry) / keep ≤ bid := by
  rw [div_le_iff₀ hk]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hx]
  unfold receipts
  constructor <;> intro h <;> linarith only [h]

/-- At the five-dollar bid every feasible split ties, including selling the whole crop. -/
theorem five_dollar_tie (x : ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (receipts 10000 4.50 5 0.97 0.35))
      (Set.Icc 0 (min (10000 : ℝ) 6000)) ↔ x ∈ Set.Icc (0 : ℝ) 6000 := by
  rw [optimal_iff]
  norm_num [min_def]

end MathEconLib.Examples.GrainStorage
