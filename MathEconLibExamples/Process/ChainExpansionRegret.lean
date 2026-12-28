/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.ChainExpansionPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lost profit from reducing throughput after a price cut

For a series chain, compare a formerly optimal target with a smaller target.
The new profit gap is the old gap plus the price savings on the extra capacity.
A single discounted stage used by the old plan rules out every smaller optimum,
even if the old optimizer was tied. This strengthens the strong set comparison
for selected targets and quantifies the loss for approximate choices.
-/

@[expose] public section

namespace MathEconLibExamples.ChainExpansion

open MathEconLib MathEconLib.Choice
open scoped NNReal

variable {I : Type*} [Fintype I] {c : I → ℝ} {r : ℝ → ℝ}
  {p p' : I → ℝ≥0} {x y : ℝ} {S : Set ℝ}

/-- Repricing two throughput targets changes their profit difference by
the savings on the difference in required expansion at each stage. -/
theorem profit_gap_reprice (c : I → ℝ) (r : ℝ → ℝ) (p p' : I → ℝ≥0) (x y : ℝ) :
    profit c r p' x - profit c r p' y =
      profit c r p x - profit c r p y +
        ∑ i, ((p i : ℝ) - p' i) * (required c x i - required c y i) := by
  simp only [profit, leastCost, cost, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A lower feasible target forgoes at least the incremental savings on
any single stage, relative to the previously optimal target. -/
theorem stage_saving_le_profit_gap (hp : p' ≤ p)
    (hx : x ∈ ChoiceFunction.ofValue (profit c r p) S) (hy : y ∈ S)
    (hxy : y ≤ x) (i : I) :
    ((p i : ℝ) - p' i) * (required c x i - required c y i) ≤
      profit c r p' x - profit c r p' y := by
  rw [profit_gap_reprice c r p p']
  refine le_add_of_nonneg_of_le (sub_nonneg.mpr (((ChoiceFunction.mem_ofValue _).mp hx).2 hy)) ?_
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact mul_nonneg (sub_nonneg.mpr (show (p' j : ℝ) ≤ p j from hp j))
    (sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right hxy _)))

/-- If a stage that required expansion gets strictly cheaper, every
subsequent optimum is at least as large as this old optimum. -/
theorem throughput_le_of_cut_on_expanded_stage (hp : p' ≤ p)
    (hx : x ∈ ChoiceFunction.ofValue (profit c r p) S)
    (hy : y ∈ ChoiceFunction.ofValue (profit c r p') S)
    (i : I) (hcut : p' i < p i) (hused : c i < x) : x ≤ y := by
  by_contra! h
  obtain ⟨hyS, hbest⟩ := (ChoiceFunction.mem_ofValue _).mp hy
  have hreq : required c y i < required c x i := by
    unfold required
    rw [max_eq_right (sub_pos.mpr hused).le]
    exact max_lt (sub_pos.mpr hused) (sub_lt_sub_right h _)
  have hpos := mul_pos (sub_pos.mpr (show (p' i : ℝ) < p i from hcut)) (sub_pos.mpr hreq)
  exact (not_lt_of_ge (sub_nonpos.mpr (hbest ((ChoiceFunction.mem_ofValue _).mp hx).1)))
    (hpos.trans_le (stage_saving_le_profit_gap hp hx hyS h.le i))

/-- A price cut on unused capacity need not order individual choices.
With capacity two and flat revenue, both targets remain optimal. -/
theorem unused_stage_cut_allows_lower_choice :
    (1 : ℝ≥0) < 2 ∧
    (1 : ℝ) ∈ ChoiceFunction.ofValue
      (profit (fun _ : Unit ↦ 2) (fun _ ↦ 0) (fun _ ↦ 2)) {0, 1} ∧
    (0 : ℝ) ∈ ChoiceFunction.ofValue
      (profit (fun _ : Unit ↦ 2) (fun _ ↦ 0) (fun _ ↦ 1)) {0, 1} := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> rw [ChoiceFunction.mem_ofValue] <;>
    refine ⟨by simp, ?_⟩ <;> intro z hz <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz <;>
    rcases hz with rfl | rfl <;> norm_num [profit, leastCost, cost, required]

/-- The single-stage bound is sharp at a positive saving. With zero installed
capacity and revenue twice output, the old price of two makes both outputs
optimal. Cutting the price to one costs exactly one in forgone profit if
the firm switches from one unit to zero. -/
theorem stage_saving_bound_tight :
    let c : Unit → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun q ↦ 2 * q
    let p : Unit → ℝ≥0 := fun _ ↦ 2
    let p' : Unit → ℝ≥0 := fun _ ↦ 1
    1 ∈ ChoiceFunction.ofValue (profit c r p) {0, 1} ∧
      profit c r p' 1 - profit c r p' 0 = 1 ∧
      ((p () : ℝ) - p' ()) * (required c 1 () - required c 0 ()) = 1 := by
  dsimp only
  refine ⟨?_, by norm_num [profit, leastCost, cost, required], by norm_num [required]⟩
  rw [ChoiceFunction.mem_ofValue]
  refine ⟨by simp, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> norm_num [profit, leastCost, cost, required]

end MathEconLibExamples.ChainExpansion
