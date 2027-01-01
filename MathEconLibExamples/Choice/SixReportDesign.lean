/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairSupports
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Six reports for simultaneous losses

A four-node block uses two units per report. A six-node block uses three.
Every pair of slots shares a funding report, even across block types.
Combining these two designs accommodates twice the budget in nodes for
every integer budget except one. With just one unit the regulator can
cover at most one node if simultaneous losses are allowed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

private def sixPattern : Fin 4 ⊕ Fin 6 → Finset (Fin 6)
  | .inl 0 => {0, 2, 4}
  | .inl 1 => {0, 3, 5}
  | .inl 2 => {1, 2, 5}
  | .inl 3 => {1, 3, 4}
  | .inr 0 => {0, 1, 4}
  | .inr 1 => {0, 1, 5}
  | .inr 2 => {2, 3, 0}
  | .inr 3 => {2, 3, 1}
  | .inr 4 => {4, 5, 2}
  | .inr 5 => {4, 5, 3}

private theorem six_common :
    ∀ i j, ∃ l, l ∈ sixPattern i ∧ l ∈ sixPattern j := by
  decide

private theorem six_block_load : ∀ l : Fin 6,
    (Finset.univ.filter fun i : Fin 4 => l ∈ sixPattern (.inl i)).card = 2 ∧
    (Finset.univ.filter fun i : Fin 6 => l ∈ sixPattern (.inr i)).card = 3 := by
  decide

private abbrev SixSlots (x y : ℕ) := (Fin x × Fin 4) ⊕ (Fin y × Fin 6)

private def slotLabel {x y : ℕ} : SixSlots x y → Fin 4 ⊕ Fin 6 :=
  Sum.elim (fun p => .inl p.2) (fun p => .inr p.2)

private theorem six_total_load (x y : ℕ) (l : Fin 6) :
    (Finset.univ.filter fun i : SixSlots x y =>
      l ∈ sixPattern (slotLabel i)).card = 2 * x + 3 * y := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ _ : Fin x, ∑ i : Fin 4, if l ∈ sixPattern (.inl i) then 1 else 0) +
    (∑ _ : Fin y, ∑ i : Fin 6, if l ∈ sixPattern (.inr i) then 1 else 0) = _
  simp only [← Finset.card_filter, (six_block_load l).1, (six_block_load l).2]
  simp [Nat.mul_comm]

private theorem split_budget (K : ℕ) (h : K ≠ 1) : ∃ x y : ℕ, K = 2 * x + 3 * y := by
  by_cases he : K % 2 = 0
  · exact ⟨K / 2, 0, by omega⟩
  · exact ⟨(K - 3) / 2, 1, by omega⟩

/-- With six reports, two nodes per budget unit can be covered, provided
the budget also covers the largest possible single shock. -/
theorem six_report_design (I : Type*) [Fintype I] {K : ℕ} (size : Fintype.card I ≤ 2 * K)
    (pair : min 2 (Fintype.card I) ≤ K) :
    ∃ O : Fin 6 → Finset I, (∀ l, Fintype.card I - K ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l) := by
  by_cases h : K = 1
  · have hn : Fintype.card I ≤ K := by omega
    exact ⟨fun _ => ∅, fun _ => by rw [Nat.sub_eq_zero_of_le hn]; exact Nat.zero_le _,
      fun _ _ => ⟨0, by simp⟩⟩
  obtain ⟨x, y, he⟩ := split_budget K h
  refine report_cover_of_slots I (S := SixSlots x y) (by decide)
    (fun i => sixPattern (slotLabel i)) ?_ (fun i j => six_common _ _) ?_
  · simp only [SixSlots, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · intro l
    exact (six_total_load x y l).trans_le he.ge

end MathEconLib.Examples.Choice.InterbankClearing
