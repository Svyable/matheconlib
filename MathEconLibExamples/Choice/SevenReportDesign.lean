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
# Seven reports for simultaneous losses

Use the seven points of the Fano plane as messages. A node is funded by
the three points on its assigned line. Every two lines meet, so two
simultaneous losses always have a common funding message. A full copy
costs three per message. With one spare unit, add one line. With two
spare units, add the four lines avoiding point zero.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

private def sevenPattern : Fin 7 → Finset (Fin 7)
  | 0 => {1, 3, 5}
  | 1 => {1, 4, 6}
  | 2 => {2, 3, 6}
  | 3 => {2, 4, 5}
  | 4 => {0, 1, 2}
  | 5 => {0, 3, 4}
  | 6 => {0, 5, 6}

private theorem seven_common :
    ∀ i j, ∃ l, l ∈ sevenPattern i ∧ l ∈ sevenPattern j := by
  decide

private theorem seven_block_load : ∀ l : Fin 7,
    (Finset.univ.filter fun i => l ∈ sevenPattern i).card = 3 := by
  decide

private def extraLine {r : ℕ} (i : Fin (r * r)) : Fin 7 := Fin.ofNat 7 i.val

private theorem extra_load (r : ℕ) (hr : r < 3) : ∀ l : Fin 7,
    (Finset.univ.filter fun i : Fin (r * r) => l ∈ sevenPattern (extraLine i)).card ≤ r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

private abbrev SevenSlots (q r : ℕ) := (Fin q × Fin 7) ⊕ Fin (r * r)

private def lineLabel {q r : ℕ} : SevenSlots q r → Fin 7 :=
  Sum.elim Prod.snd extraLine

private theorem seven_total_load (q r : ℕ) (hr : r < 3) (l : Fin 7) :
    (Finset.univ.filter fun i : SevenSlots q r =>
      l ∈ sevenPattern (lineLabel i)).card ≤ 3 * q + r := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ _ : Fin q, ∑ i : Fin 7, if l ∈ sevenPattern i then 1 else 0) +
    (∑ i : Fin (r * r), if l ∈ sevenPattern (extraLine i) then 1 else 0) ≤ _
  simp only [← Finset.card_filter, seven_block_load l]
  exact Nat.add_le_add (by simp [Nat.mul_comm]) (extra_load r hr l)

/-- With seven reports, each three units of appropriation fund seven nodes.
The last one or two units can fund one or four additional nodes respectively,
while retaining coverage of all shocks to at most two distinct nodes. -/
theorem seven_report_design (I : Type*) [Fintype I] {K : ℕ}
    (size : Fintype.card I ≤ 7 * (K / 3) + (K % 3) * (K % 3)) :
    ∃ O : Fin 7 → Finset I, (∀ l, Fintype.card I - K ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l) := by
  refine report_cover_of_slots I (S := SevenSlots (K / 3) (K % 3)) (by decide)
    (fun i => sevenPattern (lineLabel i)) ?_ (fun i j => seven_common _ _) ?_
  · simpa only [SevenSlots, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.mul_comm (K / 3) 7] using size
  · intro l
    exact (seven_total_load _ _ (Nat.mod_lt K (by decide : 0 < 3)) l).trans (by omega)

end MathEconLib.Examples.Choice.InterbankClearing
