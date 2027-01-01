/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairSupports
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Five reports for simultaneous losses

The five groups of nodes are funded by message sets 01, 02, 034, 123 and
124. Every two sets share a message, so a single allocation covers both
shortfalls. Each full block of nine nodes uses five units per message.
Smaller blocks fill the remaining budget. Unused slots may be discarded.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

private def fundingPattern : Fin 5 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3, 4}
  | 3 => {1, 2, 3}
  | 4 => {1, 2, 4}

private theorem common_message :
    ∀ i j, ∃ l, l ∈ fundingPattern i ∧ l ∈ fundingPattern j := by
  decide

private abbrev ReportSlots (a b c d e : ℕ) :=
  Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d ⊕ Fin e

private def groupIndex {a b c d e : ℕ} : ReportSlots a b c d e → Fin 5 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2)
    (Sum.elim (fun _ => 3) (fun _ => 4))))

private theorem report_load {a b c d e K : ℕ}
    (h₀ : a + b + c ≤ K) (h₁ : a + d + e ≤ K) (h₂ : b + d + e ≤ K)
    (h₃ : c + d ≤ K) (h₄ : c + e ≤ K) (l : Fin 5) :
    (Finset.univ.filter fun i : ReportSlots a b c d e =>
      l ∈ fundingPattern (groupIndex i)).card ≤ K := by
  rw [Finset.card_filter]
  simp only [ReportSlots, Fintype.sum_sum_type, groupIndex, Sum.elim_inl, Sum.elim_inr]
  have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num [fundingPattern] <;> omega

private theorem report_counts {n K : ℕ} (size : 5 * n ≤ 9 * K) :
    ∃ a b c d e : ℕ, n ≤ a + (b + (c + (d + e))) ∧
      a + b + c ≤ K ∧ a + d + e ≤ K ∧ b + d + e ≤ K ∧ c + d ≤ K ∧ c + e ≤ K := by
  let q := K / 5
  have h : K = 5 * q ∨ K = 5 * q + 1 ∨ K = 5 * q + 2 ∨
      K = 5 * q + 3 ∨ K = 5 * q + 4 := by omega
  rcases h with h | h | h | h | h
  · exact ⟨q, q, 3 * q, 2 * q, 2 * q, by omega⟩
  · exact ⟨q, q, 3 * q + 1, 2 * q, 2 * q, by omega⟩
  · exact ⟨q + 1, q + 1, 3 * q, 2 * q + 1, 2 * q, by omega⟩
  · exact ⟨q + 1, q + 1, 3 * q + 1, 2 * q + 1, 2 * q + 1, by omega⟩
  · exact ⟨q + 1, q + 1, 3 * q + 2, 2 * q + 2, 2 * q + 1, by omega⟩

/-- With five messages a budget K suffices for every simultaneous loss of
up to two units at distinct nodes whenever five times the number of nodes
is at most nine times K. Each message omits at least the required saving. -/
theorem five_report_design (I : Type*) [Fintype I] {K : ℕ} (size : 5 * Fintype.card I ≤ 9 * K) :
    ∃ O : Fin 5 → Finset I, (∀ l, Fintype.card I - K ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l) := by
  obtain ⟨a, b, c, d, e, hn, h₀, h₁, h₂, h₃, h₄⟩ := report_counts size
  refine report_cover_of_slots I (S := ReportSlots a b c d e) (by decide)
    (fun i => fundingPattern (groupIndex i)) ?_ (fun i j => common_message _ _)
    (report_load h₀ h₁ h₂ h₃ h₄)
  simpa only [ReportSlots, Fintype.card_sum, Fintype.card_fin] using hn

end MathEconLib.Examples.Choice.InterbankClearing
