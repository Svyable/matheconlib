/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueReportThreshold
public import MathEconLibExamples.Choice.OmissionDesign
public import MathEconLibExamples.Choice.OmissionPacking
import Mathlib.Data.Fintype.Prod

/-!
# How much can the next report save?

For k simultaneous bank–asset shortfalls, k + 1 messages can save only the
size of a disjoint block per report. With one more message, a triangle of
overlapping omissions can save more. All other messages omit disjoint blocks.
The maximum saving for k + 2 messages is the integer part of 2N / (2k + 1)
when k is positive. The underlying allocation and budget are real-valued.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

/-- Give the regulator exactly k + 2 possible messages. The savings test
covers all budgets R in [K, K + 1), including the case of zero shocks. -/
theorem shock_report_triangle (B A L : Type*) [Fintype B] [Fintype A] [Fintype L]
    [DecidableEq (B × A)] (k K : ℕ) {R : ℝ} (hlo : (K : ℝ) ≤ R)
    (hhi : R < (K : ℝ) + 1) (hL : Fintype.card L = k + 2) :
    ShockInsurable B A L k R ↔
      (2 * k + 1) * (Fintype.card (B × A) - K) ≤ 2 * Fintype.card (B × A) := by
  rw [shock_insurable_real_iff B A L k K hlo hhi]
  constructor
  · rintro ⟨O, ho, cover⟩
    exact second_omission_bound O hL ho cover
  · intro hs
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by omega)
      refine ⟨fun _ => Finset.univ, fun _ => ?_, fun D hD => ⟨l, ?_⟩⟩
      · rw [Finset.card_univ]
        exact Nat.sub_le _ _
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)]
        simp
    · exact triangle_omission_design hk hL hs

/-- Through k + 2 reports, the minimum necessary budget is characterized
by one integer inequality for each of the two useful report counts. A
fractional increase that does not reach the next integer changes nothing. -/
theorem shock_report_frontier (B A L : Type*) [Fintype B] [Fintype A] [Fintype L]
    [DecidableEq (B × A)] [Nonempty L] (k K : ℕ) {R : ℝ} (hlo : (K : ℝ) ≤ R)
    (hhi : R < (K : ℝ) + 1) (hL : Fintype.card L ≤ k + 2) :
    ShockInsurable B A L k R ↔ Fintype.card (B × A) ≤ K ∨
      (Fintype.card L = k + 1 ∧
        Fintype.card L * (Fintype.card (B × A) - K) ≤ Fintype.card (B × A)) ∨
      (Fintype.card L = k + 2 ∧
        (2 * k + 1) * (Fintype.card (B × A) - K) ≤ 2 * Fintype.card (B × A)) := by
  by_cases he : Fintype.card L = k + 2
  · rw [shock_report_triangle B A L k K hlo hhi he]
    refine ⟨fun h => Or.inr (Or.inr ⟨he, h⟩), ?_⟩
    rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
    · rw [Nat.sub_eq_zero_of_le h, mul_zero]
      exact Nat.zero_le _
    · omega
    · exact h
  · rw [shock_insurable_real_iff B A L k K hlo hhi, ← shock_insurable_iff,
      shock_report_threshold B A L k K (by omega)]
    simp only [he, false_and, or_false]

/-- With four banks and two assets, three messages and 5.99 units fail
against two simultaneous losses. Four messages need exactly five units. -/
theorem fourth_report_saves_one :
    (¬ ShockInsurable (Fin 4) (Fin 2) (Fin 3) 2 (599 / 100)) ∧
      ShockInsurable (Fin 4) (Fin 2) (Fin 4) 2 5 ∧
      ∀ R : ℝ, R < 5 → ¬ ShockInsurable (Fin 4) (Fin 2) (Fin 4) 2 R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shock_report_frontier _ _ _ _ 5 (by norm_num) (by norm_num) (by decide)]
    decide
  · rw [shock_report_triangle _ _ _ _ 5 (by norm_num) (by norm_num) (by decide)]
    decide
  · intro R hr h
    obtain ⟨g, hu⟩ := h
    have h₄ : ShockInsurable (Fin 4) (Fin 2) (Fin 4) 2 (max 4 R) := by
      refine ⟨g, fun l => ?_⟩
      obtain ⟨u, hn, hb, hq⟩ := hu l
      exact ⟨u, hn, hb.trans (le_max_right _ _), hq⟩
    have hlt : max 4 R < (↑(4 : ℕ) : ℝ) + 1 := by
      norm_num
      exact hr
    have hmin := (shock_report_triangle (Fin 4) (Fin 2) (Fin 4) 2 4
      (by norm_num) hlt (by decide)).mp h₄
    norm_num at hmin

end MathEconLib.Examples.Choice.InterbankClearing
