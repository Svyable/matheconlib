/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.FiveReportBound
public import MathEconLibExamples.Choice.FiveReportDesign
public import MathEconLibExamples.Choice.SixReportBound
public import MathEconLibExamples.Choice.SixReportDesign
public import MathEconLibExamples.Choice.SevenReportBound
public import MathEconLibExamples.Choice.SevenReportDesign
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Prod

/-!
# Real rescue budgets for two simultaneous shortfalls

A report selects the allocation for all shocks giving that report. The
messages may have arbitrary names. Reindexing them preserves the cover
test, and fractional funding cannot pay for an extra unit shortfall.
Seven messages exhibit a rounding obstruction even at an integer budget.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

variable (B A L : Type*) [Fintype B] [Fintype A] [Fintype L] [DecidableEq (B × A)]

private theorem pair_budget_iff {m : ℕ} (hL : Fintype.card L = m) (R : ℝ) :
    ShockInsurable B A L 2 R ↔ 0 ≤ R ∧
      ∃ O : Fin m → Finset (B × A), (∀ l, Fintype.card (B × A) - ⌊R⌋₊ ≤ (O l).card) ∧
        ∀ D : Finset (B × A), D.card ≤ 2 → ∃ l, Disjoint D (O l) := by
  let e := Fintype.equivFinOfCardEq hL
  constructor
  · intro h
    have hR : 0 ≤ R := by
      obtain ⟨g, plans⟩ := h
      obtain ⟨u, hu, hb, _⟩ := plans (g ⟨∅, by simp⟩)
      exact (Finset.sum_nonneg fun i _ => hu i).trans hb
    obtain ⟨O, ho, cover⟩ := (shock_insurable_real_iff B A L 2 ⌊R⌋₊
      (Nat.floor_le hR) (Nat.lt_floor_add_one R)).mp h
    refine ⟨hR, O ∘ e.symm, fun l => ho _, fun D hD => ?_⟩
    obtain ⟨l, hl⟩ := cover D hD
    exact ⟨e l, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl⟩
  · rintro ⟨hR, O, ho, cover⟩
    apply (shock_insurable_real_iff B A L 2 ⌊R⌋₊ (Nat.floor_le hR) (Nat.lt_floor_add_one R)).mpr
    refine ⟨O ∘ e, fun l => ho _, fun D hD => ?_⟩
    obtain ⟨l, hl⟩ := cover D hD
    exact ⟨e.symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl⟩

/-- Five reports protect up to nine nodes per five budget units, with the
ratio applied to the whole-unit part of the available cash. -/
theorem five_report_budget_iff (hL : Fintype.card L = 5) (R : ℝ) :
    ShockInsurable B A L 2 R ↔ 0 ≤ R ∧ 5 * Fintype.card (B × A) ≤ 9 * ⌊R⌋₊ := by
  rw [pair_budget_iff B A L hL R]
  refine and_congr_right fun _ => ⟨?_, five_report_design _⟩
  rintro ⟨O, ho, cover⟩
  exact five_report_bound O ho cover

/-- Six reports protect twice the whole-unit budget in nodes, provided
the largest admissible shock itself can be funded. -/
theorem six_report_budget_iff (hL : Fintype.card L = 6) (R : ℝ) :
    ShockInsurable B A L 2 R ↔ 0 ≤ R ∧ Fintype.card (B × A) ≤ 2 * ⌊R⌋₊ ∧
      min 2 (Fintype.card (B × A)) ≤ ⌊R⌋₊ := by
  rw [pair_budget_iff B A L hL R]
  refine and_congr_right fun _ => ⟨?_, fun h => six_report_design _ h.1 h.2⟩
  rintro ⟨O, ho, cover⟩
  exact six_report_bound O ho cover

/-- Seven reports protect seven nodes per block of three budget units.
A final one or two units protect one or four additional nodes. -/
theorem seven_report_budget_iff (hL : Fintype.card L = 7) (R : ℝ) :
    ShockInsurable B A L 2 R ↔ 0 ≤ R ∧
      Fintype.card (B × A) ≤ 7 * (⌊R⌋₊ / 3) + (⌊R⌋₊ % 3) * (⌊R⌋₊ % 3) := by
  rw [pair_budget_iff B A L hL R]
  refine and_congr_right fun _ => ⟨?_, seven_report_design _⟩
  rintro ⟨O, ho, cover⟩
  exact seven_report_bound O ho cover

private theorem seven_thresholds (k : ℕ) :
    (9 ≤ 7 * (k / 3) + (k % 3) * (k % 3) ↔ 5 ≤ k) ∧
    (7 ≤ 7 * (k / 3) + (k % 3) * (k % 3) ↔ 3 ≤ k) := by
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> omega

/-- For three banks and three assets, counting three messages per node
allows budget four. Exact settlement requires five, even with real cash. -/
theorem seven_report_rounding_gap :
    3 * 9 ≤ 7 * (4 : ℕ) ∧
    ¬ ShockInsurable (Fin 3) (Fin 3) (Fin 7) 2 4 ∧
    ShockInsurable (Fin 3) (Fin 3) (Fin 7) 2 5 ∧
    ∀ R : ℝ, ShockInsurable (Fin 3) (Fin 3) (Fin 7) 2 R ↔ 5 ≤ R := by
  have step (R : ℝ) : ShockInsurable (Fin 3) (Fin 3) (Fin 7) 2 R ↔ 5 ≤ R := by
    rw [seven_report_budget_iff _ _ _ (by decide) R]
    change (0 ≤ R ∧ 9 ≤ _) ↔ _
    rw [(seven_thresholds ⌊R⌋₊).1]
    by_cases hR : 0 ≤ R
    · rw [Nat.le_floor_iff hR]
      norm_num [hR]
    · exact iff_of_false (fun h => hR h.1) (fun h => hR (by linarith))
  exact ⟨by decide, fun h => by have := (step 4).mp h; norm_num at this,
    (step 5).mpr le_rfl, step⟩

/-- Seven nodes can be protected with exactly three budget units. -/
theorem seven_node_budget_iff (R : ℝ) :
    ShockInsurable (Fin 7) (Fin 1) (Fin 7) 2 R ↔ 3 ≤ R := by
  rw [seven_report_budget_iff _ _ _ (by decide) R]
  change (0 ≤ R ∧ 7 ≤ _) ↔ _
  rw [(seven_thresholds ⌊R⌋₊).2]
  by_cases hR : 0 ≤ R
  · rw [Nat.le_floor_iff hR]
    norm_num [hR]
  · exact iff_of_false (fun h => hR h.1) (fun h => hR (by linarith))

end MathEconLib.Examples.Choice.InterbankClearing
