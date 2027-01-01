/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueCover

/-!
# Transferring the reporting bounds to routed payments

A bank can receive payments even if its external cash is wiped out. At
full settlement only the residual loss matters. Allow cash and routing
to depend on the entire shock. Assume each affected node has residual
loss d and each unaffected node already has enough. Dividing injections
by d preserves the information available to the regulator and reduces
the problem to the unit model. Strict leakage ensures uniqueness.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

variable {B A S : Type*} [Fintype B] [Fintype A]

private theorem full_settlement_iff (D : S → Finset (B × A))
    (w : S → B × A → B × A → ℝ) (cash : S → B × A → ℝ) {d : ℝ}
    (hw : ∀ s i j, 0 ≤ w s i j) (out : ∀ s i, ∑ j, w s i j < 1)
    (loss : ∀ s i, i ∈ D s → cash s i + receipts (w s) 1 i = 1 - d)
    (safe : ∀ s i, i ∉ D s → 1 ≤ cash s i + receipts (w s) 1 i) (R : ℝ) :
    CommittedBudget w cash 1 0 1 R ↔
      ∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧ ∀ s i, i ∈ D s → d ≤ u i := by
  constructor
  · rintro ⟨u, hu, hb, hq⟩
    refine ⟨u, hu, hb, fun s i hi => ?_⟩
    have stepEq : min (1 : ℝ) (max 0 (cash s i + u i + receipts (w s) 1 i)) = 1 :=
      congrFun (hq s).1.2 i
    have h := loss s i hi
    grind
  · rintro ⟨u, hu, hb, fund⟩
    refine ⟨u, hu, hb, fun s => ?_⟩
    have full : clears (w s) 1 (cash s + u) 0 1 := by
      refine ⟨by simp, funext fun i => ?_⟩
      change min (1 : ℝ) (max 0 (cash s i + u i + receipts (w s) 1 i)) = 1
      apply min_eq_left
      apply le_max_of_le_right
      by_cases hi : i ∈ D s
      · linarith only [fund s i hi, loss s i hi]
      · linarith only [hu i, safe s i hi]
    exact ⟨full, fun _ hp => unique _ _ _ _ (hw s) (out s) hp full⟩

private theorem scale_plan (D : S → Finset (B × A)) {d : ℝ} (hd : 0 < d) (R : ℝ) :
    (∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧ ∀ s i, i ∈ D s → d ≤ u i) ↔
    (∃ u : B × A → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R / d ∧ ∀ s i, i ∈ D s → 1 ≤ u i) := by
  constructor
  · rintro ⟨u, hu, hb, fund⟩
    refine ⟨fun i => u i / d, fun i => div_nonneg (hu i) hd.le, ?_, fun s i hi => ?_⟩
    · simpa only [div_eq_mul_inv, ← Finset.sum_mul] using (div_le_div_iff_of_pos_right hd).mpr hb
    · exact (one_le_div hd).mpr (fund s i hi)
  · rintro ⟨u, hu, hb, fund⟩
    refine ⟨fun i => u i * d, fun i => mul_nonneg (hu i) hd.le, ?_, fun s i hi => ?_⟩
    · rw [← Finset.sum_mul]
      exact (le_div_iff₀ hd).mp hb
    · exact le_mul_of_one_le_left hd.le (fund s i hi)

/-- With a common positive residual loss, the exact unit-shock criterion
applies at the budget divided by that loss. Both directions use the very
same reporting rule, including when a report is unused. -/
theorem routed_rescue_iff (B A L : Type*) [Fintype B] [Fintype A] [DecidableEq (B × A)]
    (k : ℕ) (w : {D : Finset (B × A) // D.card ≤ k} → B × A → B × A → ℝ)
    (cash : {D : Finset (B × A) // D.card ≤ k} → B × A → ℝ) {d : ℝ}
    (hd : 0 < d) (hw : ∀ s i j, 0 ≤ w s i j) (out : ∀ s i, ∑ j, w s i j < 1)
    (loss : ∀ s i, i ∈ s.val → cash s i + receipts (w s) 1 i = 1 - d)
    (safe : ∀ s i, i ∉ s.val → 1 ≤ cash s i + receipts (w s) 1 i) (R : ℝ) :
    (∃ g : {D : Finset (B × A) // D.card ≤ k} → L, ReportedBudget w cash 1 0 1 g R) ↔
      ShockInsurable B A L k (R / d) := by
  unfold ShockInsurable ReportedBudget
  apply exists_congr
  intro g
  apply forall_congr'
  intro l
  let D (s : {s // g s = l}) := s.val.val
  rw [full_settlement_iff D _ _ (fun s => hw s.val) (fun s => out s.val)
        (fun s => loss s.val) (fun s => safe s.val),
      full_settlement_iff D _ _ (d := 1) (by simp) (by simp)
        (by intro s i hi; simp [D] at hi; simp [hi, receipts])
        (by intro s i hi; simp [D] at hi; simp [hi, receipts])]
  exact scale_plan D hd R

end MathEconLib.Examples.Choice.InterbankClearing
