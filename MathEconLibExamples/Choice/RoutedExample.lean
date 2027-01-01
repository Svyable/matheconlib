/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairReports
public import MathEconLibExamples.Choice.RoutedRescue
import Mathlib.Data.Fintype.Prod

/-!
# Seven rescue reports on a cross-asset network

Three banks settle in three assets. Each node routes one quarter of its
payment to the next bank in the next asset and the other three quarters
outside. At unit settlement each node therefore receives one quarter.
A node that loses its entire unit of external cash needs three quarters
of additional finance. Reports must cover every pair of such losses.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

/-- Advance one bank and one asset, cycling modulo three. -/
def crossAssetNext (i : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (i.1 + 1, i.2 + 1)

/-- The internal creditor receives a quarter of the debtor's payment. -/
def crossAssetRoute (i j : Fin 3 × Fin 3) : ℝ :=
  if crossAssetNext i = j then 1 / 4 else 0

/-- Every internal transfer changes both the bank and the asset. -/
theorem cross_asset_loop_free :
    ∀ i j, 0 < crossAssetRoute i j → i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
  have h : ∀ i, i.1 ≠ (crossAssetNext i).1 ∧ i.2 ≠ (crossAssetNext i).2 := by decide
  intro i j hp
  unfold crossAssetRoute at hp
  split at hp
  · next he => exact he ▸ h i
  · exact False.elim ((lt_irrefl _) hp)

private theorem cross_asset_receipts (i : Fin 3 × Fin 3) :
    receipts crossAssetRoute 1 i = 1 / 4 := by
  have inverse : ∀ x y : Fin 3 × Fin 3,
      crossAssetNext x = y ↔ x = (y.1 + 2, y.2 + 2) := by decide
  simp [receipts, crossAssetRoute, inverse]

/-- On this network a budget covers unique unit settlement with seven
possible reports and up to two sudden cash losses exactly from 15/4. -/
theorem cross_asset_pair_budget_iff (R : ℝ) :
    let w := fun _ : {D : Finset (Fin 3 × Fin 3) // D.card ≤ 2} => crossAssetRoute
    let cash := fun (s : {D : Finset (Fin 3 × Fin 3) // D.card ≤ 2}) i =>
      if i ∈ s.val then (0 : ℝ) else 1
    (∃ g : {D : Finset (Fin 3 × Fin 3) // D.card ≤ 2} → Fin 7,
      ReportedBudget w cash 1 0 1 g R) ↔ 15 / 4 ≤ R := by
  intro w cash
  have hw : ∀ s i j, 0 ≤ w s i j := by
    intro s i j
    simp only [w, crossAssetRoute]
    split <;> norm_num
  have out : ∀ s i, ∑ j, w s i j < 1 := by
    intro s i
    norm_num [w, crossAssetRoute]
  have loss : ∀ s i, i ∈ s.val → cash s i + receipts (w s) 1 i = 1 - 3 / 4 := by
    intro s i hi
    norm_num [w, cash, hi, cross_asset_receipts]
  have safe : ∀ s i, i ∉ s.val → 1 ≤ cash s i + receipts (w s) 1 i := by
    intro s i hi
    norm_num [w, cash, hi, cross_asset_receipts]
  rw [routed_rescue_iff _ _ _ 2 w cash (d := 3 / 4) (by norm_num) hw out loss safe R,
    seven_report_rounding_gap.2.2.2, le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)]
  norm_num

end MathEconLib.Examples.Choice.InterbankClearing
