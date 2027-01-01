/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Optimization.AssetSettlement
import Mathlib.Tactic

/-!
# Synthetic multi-asset clearing controls

The net rate and prices are fixture assumptions, not real market quotes.
-/

@[expose] public section
open Finset MathEconLib MathEconLib.Examples.AssetSettlement

namespace MathEconLibTest.AssetSettlement

/-- Synthetic redemption: true labels a token claim and false labels fiat. -/
noncomputable def quote : Unit → Quote Unit Bool :=
  fun _ => ⟨(), true, false, 98 / 100, 100⟩

def balances (usd : ℝ) : Unit → Bool → ℝ :=
  fun _ a => if a then 100 else -usd

noncomputable def mark : Bool → ℝ :=
  fun a => if a then 99 / 100 else 1

theorem price_certificate : IsPriceCertificate mark quote := by
  constructor
  · intro a
    cases a <;> norm_num [mark]
  · intro e
    cases e
    norm_num [spread, mark, quote]

/-- The sole redemption order attains the declared 98-unit fiat credit exactly. -/
theorem redemption_feasible (G : SimpleGraph Unit) :
    ∃ x f, Admissible quote x ∧ Settlement.IsPlan G (residual (balances 98) quote x) f := by
  have hr : residual (balances 98) quote (fun _ => 100) = 0 := by
    funext u a
    cases u
    cases a <;>
      norm_num [MathEconLib.Examples.AssetSettlement.residual, balances,
        conversionNet, conversionPulse, quote, Pi.single_apply]
  refine ⟨fun _ => 100, 0, ?_, ?_⟩
  · intro e
    cases e
    norm_num [Admissible, quote]
  · rw [hr]
    exact Settlement.IsPlan.zero

/-- A par payout cannot be inferred from the token label. -/
theorem par_redemption_impossible (G : SimpleGraph Unit) :
    ¬ ∃ x f, Admissible quote x ∧ Settlement.IsPlan G (residual (balances 100) quote x) f := by
  rintro ⟨x, f, hx, hf⟩
  have h := markedValue_nonneg mark price_certificate hx hf
  norm_num [markedValue, mark, balances, Fintype.sum_bool] at h

/-- Equal total marked value still does not establish feasibility under caps. -/
theorem cap_blocks_equal_value (G : SimpleGraph Unit) :
    let q : Unit → Quote Unit Bool := fun _ => ⟨(), true, false, 1, 1 / 2⟩
    let b : Unit → Bool → ℝ := fun _ a => if a then 1 else -1
    markedValue (fun _ => 1) b = 0 ∧
      ¬ ∃ x f, Admissible q x ∧ Settlement.IsPlan G (residual b q x) f := by
  dsimp
  constructor
  · norm_num [markedValue, Fintype.sum_bool]
  · rintro ⟨x, f, hx, hf⟩
    have hz : ∑ u, residual (fun (_ : Unit) a => if a then 1 else -1)
        (fun _ => ⟨(), true, false, 1, 1 / 2⟩) x u = 0 :=
      hf.sum_eq_zero_of_closed univ (by simp)
    have htrue := congrFun hz true
    norm_num [MathEconLib.Examples.AssetSettlement.residual,
      conversionNet, conversionPulse, Pi.single_apply] at htrue
    have hcap := (hx ()).2.1
    norm_num at hcap
    linarith

end MathEconLibTest.AssetSettlement
