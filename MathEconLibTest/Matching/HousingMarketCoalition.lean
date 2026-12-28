/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Matching.HousingMarket.CoalitionIncentives
public import MathEconLibExamples.Matching.HousingMarket

/-! # Coalition incentive boundary controls -/

@[expose] public section

namespace MathEconLibTest.Matching.HousingMarket

open MathEconLib.Matching
open MathEconLibExamples.Matching.HousingMarket

/-- A misreport can benefit another coalition member if the deviating agent loses.
The existing three-house example has precisely this behavior. -/
theorem dropped_weak_gain_control :
    (∀ j : Fin 3, j ∉ ({0, 2} : Set (Fin 3)) →
      reportedMarket.pref j = market.pref j) ∧
    market.lt 2 (market.ttcAllocation 2) (reportedMarket.ttcAllocation 2) ∧
    market.lt 0 (reportedMarket.ttcAllocation 0) (market.ttcAllocation 0) := by
  refine ⟨?_, ?_, misreport_changes_other_and_hurts_self.2⟩
  · intro j hj
    exact Function.update_of_ne (fun h ↦ hj (Or.inl h)) _ _
  · rw [ttcAllocation_market, ttcAllocation_reportedMarket, market_lt_iff]
    decide

/-- Empty coalition needs no nonemptiness or strict gain hypothesis. -/
theorem empty_coalition {I H : Type*} [Fintype I]
    {mkt mkt' : HousingMarket I H}
    (he : mkt'.endow = mkt.endow) (hp : ∀ j, mkt'.pref j = mkt.pref j) :
    mkt'.ttcAllocation = mkt.ttcAllocation :=
  HousingMarket.ttcAllocation_eq_of_coalition_weakly_prefers he (S := ∅)
    (fun j _ ↦ hp j) (fun _ hj ↦ False.elim hj)

end MathEconLibTest.Matching.HousingMarket
