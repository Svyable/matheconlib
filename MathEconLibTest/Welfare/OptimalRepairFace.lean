/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.OptimalRepairFace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Zero-weight groups may be pinned by a binding comparison, not by a cost weight. -/

open MathEconLib.Probability FinDist
open MathEconLib.Probability.FinDist.Examples.InformationRepair

namespace MathEconLibTest.OptimalRepairFace

public def earnings (i : Bool) : ℝ := if i then 1 else 0

public def zeroTransfer (_ : Bool) : ℝ := 0

public def slackNet (i : Bool) : ℝ := if i then 1 else 0

public def raisedTransfer (i : Bool) : ℝ := if i then 0 else 1

private theorem zero_feasible :
    Feasible id earnings zeroTransfer 0 0 zeroTransfer := by
  refine ⟨?_,?_,?_⟩
  · intro i
    norm_num [zeroTransfer]
  · intro i
    norm_num [zeroTransfer]
  · intro i j _
    norm_num [zeroTransfer]

/-- The zero-probability low-earnings group is fixed because its active
comparison leads to the paid group true. -/
public theorem zero_weight_pinned :
    ∀ q, Feasible id earnings zeroTransfer 0 0 q →
      (FinDist.pure true).expect q = (FinDist.pure true).expect zeroTransfer →
      q false = 0 := by
  have hp : TightReach id earnings zeroTransfer 0 zeroTransfer false true :=
    TightReach.tail (TightReach.refl false) ⟨false,true,rfl,rfl,by norm_num [earnings],
      by norm_num [zeroTransfer]⟩
  intro q hq hc
  have he := payment_eq_of_tight_path_to_paid id earnings zeroTransfer 0 0
    (FinDist.pure true) (show zeroTransfer ≤ q from hq.1) hq hc hp (by simp)
  exact he

/-- Relaxing only the comparison slack makes the unpaid group movable. -/
public theorem slack_allows_free_increase :
    Feasible id earnings slackNet 0 0 zeroTransfer ∧
      Feasible id earnings slackNet 0 0 raisedTransfer ∧
      (FinDist.pure true).expect raisedTransfer = (FinDist.pure true).expect zeroTransfer ∧
      zeroTransfer false < raisedTransfer false := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro i
      norm_num [zeroTransfer]
    · intro i
      cases i <;> norm_num [zeroTransfer,slackNet]
    · intro i j h
      cases i <;> cases j <;> norm_num [earnings,zeroTransfer,slackNet] at *
  · refine ⟨?_,?_,?_⟩
    · intro i
      cases i <;> norm_num [raisedTransfer]
    · intro i
      cases i <;> norm_num [raisedTransfer,slackNet]
    · intro i j h
      cases i <;> cases j <;> norm_num [earnings,raisedTransfer,slackNet] at *
  · simp [expect_pure,raisedTransfer,zeroTransfer]
  · norm_num [zeroTransfer,raisedTransfer]

/-- Actual household weighted-cost version uses the pushforward; no extra
weight approximation or group-only modeling assumption. -/
public theorem pinned_household_consumer :
    (∀ q, Feasible id earnings zeroTransfer 0 0 q →
      (FinDist.pure true).expect (fun i ↦ q (id i)) =
      (FinDist.pure true).expect (fun i ↦ zeroTransfer (id i)) → q false = zeroTransfer false) ↔
      ∃ v, TightReach id earnings zeroTransfer 0 zeroTransfer false v ∧
        0 < ((FinDist.pure true).map id).pmf v := by
  exact household_fixed_iff_tight_path id earnings zeroTransfer 0 0 (FinDist.pure true)
    zero_feasible (fun _ hq ↦ hq.1) false

end MathEconLibTest.OptimalRepairFace
