/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.BinaryMonitoring
public import MathEconLibExamples.ContractTheory.HiddenAction

import Mathlib.Tactic.NormNum

/-!
# Buying a binary performance measure

Use the existing two-action production law and returns with square-root utility
and outside option zero. A pass pays the firm four. Expected revenue rises from
one to three, but the limiting wage bill absorbs three quarters of a unit.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.ContractTheory.HiddenAction

namespace MathEconLibExamples.ContractTheory.HiddenAction

/-- Both boundaries are strict, including when the other constraint has slack. -/
theorem monitoring_fee_iff (B : ℝ) {fee : ℝ} (hf : 0 < fee) :
    (∃ w : Bool → ℝ, LimitedLiability w ∧ TransferCap B w ∧
      GuaranteesProfit twoActionLaw Real.sqrt (BinaryMonitoring.cost (1 / 2)) 0
        twoActionReturn w (1 + fee)) ↔ 1 < B ∧ fee < 5 / 4 := by
  have hp : (twoActionLaw true).pmf true = 3 / 4 := by
    rw [twoActionLaw, bernoulliBool, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
    norm_num [threeQuarters]
  have hq : (twoActionLaw false).pmf true = 1 / 4 := by
    rw [twoActionLaw, bernoulliBool, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
    norm_num [quarter]
  have hi : (twoActionLaw true).expect twoActionReturn = 3 := by
    norm_num [twoActionLaw, bernoulliBool, FinDist.expect_mixture, FinDist.expect_pure,
      twoActionReturn, threeQuarters]
  have lo : (twoActionLaw false).expect twoActionReturn = 1 := by
    norm_num [twoActionLaw, bernoulliBool, FinDist.expect_mixture, FinDist.expect_pure,
      twoActionReturn, quarter]
  have h := BinaryMonitoring.recoverable_iff hp hq (by norm_num) (c := 1 / 2)
    (by norm_num) twoActionReturn B hf
  rw [hi, lo] at h
  norm_num at h
  exact h

end MathEconLibExamples.ContractTheory.HiddenAction
