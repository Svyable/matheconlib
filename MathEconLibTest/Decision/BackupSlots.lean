/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # Two workers with common or disjoint outages -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.Decision.BackupSlots

noncomputable section

private def outage (p : unitInterval) : FinDist Bool :=
  ⟨fun x ↦ if x then p.val else 1 - p.val, by
    constructor
    · intro i
      cases i
      · exact sub_nonneg.mpr p.property.2
      · exact p.property.1
    · simp⟩

private theorem outage_apply (p : unitInterval) (i : Bool) :
    outage p i = if i then p.val else 1 - p.val := rfl

private def common : unitInterval := ⟨1 / 10, by norm_num [Set.mem_Icc]⟩
private def separate : unitInterval := ⟨1 / 5, by norm_num [Set.mem_Icc]⟩

private def requests (n : ℕ) (b : Bool) := if b then n else 0

example : surplus (outage common) (requests 2) 200 25 0 = 0 ∧
    surplus (outage common) (requests 2) 200 25 1 = -5 ∧
    surplus (outage common) (requests 2) 200 25 2 = -10 ∧
    surplus (outage separate) (requests 1) 200 25 1 = 15 ∧
    surplus (outage separate) (requests 1) 200 25 2 = -10 := by
  norm_num [surplus, FinDist.expect, FinDist.pmf_eq_coe, outage_apply, requests,
    common, separate, Fintype.sum_bool, smul_eq_mul, min_def]

example : ∀ j, j ≤ 2 → surplus (outage common) (requests 2) 200 20 j ≤
    surplus (outage common) (requests 2) 200 20 1 := by
  apply (optimal_slots_iff (outage common) (requests 2) 200 20 (by norm_num)
    (k := 1) (N := 2) (by decide)).mpr
  constructor <;> intro _ <;> rw [FinDist.probEvent_eq_sum_ite] <;>
    norm_num [Fintype.sum_bool, requests, outage_apply, common]

example : surplus (outage common) (requests 2) 200 20 0 = 0 ∧
    surplus (outage common) (requests 2) 200 20 1 = 0 ∧
    surplus (outage common) (requests 2) 200 20 2 = 0 := by
  norm_num [surplus, FinDist.expect, FinDist.pmf_eq_coe, outage_apply, requests,
    common, Fintype.sum_bool, smul_eq_mul, min_def]
