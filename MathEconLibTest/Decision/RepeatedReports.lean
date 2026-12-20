/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! A copied signal and two independent signals with the same one-report marginals. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

private def correct (a θ : Bool) : ℝ := if a = θ then 1 else 0

private noncomputable def report (θ : Bool) : FinDist Bool :=
  if θ then FinDist.pure true else FinDist.uniform

private noncomputable def copied (θ : Bool) : FinDist (Bool × Bool) :=
  if θ then FinDist.pure (true, true) else
    FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure (true, true)) (FinDist.pure (false, false))

private noncomputable def fresh (θ : Bool) : FinDist (Bool × Bool) :=
  if θ then FinDist.pure (true, true) else FinDist.uniform

example (θ x y : Bool) :
    (fresh θ).pmf (x, y) = (report θ).pmf x * (report θ).pmf y := by
  cases θ <;> cases x <;> cases y <;>
    norm_num [fresh, report, FinDist.pure_pmf, FinDist.uniform_pmf]

example (θ x y : Bool) :
    (copied θ).pmf (x, y) = if x = y then (report θ).pmf x else 0 := by
  cases θ <;> cases x <;> cases y <;>
    norm_num [copied, report, FinDist.pure_pmf, FinDist.mixture_pmf, FinDist.uniform_pmf,
      -FinDist.pmf_eq_coe]

example : decisionValue FinDist.uniform FinDist.pure correct -
    decisionValue FinDist.uniform report correct = 1 / 4 := by
  have h := decisionValue_sub_garble_eq_sum_min FinDist.uniform FinDist.pure correct report
  simp only [FinDist.finMixture_pure_left] at h
  rw [h]
  norm_num [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, FinDist.pure_pmf,
    report, correct, min_def, max_def]

/-- Copying preserves the one-report loss. Independent resampling halves it. -/
example :
    let loss := fun P : Bool → FinDist (Bool × Bool) ↦
      decisionValue FinDist.uniform FinDist.pure correct - decisionValue FinDist.uniform P correct
    loss copied = 1 / 4 ∧ loss fresh = 1 / 8 := by
  have h (P : Bool → FinDist (Bool × Bool)) :=
    decisionValue_sub_garble_eq_sum_min FinDist.uniform FinDist.pure correct P
  simp only [FinDist.finMixture_pure_left] at h
  dsimp only
  rw [h copied, h fresh]
  norm_num [signalPayoff, Fintype.sum_prod_type, Fintype.sum_bool, FinDist.uniform_pmf,
    FinDist.pure_pmf, FinDist.mixture_pmf, copied, fresh, correct, min_def, max_def,
    -FinDist.pmf_eq_coe]

#print axioms gainOverlap_independentReports
#print axioms decisionValue_loss_le_prod_overlap
#print axioms decisionValue_loss_le_pow_overlap
#print axioms min_stateGain_le_decisionValue_loss
