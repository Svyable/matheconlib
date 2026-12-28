/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.PoolingInformation
import Mathlib.Tactic.NormNum

/-! A fair bit is strictly informative when revealed, and pooling it into one
report loses exactly log 2 nats. A point prior has no such loss. -/

open MathEconLib.Probability
open MathEconLib.Decision.Channel
open scoped BigOperators

@[expose] public section
noncomputable section

namespace MathEconLibTest.PoolingInformation

/-- Fair prior on two states. -/
def fair : FinDist Bool := FinDist.uniform

/-- Perfect revelation. -/
def reveal (s : Bool) : FinDist Bool := FinDist.pure s

/-- Pool both reports. -/
def erase (_ : Bool) : Unit := ()

private theorem prior_half (a : Bool) : fair.pmf a = 1 / 2 := by
  norm_num [fair, FinDist.uniform_pmf]

private theorem fair_apply (a : Bool) : fair a = 1 / 2 := prior_half a

private theorem marginal_half (a : Bool) : marginal fair reveal a = 1 / 2 := by
  cases a <;> norm_num [marginal, Fintype.sum_bool,
      prior_half, fair_apply, reveal, FinDist.pure_pmf, FinDist.pmf_eq_coe]

private theorem erase_row (s : Bool) : (pool reveal erase s).pmf () = 1 := by
  simpa only [Fintype.sum_unique] using (pool reveal erase s).sum_one

private theorem erase_marginal : marginal fair (pool reveal erase) () = 1 := by
  rw [marginal_pool]
  norm_num [erase, marginal_half, Fintype.sum_bool]

/-- Erasing a perfect bit report strictly loses information; the witness uses
the actual positive-support criterion, not just a numerical log evaluation. -/
theorem fair_bit_strict :
    information fair (pool reveal erase) < information fair reveal := by
  apply (information_pool_lt_iff fair reveal erase).mpr
  refine ⟨true, ?_, true, ?_, ?_⟩
  · rw [prior_half]; norm_num
  · rw [marginal_half]; norm_num
  · norm_num [reveal, FinDist.pure_pmf, marginal_half, erase, erase_row, erase_marginal]

/-- The actual information loss for the fair bit is log 2 nats. -/
theorem fair_bit_loss :
    information fair reveal - information fair (pool reveal erase) = Real.log 2 := by
  have h : information fair (pool reveal erase) = 0 := by
    apply (information_eq_zero_iff fair (pool reveal erase)).mpr
    intro s _ a
    cases a
    rw [erase_row, erase_marginal]
  rw [h, sub_zero]
  norm_num [information, Fintype.sum_bool,
      reveal, FinDist.pure_pmf, FinDist.pmf_eq_coe, prior_half, marginal_half]
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  ring

/-- With a point prior, reports associated only with an impossible state do not
impose false equality constraints. -/
theorem point_prior_lossless :
    information (FinDist.pure true) reveal =
      information (FinDist.pure true) (pool reveal erase) := by
  have h : information (FinDist.pure true) reveal = 0 := by
    apply (information_eq_zero_iff (FinDist.pure true) reveal).mpr
    intro s hs a
    cases s
    · norm_num [FinDist.pure_pmf, FinDist.pmf_eq_coe] at hs
    · cases a <;> norm_num [marginal, Fintype.sum_bool,
      reveal, FinDist.pure_pmf, FinDist.pmf_eq_coe]
  have h' : information (FinDist.pure true) (pool reveal erase) = 0 := by
    apply (information_eq_zero_iff (FinDist.pure true) (pool reveal erase)).mpr
    intro s _ a
    cases a
    rw [erase_row]
    norm_num [marginal, Fintype.sum_bool, FinDist.pure_pmf, erase_row]
  rw [h, h']

end MathEconLibTest.PoolingInformation
