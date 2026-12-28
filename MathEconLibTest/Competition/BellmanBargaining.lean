/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.BellmanBargaining
import Mathlib.Tactic.NormNum

/-!
# Bargaining timing regression

A current positive offer of four is dominated by waiting for ten at discount one half.
Raising the initial offer to five makes the acceptance and waiting alternatives tie.
-/

@[expose] public section

namespace MathEconLibTest.Competition.BellmanBargaining

open MathEconLib.Competition.BellmanBargaining MathEconLib.Competition.BilateralBargaining NNReal

def offers (now : ℝ) (t : ℕ) : ℝ := if t = 0 then now else if t = 1 then 10 else 0

theorem future_value (now : ℝ) : value (offers now) (1/2) 1 (some 1) = 10 := by
  rw [value_step]
  norm_num [value, offers]

theorem two_period_value (now : ℝ) :
    value (offers now) (1/2) 2 (some 0) = max now 5 := by
  rw [value_step, future_value]
  norm_num [offers]

/-- Positive immediate gains over zero do not imply acceptance over waiting. -/
theorem delay_strict : value (offers 4) (1/2) 2 (some 0) = 5 ∧
    StrictlyImplementable 1 1 2 2 ∧
    ¬ Implementable 1 1 (2 - 5/2) (2 - 5/2) := by
  refine ⟨by rw [two_period_value]; norm_num, ?_, ?_⟩
  · rw [frictionless_strict_iff]; norm_num
  · intro h
    have hh := (bargain_accept_iff (offers 4) (1/2) 1 0 2 2 (5/2) (5/2)
      (by norm_num [offers]) (by rw [future_value]; norm_num)).mp h
    rw [two_period_value] at hh
    norm_num [offers] at hh

/-- Exactly at the cutoff agreement is implementable, but strict bilateral
improvement is impossible. Its maximum Nash product is zero. -/
theorem acceptance_tie :
    Implementable 1 1 (5/2 - 5/2) (5/2 - 5/2) ∧
      ¬ StrictlyImplementable 1 1 (5/2 - 5/2) (5/2 - 5/2) ∧
      IsGreatest
        (gainProduct 1 0 0 '' {q | LeftIR 1 0 0 q} ∪
          gainProduct 1 0 0 '' {q | LeftIR 1 0 0 q}) 0 := by
  have hg : (5/2 : ℝ) + 5/2 = offers 5 0 := by norm_num [offers]
  have hd : (5/2 : ℝ) + 5/2 = ((1/2 : ℝ≥0) : ℝ) *
      value (offers 5) (1/2) 1 (some 1) := by rw [future_value]; norm_num
  refine ⟨(bargain_accept_iff _ _ _ _ _ _ _ _ hg hd).mpr ?_, ?_, ?_⟩
  · rw [two_period_value]
    norm_num [offers]
  · rw [bargain_strict_iff _ _ _ _ _ _ _ _ hg hd, future_value]
    norm_num [offers]
  · have h := bargain_product (offers 5) (1/2) 1 0 (5/2) (5/2) (5/2) (5/2) hg hd
      (by rw [future_value]; norm_num [offers])
    rw [future_value] at h
    norm_num [offers] at h ⊢
    exact h

/-- The rule waits below the threshold and actually accepts at equality. -/
theorem tie_rule_exact :
    acceptNow (offers 4) (1/2) 1 0 = false ∧
      acceptNow (offers 5) (1/2) 1 0 = true := by
  constructor
  · cases h : acceptNow (offers 4) (1/2) 1 0
    · rfl
    · have hh := (acceptNow_iff _ _ _ _).mp h
      rw [future_value] at hh
      norm_num [offers] at hh
  · apply (acceptNow_iff _ _ _ _).mpr
    rw [future_value]
    norm_num [offers]

end MathEconLibTest.Competition.BellmanBargaining
