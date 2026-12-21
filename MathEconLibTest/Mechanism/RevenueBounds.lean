/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! # Revenue can be unique even when payments differ off support -/

set_option linter.privateModule false

open MathEconLib.Mechanism.DirectMechanism.Quasilinear MathEconLib.Probability

private noncomputable def matchValue (t s : Bool) : ℝ := if t = s then 2 else 0
private noncomputable def cap (t : Bool) : ℝ := if t then 1 else 0

example : ∃ p ∈ boundedPayments matchValue id 0 cap 0,
    ∃ q ∈ boundedPayments matchValue id 0 cap 0, p ≠ q ∧
    (FinDist.pure false).expect p = (FinDist.pure false).expect q ∧
    (FinDist.pure true).expect p < (FinDist.pure true).expect q := by
  refine ⟨0, ?_, cap, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t
      cases t <;> norm_num [cap]
    · intro t s
      cases t <;> cases s <;> norm_num [matchValue]
  · constructor
    · intro t
      cases t <;> norm_num [cap]
    · intro t s
      cases t <;> cases s <;> norm_num [matchValue, cap]
  · intro h
    have ht := congrFun h true
    norm_num [cap] at ht
  · norm_num [FinDist.expect_pure, cap]
  · norm_num [FinDist.expect_pure, cap]

#print axioms exists_payment_extrema
#print axioms boundedPayments_mix
#print axioms revenue_range
#print axioms revenue_equivalence_iff
#print axioms revenue_minimax
#print axioms existsUnique_minimax_payment
#print axioms minimumRegret_revenueBounds
