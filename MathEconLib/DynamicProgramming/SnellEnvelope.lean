/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.OptimalStopping

/-!
# The value function is the least excessive majorant

A function is *excessive* when it dominates the exit payoff and its own
one-step waiting value. The Bellman value is excessive, and every excessive
function bounds it from above: the value function is the least excessive
majorant of the exit payoff. This is the classical Snell envelope
characterization of optimal stopping, stated for the finite stationary
carrier in `OptimalStopping.lean`.

The point of the one-sided bound is certification without solving the
model. Downstream, the retirement-option example in
`matheconlib/matheconlib#2052` can certify a candidate value through
`StoppingBridge`: exhibiting one excessive majorant on the stopping side
shows no stationary rule beats it. The same bound is an alternative
certificate for the reservation-fee lane: `reservationFee_error` currently
rests on the sup-norm residual route `βε/(1-β)`, while an excessive
majorant bounds the fee model's value directly.

## References

* Snell, *Applications of martingale system theorems*, Transactions of
  the American Mathematical Society, 1952. The least excessive majorant
  characterization is classical.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.OptimalStopping

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0)

/-- A function is excessive when it dominates the exit payoff and its own
one-step waiting value at every state. -/
def IsExcessive (u : S → ℝ) : Prop := M.exit ≤ u ∧ waitValue M β u ≤ u

/-- Excessiveness is exactly the one-step Bellman domination. -/
theorem isExcessive_iff_bellman_le {u : S → ℝ} :
    IsExcessive M β u ↔ bellman M β u ≤ u := by
  constructor
  · rintro ⟨h1, h2⟩ s
    exact max_le (h1 s) (h2 s)
  · intro h
    refine ⟨fun s ↦ (le_max_left _ _).trans (h s),
      fun s ↦ (le_max_right _ _).trans (h s)⟩

private theorem bellman_mono : Monotone (bellman M β) := by
  intro f g h s
  exact max_le_max le_rfl (add_le_add_right
    (mul_le_mul_of_nonneg_left ((M.row s).expect_mono f g h) β.coe_nonneg) _)

variable (hβ : β < 1)

/-- The Bellman value is itself excessive. -/
theorem isExcessive_valueFunction : IsExcessive M β (valueFunction M β hβ) :=
  Iff.mpr (isExcessive_iff_bellman_le M β) (fixed M β hβ).le

/-- Every excessive function bounds the Bellman value from above. -/
theorem valueFunction_le_of_isExcessive {u : S → ℝ} (hu : IsExcessive M β u) :
    valueFunction M β hβ ≤ u := by
  have hstep : bellman M β u ≤ u := Iff.mp (isExcessive_iff_bellman_le M β) hu
  apply le_of_tendsto ((contracts M β hβ).tendsto_iterate_fixedPoint u)
  apply Filter.Eventually.of_forall
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (bellman_mono M β ih).trans hstep

/-- The Bellman value is the least excessive majorant of the exit payoff. -/
theorem valueFunction_isLeast_isExcessive :
    IsLeast {u | IsExcessive M β u} (valueFunction M β hβ) :=
  ⟨isExcessive_valueFunction M β hβ,
    fun _u hu ↦ valueFunction_le_of_isExcessive M β hβ hu⟩

end MathEconLib.DynamicProgramming.OptimalStopping
