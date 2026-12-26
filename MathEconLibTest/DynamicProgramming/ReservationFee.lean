/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signatures for one-time fees and stationary stopping. -/

open MathEconLib.DynamicProgramming MathEconLib.DynamicProgramming.OptimalStopping NNReal

namespace MathEconLibTest.DynamicProgramming.ReservationFee

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0) (hβ : β < 1)

example (N : Model S) {d : ℝ} (rows : M.row = N.row)
    (exit : ∀ i, M.exit i - N.exit i ≤ d)
    (flow : ∀ i, M.flow i - N.flow i ≤ (1 - (β : ℝ)) * d) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤ d :=
  value_sub_le_of_payoffs M β hβ N rows exit flow s

example (p q : ℝ) (s : S) :
    |valueFunction (withFee M p) β hβ s - valueFunction (withFee M q) β hβ s| ≤
      |p - q| :=
  value_withFee_lipschitz M β hβ p q s

example (s : S) : ContractingWith β (impliedFee M β hβ s) :=
  impliedFee_contracts M β hβ s

example (p : ℝ) (v : S → ℝ) (s : S)
    (hv : bellman (withFee M p) β v = v) (ht : M.exit s - p = waitValue M β v s) :
    reservationFee M β hβ s = p :=
  reservationFee_eq_of_fixed M β hβ p v s hv ht

example (p : ℝ) (s : S) :
    |p - reservationFee M β hβ s| ≤
      |M.exit s - p - waitValue M β (valueFunction (withFee M p) β hβ) s| /
        (1 - (β : ℝ)) :=
  reservationFee_error M β hβ p s

example (p : ℝ) (s : S) :
    M.exit s - p = waitValue M β (valueFunction (withFee M p) β hβ) s ↔
      p = reservationFee M β hβ s :=
  tie_withFee_iff M β hβ p s

example (p : ℝ) (s : S) :
    stopOnTies (withFee M p) β (valueFunction (withFee M p) β hβ) s = true ↔
      p ≤ reservationFee M β hβ s :=
  stopOnTies_withFee_iff M β hβ p s

example (p : ℝ) (π : S → Bool) :
    IsOptimal (withFee M p) β hβ π ↔
      ∀ s, if π s then p ≤ reservationFee M β hβ s else reservationFee M β hβ s ≤ p :=
  isOptimal_withFee_iff M β hβ p π

example (s : S) (v : S → ℝ) :
    StochasticBellman.bellman (feeModel M s) β v =
      bellman (withFee M (M.exit s - waitValue M β v s)) β v :=
  bellman_feeModel M β s v

example (s : S) :
    reservationFee M β hβ s =
      M.exit s - waitValue M β (StochasticBellman.valueFunction (feeModel M s) β hβ) s :=
  reservationFee_eq_of_feeModel M β hβ s

example (s : S) (v : S → ℝ) :
    |M.exit s - waitValue M β v s - reservationFee M β hβ s| ≤
      (β : ℝ) * (‖v - StochasticBellman.bellman (feeModel M s) β v‖ / (1 - (β : ℝ))) :=
  reservationFee_error_of_residual M β hβ s v

end MathEconLibTest.DynamicProgramming.ReservationFee
