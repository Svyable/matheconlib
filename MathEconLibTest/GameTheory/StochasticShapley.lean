/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the Shapley operator synthesis: finite minimax
certificate → contraction → checkable error bound, with the two-state
dynamic matching-pennies values `2 / 3` and `2` pinned. -/

set_option linter.privateModule false

open MathEconLib.GameTheory.StochasticGame NNReal

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  (G : DiscountedStochasticGame S A B) (β : ℝ≥0)
  (T : (S → ℝ) → S → ℝ)
  (hcert : ∀ v s, IsValue (G.stageMatrix β v s) (T v s))

example {M : A → B → ℝ} {v w : ℝ} (hv : IsValue M v) (hw : IsValue M w) :
    v = w :=
  hv.unique hw

example (hβ : β < 1) : ContractingWith β T :=
  shapley_contractingWith G β T hcert hβ

example (hβ : β < 1) : ∃! v : S → ℝ, T v = v :=
  existsUnique_fixedPoint G β T hcert hβ

example (hβ : β < 1) (v : S → ℝ) :
    ‖v - valueFunction G β T hcert hβ‖ ≤ ‖v - T v‖ / (1 - (β : ℝ)) :=
  norm_sub_valueFunction_le G β T hcert hβ v

example (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖T^[n] v - valueFunction G β T hcert hβ‖
      ≤ ‖v - T v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  norm_iterate_sub_valueFunction_le G β T hcert hβ v n

example (hβ : β < 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ s a b, |G.reward s a b| ≤ R) :
    ‖valueFunction G β T hcert hβ‖ ≤ R / (1 - (β : ℝ)) :=
  norm_valueFunction_le_of_reward_bound G β T hcert hβ hR0 hR

example : IsValue (fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1) 0 :=
  isValue_matchingPennies_static

example :
    valueFunction matchingPennies matchingPenniesDiscount
        matchingPenniesOperator matchingPennies_cert (by
          rw [matchingPenniesDiscount]; norm_num) 0 = 2 / 3 :=
  matchingPennies_valueFunction_zero

example :
    valueFunction matchingPennies matchingPenniesDiscount
        matchingPenniesOperator matchingPennies_cert (by
          rw [matchingPenniesDiscount]; norm_num) 1 = 2 :=
  matchingPennies_valueFunction_one

example (n : ℕ) :
    ‖matchingPenniesOperator^[n] 0
        - valueFunction matchingPennies matchingPenniesDiscount
            matchingPenniesOperator matchingPennies_cert (by
              rw [matchingPenniesDiscount]; norm_num)‖
      ≤ 2 * (1 / 2 : ℝ) ^ n :=
  matchingPennies_iterate_error_le n
