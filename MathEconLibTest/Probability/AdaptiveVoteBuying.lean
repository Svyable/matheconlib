/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Adaptive vote buying regressions

The dictate-or-tilt dichotomy at an `ℓ²` price, and its pieces.
-/

open MathEconLib.Probability MathEconLib.Probability.VoteTree

noncomputable section

-- A finished vote: heads costs the pessimistic buyer `1`, tails costs `L`.
example (rate L : ℝ) : pessimistValue (α := Fin 2) rate L (.decided false) = L := by
  simp [pessimistValue]

example (rate L : ℝ) : pessimistValue (α := Fin 2) rate L (.decided true) = 1 := by
  simp [pessimistValue]

-- The pessimistic value is positive once the tails loss is.
example (rate : ℝ) (T : VoteTree (Fin 3)) : 0 < pessimistValue rate (1 / 4) T :=
  pessimistValue_pos (by norm_num) T

-- The dictating buyer attains the pessimistic value exactly.
example (rate L : ℝ) (T : VoteTree (Fin 3)) :
    attackExpect T (dictationPlan rate L T)
        (fun b c => (if b then 1 else L) * Real.exp (rate * c)) = pessimistValue rate L T :=
  dictation_loss_eq rate L T

-- The headline: tails below `K = √(2 ln(1/ε) W)` or heads at expected cost at most `K`.
example (T : VoteTree (Fin 2)) (hT : T.PricesNonneg) (hW : 0 < T.sqPriceDepth) :
    (∃ β : List (Fin 2) → Purchase (Fin 2), attackExpect T β
        (fun b c => if b = true ∨ Real.sqrt (2 * Real.log (1 / (1 / 100)) * T.sqPriceDepth) ≤ c
          then 1 else 0) ≤ 1 / 100) ∨
      (∃ β : List (Fin 2) → Purchase (Fin 2),
        attackExpect T β (fun b _ => if b then 0 else 1) ≤ 1 / 100 ∧
          attackExpect T β (fun _ c => c) ≤
            Real.sqrt (2 * Real.log (1 / (1 / 100)) * T.sqPriceDepth)) :=
  forcing_at_l2_price T hT (by norm_num) (by norm_num) hW
