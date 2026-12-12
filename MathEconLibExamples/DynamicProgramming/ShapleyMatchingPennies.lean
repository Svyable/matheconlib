/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Shapley
public import MathEconLibExamples.GameTheory.MatchingPenniesMinimax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Two-state matching pennies: continuation values move the game value

Static matching pennies has minimax value `0`
(`MathEconLibExamples.GameTheory.MatchingPennies.matchingPennies_minimax_value`). Embed it in
a two-state discounted stochastic game with discount factor `1 / 2`:

* state `1` is absorbing with stage reward `1`, so its value is `1 + (1 / 2) * 2 = 2`;
* state `0` plays matching pennies for `±1`, moving to state `1` on a match and staying in
  state `0` on a mismatch.

At the candidate value `![2 / 3, 2]` the stage payoff matrix in state `0` is
`[[2, -2 / 3], [-2 / 3, 2]]` (a match pays `1 + (1 / 2) * 2`, a mismatch pays
`-1 + (1 / 2) * (2 / 3)`), whose uniform row and column both average to `2 / 3`. The saddle
inequalities therefore pin the Shapley operator at `![2 / 3, 2]`, and uniqueness of the fixed
point identifies it as the game value. The next-state values `2 / 3` and `2` — not the static
value `0` — are what the stage game prices.

The stage payoff is affine in the matching-pennies payoff, so uniform play is a saddle point
at every continuation value and the Shapley operator has the closed form
`shapley_apply`: `(v 0 + v 1) / 4` in state `0`, `1 + v 1 / 2` in state `1`. The residual
certificate is then checkable by arithmetic alone: `approximateValue = ![3 / 5, 19 / 10]` has
residual at most `1 / 20`, hence lies within `1 / 10` of the exact value, and value iteration
from zero has error at most `2 * (1 / 2) ^ n`. These certificates integrate the standalone
two-state example of fork PR #21 into the general operator, which supersedes it: both use this
file path and namespace, so only one of the two PRs should merge.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies

open MathEconLib.DynamicProgramming MathEconLib.Probability NNReal

/-- Two-state matching pennies: state `1` absorbs with reward `1`; state `0` pays `±1` for
matching pennies and moves to state `1` exactly on a match. -/
def game : FiniteShapleyGame (Fin 2) (Fin 2) (Fin 2) where
  reward s x y := if s = 1 then 1 else if x = y then 1 else -1
  transition s x y := if s = 1 then 1 else if x = y then 1 else 0

/-- Discount factor one half. -/
def discount : ℝ≥0 := 1 / 2

theorem discount_lt_one : discount < 1 := by
  norm_num [discount]

/-- The candidate value: `2 / 3` in the matching-pennies state, `2` in the absorbing state. -/
def candidateValue : Fin 2 → ℝ := ![2 / 3, 2]

/-- Uniform play by player 0 earns the closed-form stage value against every mixed action
of player 1, at every continuation value: the stage payoff is affine in the
matching-pennies payoff, whose uniform row average is constant. -/
theorem expectedStagePayoff_uniform_left (v : Fin 2 → ℝ) (s : Fin 2)
    (q : FinDist (Fin 2)) :
    game.expectedStagePayoff discount v s FinDist.uniform q =
      if s = 1 then 1 + v 1 / 2 else (v 0 + v 1) / 4 := by
  have hq : q 0 + q 1 = 1 := q.sum_pmf_two
  fin_cases s <;>
    simp only [game, discount, FiniteShapleyGame.expectedStagePayoff,
      FiniteShapleyGame.stagePayoff, Fin.sum_univ_two, FinDist.uniform_apply,
      Fintype.card_fin, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      Fin.zero_eta,
      Fin.isValue, zero_ne_one, one_ne_zero, Fin.mk_one, reduceIte] <;>
    first
      | linear_combination ((v 0 + v 1) / 4) * hq
      | linear_combination (1 + v 1 / 2) * hq

/-- Uniform play by player 1 holds player 0 to the closed-form stage value against every
mixed action of player 0, at every continuation value. -/
theorem expectedStagePayoff_uniform_right (v : Fin 2 → ℝ) (s : Fin 2)
    (p : FinDist (Fin 2)) :
    game.expectedStagePayoff discount v s p FinDist.uniform =
      if s = 1 then 1 + v 1 / 2 else (v 0 + v 1) / 4 := by
  have hp : p 0 + p 1 = 1 := p.sum_pmf_two
  fin_cases s <;>
    simp only [game, discount, FiniteShapleyGame.expectedStagePayoff,
      FiniteShapleyGame.stagePayoff, Fin.sum_univ_two, FinDist.uniform_apply,
      Fintype.card_fin, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      Fin.zero_eta,
      Fin.isValue, zero_ne_one, one_ne_zero, Fin.mk_one, reduceIte] <;>
    first
      | linear_combination ((v 0 + v 1) / 4) * hp
      | linear_combination (1 + v 1 / 2) * hp

/-- **Closed form of the Shapley operator** for this game, by the saddle inequalities:
uniform play sandwiches each coordinate between the two uniform averages. -/
theorem shapley_apply (v : Fin 2 → ℝ) (s : Fin 2) :
    game.shapley discount v s =
      if s = 1 then 1 + v 1 / 2 else (v 0 + v 1) / 4 := by
  apply le_antisymm
  · calc game.shapley discount v s
        ≤ game.expectedStagePayoff discount v s
            (game.stageSaddle discount v s 0) FinDist.uniform :=
          game.shapley_le_expectedStagePayoff discount v s FinDist.uniform
      _ = if s = 1 then 1 + v 1 / 2 else (v 0 + v 1) / 4 :=
          expectedStagePayoff_uniform_right v s _
  · calc (if s = 1 then 1 + v 1 / 2 else (v 0 + v 1) / 4)
        = game.expectedStagePayoff discount v s FinDist.uniform
            (game.stageSaddle discount v s 1) :=
          (expectedStagePayoff_uniform_left v s _).symm
      _ ≤ game.shapley discount v s :=
          game.expectedStagePayoff_le_shapley discount v s FinDist.uniform

theorem shapley_apply_zero (v : Fin 2 → ℝ) :
    game.shapley discount v 0 = (v 0 + v 1) / 4 := by
  rw [shapley_apply]
  norm_num

theorem shapley_apply_one (v : Fin 2 → ℝ) :
    game.shapley discount v 1 = 1 + v 1 / 2 := by
  rw [shapley_apply]
  norm_num

/-- The candidate value is a fixed point of the Shapley operator. -/
theorem shapley_candidateValue :
    game.shapley discount candidateValue = candidateValue := by
  funext s
  fin_cases s <;> simp [shapley_apply, candidateValue] <;> norm_num

/-- **The game value is `![2 / 3, 2]`**, by uniqueness of the Shapley fixed point. -/
theorem gameValue_eq :
    game.gameValue discount discount_lt_one = ![2 / 3, 2] :=
  (game.eq_gameValue discount discount_lt_one shapley_candidateValue).symm

/-- The stochastic game's value in state `0` is `2 / 3`, where static matching pennies has
minimax value `0`: the continuation values, not the stage reward alone, set the price. -/
theorem gameValue_zero_ne_static :
    game.gameValue discount discount_lt_one 0 = 2 / 3 ∧
      (⨆ σ : Fin 2 → FinDist (Fin 2), ⨅ τ : FinDist (Fin 2),
        MathEconLibExamples.GameTheory.MatchingPennies.matchingPennies.finiteExpectedPayoff
          MathEconLibExamples.GameTheory.MatchingPennies.p0
          (Function.update σ MathEconLibExamples.GameTheory.MatchingPennies.p1 τ)) = 0 := by
  refine ⟨by rw [gameValue_eq]; simp, ?_⟩
  exact MathEconLibExamples.GameTheory.MatchingPennies.matchingPennies_minimax_value.1

/-- A concrete approximate value, certified by arithmetic alone. -/
def approximateValue : Fin 2 → ℝ := ![3 / 5, 19 / 10]

/-- The residual of `approximateValue` is at most `1 / 20` in sup norm: the state-`0`
residual is `1 / 40` and the state-`1` residual is `1 / 20`. -/
theorem norm_approximateValue_residual_le :
    ‖approximateValue - game.shapley discount approximateValue‖ ≤ 1 / 20 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro s
  fin_cases s <;> simp [approximateValue, shapley_apply] <;> norm_num

/-- Hence `approximateValue` is within `1 / 10` of the exact game value in sup norm, by
the residual certificate `FiniteShapleyGame.norm_sub_gameValue_le` at `β = 1 / 2`:
verifying the residual arithmetic above certifies the approximation. -/
theorem norm_approximateValue_sub_gameValue_le :
    ‖approximateValue - game.gameValue discount discount_lt_one‖ ≤ 1 / 10 := by
  have h := game.norm_sub_gameValue_le discount discount_lt_one approximateValue
  have hβ : (1 : ℝ) - (discount : ℝ) = 1 / 2 := by
    simp only [discount, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  rw [hβ] at h
  linarith [norm_approximateValue_residual_le]

/-- Value iteration from zero has error at most `2 * (1 / 2) ^ n`. -/
theorem norm_iterate_zero_sub_gameValue_le (n : ℕ) :
    ‖(game.shapley discount)^[n] 0 - game.gameValue discount discount_lt_one‖ ≤
      2 * (1 / 2 : ℝ) ^ n := by
  have h := game.norm_iterate_sub_gameValue_le discount discount_lt_one 0 n
  have hβ : (discount : ℝ) = 1 / 2 := by simp [discount]
  rw [hβ] at h
  have hres : ‖(0 : Fin 2 → ℝ) - game.shapley discount 0‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    fin_cases s <;> simp [shapley_apply]
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  refine h.trans ?_
  calc ‖(0 : Fin 2 → ℝ) - game.shapley discount 0‖ * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)
      ≤ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) :=
        by gcongr
    _ = 2 * (1 / 2 : ℝ) ^ n := by ring

end MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies
