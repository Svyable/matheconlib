/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Shapley
public import MathEconLibExamples.GameTheory.MatchingPenniesMinimax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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
-/

@[expose] public section

namespace MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies

open MathEconLib.DynamicProgramming MathEconLib.Probability NNReal

/-- Two-state matching pennies: state `1` absorbs with reward `1`; state `0` pays `±1` for
matching pennies and moves to state `1` exactly on a match. -/
def game : FiniteShapleyGame (Fin 2) (Fin 2) (Fin 2) where
  reward s x y := if s = 1 then 1 else if x = y then 1 else -1
  transition s x y := if s = 1 then 1 else if x = y then 1 else 0

/-- Discount factor one half. -/
def discount : ℝ≥0 := ⟨1 / 2, by norm_num⟩

theorem discount_lt_one : discount < 1 := by
  rw [discount]
  norm_num

/-- The candidate value: `2 / 3` in the matching-pennies state, `2` in the absorbing state. -/
def candidateValue : Fin 2 → ℝ := ![2 / 3, 2]

/-- Uniform play by player 0 earns the candidate value against every mixed action of
player 1, in both states. -/
theorem expectedStagePayoff_uniform_left (s : Fin 2) (q : FinDist (Fin 2)) :
    game.expectedStagePayoff discount candidateValue s FinDist.uniform q =
      candidateValue s := by
  have hq : q 0 + q 1 = 1 := q.sum_pmf_two
  fin_cases s <;>
    simp [game, discount, candidateValue, FiniteShapleyGame.expectedStagePayoff,
      FiniteShapleyGame.stagePayoff, Fin.sum_univ_two] <;>
    linarith

/-- Uniform play by player 1 holds player 0 to the candidate value against every mixed
action of player 0, in both states. -/
theorem expectedStagePayoff_uniform_right (s : Fin 2) (p : FinDist (Fin 2)) :
    game.expectedStagePayoff discount candidateValue s p FinDist.uniform =
      candidateValue s := by
  have hp : p 0 + p 1 = 1 := p.sum_pmf_two
  fin_cases s <;>
    simp [game, discount, candidateValue, FiniteShapleyGame.expectedStagePayoff,
      FiniteShapleyGame.stagePayoff, Fin.sum_univ_two] <;>
    linarith

/-- The candidate value is a fixed point of the Shapley operator: the saddle inequalities
sandwich each coordinate between the two uniform averages. -/
theorem shapley_candidateValue :
    game.shapley discount candidateValue = candidateValue := by
  funext s
  apply le_antisymm
  · calc game.shapley discount candidateValue s
        ≤ game.expectedStagePayoff discount candidateValue s
            (game.stageSaddle discount candidateValue s 0) FinDist.uniform :=
          game.shapley_le_expectedStagePayoff discount candidateValue s FinDist.uniform
      _ = candidateValue s := expectedStagePayoff_uniform_right s _
  · calc candidateValue s
        = game.expectedStagePayoff discount candidateValue s FinDist.uniform
            (game.stageSaddle discount candidateValue s 1) :=
          (expectedStagePayoff_uniform_left s _).symm
      _ ≤ game.shapley discount candidateValue s :=
          game.expectedStagePayoff_le_shapley discount candidateValue s FinDist.uniform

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

end MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies
