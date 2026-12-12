/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite discounted stochastic games and the Shapley operator

A finite two-player zero-sum stochastic game with deterministic transitions. At each state,
player 0 (the maximizer) and player 1 (the minimizer) choose actions simultaneously; player 0
receives the stage reward plus the discounted continuation value of the next state. By von
Neumann's minimax theorem (`StrategicGame.exists_saddlePoint_finiteExpectedPayoff`) the stage
game at every state has a mixed saddle point, and its saddle payoff is the Shapley operator
applied to the continuation value. This bridges the library's finite minimax theorem and the
finite-state Bellman contraction machinery of `MathEconLib.DynamicProgramming.Bellman`: the
Shapley operator is a `β`-contraction in the sup norm, so for `β < 1` it has a unique fixed
point, the game value, with a checkable residual certificate
`‖v - value‖ ≤ ‖v - T v‖ / (1 - β)` and a geometric value-iteration error bound.

Transitions here are deterministic; a stochastic kernel would only replace the continuation
value `v (transition s x y)` by its expectation under the kernel, and is left for a follow-up.
Policy verification for the infinite-horizon game is likewise outside this contribution: the
fixed point is characterized as the unique solution of Shapley's equation, with quantitative
approximation bounds.

## Main definitions

* `FiniteShapleyGame`: finite states and finite nonempty action sets for the two players,
  with a stage reward and a deterministic transition.
* `FiniteShapleyGame.stageGame`: the two-player stage game at a state, given a continuation
  value; player 1's payoff is the negative of player 0's.
* `FiniteShapleyGame.shapley`: the Shapley operator, the saddle payoff of the stage game.
* `FiniteShapleyGame.gameValue`: the unique fixed point of the Shapley operator for `β < 1`.

## Main statements

* `FiniteShapleyGame.expectedStagePayoff_le_shapley` and
  `FiniteShapleyGame.shapley_le_expectedStagePayoff`: the saddle inequalities, so the Shapley
  value at a state is player 0's security level and player 1's ceiling for the stage game
  (`FiniteShapleyGame.shapley_eq_security`).
* `FiniteShapleyGame.norm_shapley_sub_le`: the Shapley operator is `β`-Lipschitz in the sup
  norm; `FiniteShapleyGame.shapley_contractingWith` packages this as a contraction.
* `FiniteShapleyGame.shapley_gameValue` and `FiniteShapleyGame.eq_gameValue`: the game value
  is the unique fixed point.
* `FiniteShapleyGame.norm_sub_gameValue_le`: a residual certifies the distance to the value.
* `FiniteShapleyGame.norm_iterate_sub_gameValue_le`: geometric value-iteration error bound.

## References

* Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of
  Sciences 39(10), 1095–1100. <https://doi.org/10.1073/pnas.39.10.1095>
* John von Neumann (1928), *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen
  100, 295–320. <https://doi.org/10.1007/BF01448847>
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open MathEconLib.GameTheory MathEconLib.Probability NNReal
open scoped Topology

/-- A finite two-player zero-sum stochastic game with deterministic transitions. Player 0
maximizes and player 1 minimizes player 0's discounted total reward. Discount restrictions
are theorem hypotheses, not part of the raw game data. -/
structure FiniteShapleyGame (S X Y : Type*) where
  /-- Player 0's stage reward at a state under an action pair. -/
  reward : S → X → Y → ℝ
  /-- The next state after an action pair at the current state. -/
  transition : S → X → Y → S

/-- The stage action family `![X, Y]` is pointwise finite when both action sets are. -/
instance {X Y : Type*} [Fintype X] [Fintype Y] : ∀ i, Fintype (![X, Y] i) := by
  intro i
  fin_cases i
  · exact inferInstanceAs (Fintype X)
  · exact inferInstanceAs (Fintype Y)

/-- The stage action family `![X, Y]` is pointwise nonempty when both action sets are. -/
instance {X Y : Type*} [Nonempty X] [Nonempty Y] : ∀ i, Nonempty (![X, Y] i) := by
  intro i
  fin_cases i
  · exact inferInstanceAs (Nonempty X)
  · exact inferInstanceAs (Nonempty Y)

namespace FiniteShapleyGame

variable {S X Y : Type*} (G : FiniteShapleyGame S X Y)

/-- Stage reward plus discounted continuation value, player 0's stage payoff. -/
def stagePayoff (β : ℝ≥0) (v : S → ℝ) (s : S) (x : X) (y : Y) : ℝ :=
  G.reward s x y + (β : ℝ) * v (G.transition s x y)

/-- The two-player stage game at a state: player 0 chooses from `X`, player 1 from `Y`, and
player 1's payoff is the negative of player 0's stage payoff. -/
def stageGame (β : ℝ≥0) (v : S → ℝ) (s : S) :
    StrategicGame (Fin 2) ![X, Y] ℝ where
  payoff i a := if i = 0 then G.stagePayoff β v s (a 0) (a 1)
    else -G.stagePayoff β v s (a 0) (a 1)

section FiniteActions

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Player 0's expected stage payoff under independent mixed actions. -/
def expectedStagePayoff (β : ℝ≥0) (v : S → ℝ) (s : S)
    (p : FinDist X) (q : FinDist Y) : ℝ :=
  ∑ x, ∑ y, p x * q y * G.stagePayoff β v s x y

/-- The stage game's expected payoff for player 0 is the mixed-action expectation of the
stage payoff matrix. -/
theorem finiteExpectedPayoff_stageGame (β : ℝ≥0) (v : S → ℝ) (s : S)
    (σ : StrategicGame.FiniteMixedStrategy ![X, Y]) :
    (G.stageGame β v s).finiteExpectedPayoff 0 σ =
      G.expectedStagePayoff β v s (σ 0) (σ 1) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum, expectedStagePayoff]
  rw [← Equiv.sum_comp (piFinTwoEquiv ![X, Y]).symm
    (fun a : ∀ i, ![X, Y] i ↦ (∏ j, σ j (a j)) • (G.stageGame β v s).payoff 0 a),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp [stageGame, Fin.prod_univ_two, smul_eq_mul, mul_assoc]

/-- A mixed saddle point of the stage game, supplied by von Neumann's minimax theorem.
Only its payoff enters the Shapley operator; no tie-breaking policy is selected. -/
noncomputable def stageSaddle (β : ℝ≥0) (v : S → ℝ) (s : S) :
    StrategicGame.FiniteMixedStrategy ![X, Y] :=
  ((G.stageGame β v s).exists_saddlePoint_finiteExpectedPayoff).choose

theorem stageSaddle_spec (β : ℝ≥0) (v : S → ℝ) (s : S) :
    (∀ τ : FinDist X,
      (G.stageGame β v s).finiteExpectedPayoff 0
          (Function.update (G.stageSaddle β v s) 0 τ) ≤
        (G.stageGame β v s).finiteExpectedPayoff 0 (G.stageSaddle β v s)) ∧
      ∀ τ : FinDist Y,
        (G.stageGame β v s).finiteExpectedPayoff 0 (G.stageSaddle β v s) ≤
          (G.stageGame β v s).finiteExpectedPayoff 0
            (Function.update (G.stageSaddle β v s) 1 τ) :=
  ((G.stageGame β v s).exists_saddlePoint_finiteExpectedPayoff).choose_spec

/-- The Shapley operator: at each state, the saddle payoff of the stage game whose payoffs
are the stage reward plus discounted continuation value. -/
noncomputable def shapley (β : ℝ≥0) (v : S → ℝ) : S → ℝ :=
  fun s ↦ (G.stageGame β v s).finiteExpectedPayoff 0 (G.stageSaddle β v s)

theorem shapley_eq_expectedStagePayoff (β : ℝ≥0) (v : S → ℝ) (s : S) :
    G.shapley β v s =
      G.expectedStagePayoff β v s (G.stageSaddle β v s 0) (G.stageSaddle β v s 1) :=
  G.finiteExpectedPayoff_stageGame β v s _

/-- Player 0 cannot gain against the saddle action of player 1: every mixed action of
player 0 earns at most the Shapley value against it. -/
theorem expectedStagePayoff_le_shapley (β : ℝ≥0) (v : S → ℝ) (s : S) (p : FinDist X) :
    G.expectedStagePayoff β v s p (G.stageSaddle β v s 1) ≤ G.shapley β v s := by
  have h := (G.stageSaddle_spec β v s).1 p
  rw [G.finiteExpectedPayoff_stageGame, G.finiteExpectedPayoff_stageGame] at h
  simpa [shapley, Function.update_self,
    Function.update_noteq (show (0 : Fin 2) ≠ 1 by decide)] using h

/-- Player 1 cannot push player 0 below the Shapley value against the saddle action of
player 0: every mixed action of player 1 leaves player 0 at least the Shapley value. -/
theorem shapley_le_expectedStagePayoff (β : ℝ≥0) (v : S → ℝ) (s : S) (q : FinDist Y) :
    G.shapley β v s ≤ G.expectedStagePayoff β v s (G.stageSaddle β v s 0) q := by
  have h := (G.stageSaddle_spec β v s).2 q
  rw [G.finiteExpectedPayoff_stageGame, G.finiteExpectedPayoff_stageGame] at h
  simpa [shapley, Function.update_self,
    Function.update_noteq (show (1 : Fin 2) ≠ 0 by decide)] using h

/-- The Shapley value at a state is player 0's security level and player 1's ceiling for
the stage game: finite minimax, read state by state. -/
theorem shapley_eq_security (β : ℝ≥0) (v : S → ℝ) (s : S) :
    G.shapley β v s =
        ⨆ σ : StrategicGame.FiniteMixedStrategy ![X, Y], ⨅ τ : FinDist Y,
          (G.stageGame β v s).finiteExpectedPayoff 0 (Function.update σ 1 τ) ∧
      G.shapley β v s =
        ⨅ σ : StrategicGame.FiniteMixedStrategy ![X, Y], ⨆ τ : FinDist X,
          (G.stageGame β v s).finiteExpectedPayoff 0 (Function.update σ 0 τ) := by
  obtain ⟨h₀, h₁⟩ := G.stageSaddle_spec β v s
  exact ⟨((G.stageGame β v s).iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).symm,
    ((G.stageGame β v s).iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).symm⟩

section FiniteState

variable [Fintype S]

/-- One-sided Shapley comparison: cross the saddle actions of the two continuation values
and bound the expected continuation difference by `β` times the sup norm. -/
private theorem shapley_sub_le (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    G.shapley β v s - G.shapley β w s ≤ (β : ℝ) * ‖v - w‖ := by
  set p := G.stageSaddle β v s 0 with hp
  set q := G.stageSaddle β w s 1 with hq
  have h₁ : G.shapley β v s ≤ G.expectedStagePayoff β v s p q :=
    G.shapley_le_expectedStagePayoff β v s q
  have h₀ : G.expectedStagePayoff β w s p q ≤ G.shapley β w s :=
    G.expectedStagePayoff_le_shapley β w s p
  have hterm : ∀ x : X, ∀ y : Y,
      p x * q y * G.stagePayoff β v s x y - p x * q y * G.stagePayoff β w s x y ≤
        p x * q y * ((β : ℝ) * ‖v - w‖) := by
    intro x y
    have hnorm := norm_le_pi_norm (v - w) (G.transition s x y)
    change ‖v (G.transition s x y) - w (G.transition s x y)‖ ≤ ‖v - w‖ at hnorm
    rw [Real.norm_eq_abs] at hnorm
    have hdiff : v (G.transition s x y) - w (G.transition s x y) ≤ ‖v - w‖ :=
      (le_abs_self _).trans hnorm
    have heq : p x * q y * G.stagePayoff β v s x y -
          p x * q y * G.stagePayoff β w s x y =
        p x * q y * ((β : ℝ) *
          (v (G.transition s x y) - w (G.transition s x y))) := by
      simp only [stagePayoff]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdiff β.coe_nonneg)
      (mul_nonneg (p.nonneg x) (q.nonneg y))
  have hsum : G.expectedStagePayoff β v s p q - G.expectedStagePayoff β w s p q ≤
      (β : ℝ) * ‖v - w‖ := by
    have hle : ∑ x, ∑ y, (p x * q y * G.stagePayoff β v s x y -
          p x * q y * G.stagePayoff β w s x y) ≤
        ∑ x, ∑ y, p x * q y * ((β : ℝ) * ‖v - w‖) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y
    have hrhs : ∑ x, ∑ y, p x * q y * ((β : ℝ) * ‖v - w‖) = (β : ℝ) * ‖v - w‖ := by
      have hprod : (∑ x, p x) * (∑ y, q y) * ((β : ℝ) * ‖v - w‖) =
          ∑ x, ∑ y, p x * q y * ((β : ℝ) * ‖v - w‖) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      have hp1 : ∑ x, p x = 1 := p.sum_one
      have hq1 : ∑ y, q y = 1 := q.sum_one
      rw [← hprod, hp1, hq1]
      ring
    rw [hrhs] at hle
    have hlhs : ∑ x, ∑ y, (p x * q y * G.stagePayoff β v s x y -
          p x * q y * G.stagePayoff β w s x y) =
        G.expectedStagePayoff β v s p q - G.expectedStagePayoff β w s p q := by
      simp only [expectedStagePayoff, ← Finset.sum_sub_distrib]
    rwa [hlhs] at hle
  linarith

/-- Finite-state Shapley comparison in the sup norm: the operator is `β`-Lipschitz. -/
theorem norm_shapley_sub_le (β : ℝ≥0) (v w : S → ℝ) :
    ‖G.shapley β v - G.shapley β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖G.shapley β v s - G.shapley β w s‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  have hrev := G.shapley_sub_le β w v s
  rw [norm_sub_rev w v] at hrev
  exact ⟨by linarith, G.shapley_sub_le β v w s⟩

/-- The Shapley operator contracts for a nonnegative discount strictly below one. -/
theorem shapley_contractingWith (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (G.shapley β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ by
    simpa only [dist_eq_norm] using G.norm_shapley_sub_le β v w⟩

/-- The game value: the unique fixed point of the discounted Shapley operator. -/
noncomputable def gameValue (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (G.shapley β) (G.shapley_contractingWith β hβ)

/-- The game value solves Shapley's equation. -/
theorem shapley_gameValue (β : ℝ≥0) (hβ : β < 1) :
    G.shapley β (G.gameValue β hβ) = G.gameValue β hβ :=
  (G.shapley_contractingWith β hβ).fixedPoint_isFixedPt

/-- Any solution of Shapley's equation is the game value. -/
theorem eq_gameValue (β : ℝ≥0) (hβ : β < 1) {v : S → ℝ}
    (hv : G.shapley β v = v) : v = G.gameValue β hβ :=
  (G.shapley_contractingWith β hβ).fixedPoint_unique hv

/-- A Shapley residual certifies the sup-norm distance to the game value: the checkable
error bound `‖v - value‖ ≤ ‖v - T v‖ / (1 - β)`. -/
theorem norm_sub_gameValue_le (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - G.gameValue β hβ‖ ≤ ‖v - G.shapley β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, gameValue] using
    (G.shapley_contractingWith β hβ).dist_fixedPoint_le v

/-- A priori geometric error bound for value iteration, in the finite-state sup norm. -/
theorem norm_iterate_sub_gameValue_le (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (n : ℕ) :
    ‖(G.shapley β)^[n] v - G.gameValue β hβ‖ ≤
      ‖v - G.shapley β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, gameValue] using
    (G.shapley_contractingWith β hβ).apriori_dist_iterate_fixedPoint_le v n

/-- Value iteration converges to the game value from every initial value function. -/
theorem tendsto_iterate_gameValue (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (G.shapley β)^[n] v) Filter.atTop
      (nhds (G.gameValue β hβ)) :=
  (G.shapley_contractingWith β hβ).tendsto_iterate_fixedPoint v

end FiniteState
end FiniteActions
end FiniteShapleyGame
end MathEconLib.DynamicProgramming
