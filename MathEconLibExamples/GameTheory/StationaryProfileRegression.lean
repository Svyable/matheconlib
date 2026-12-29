/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.GameTheory.StationaryProfileBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# State-dependent history regression

State zero has only one action per player, state one has two.
The transition is absorbing; a different recorded history does not change
the stationary policy. This also tests a one-shot certificate against
every current mixed action at discount one half.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory Stochastic
open MathEconLib.Examples.GameTheory.StationaryProfileBridge

namespace MathEconLib.Examples.GameTheory.StationaryProfileRegression

/-- Genuinely different action types at the two states. -/
abbrev Actions (s : Fin 2) (_ : Fin 2) := Fin (s.val + 1)

/-- Highest available action at the current state. -/
def chooseAction (s : Fin 2) (_ : Fin 2) : Fin (s.val + 1) :=
  ⟨s.val, Nat.lt_succ_self _⟩

/-- Each state uses its own action type and its maximizer. -/
def policy (s : Fin 2) (i : Fin 2) : FinDist (Actions s i) :=
  FinDist.pure (chooseAction s i)

/-- Two absorbing states, payoff equal to the chosen action index. -/
def game : Game Actions where
  transition s _ := FinDist.pure s
  stageGame s := ⟨fun i a ↦ (a i).val⟩

/-- A different history (one completed stage). At state one it is unreachable
from state zero in the absorbing game, but is still a well-typed history. -/
def history : History Actions := [⟨0, chooseAction 0⟩]

/-- Candidate continuation at discount one half. -/
def continuation (s : Fin 2) : ℝ := 2 * s.val

/-- The policy respects both action type cardinalities. -/
theorem different_cardinalities :
    Fintype.card (Actions 0 0) = 1 ∧ Fintype.card (Actions 1 0) = 2 := by
  decide

/-- Both histories yield the same state-dependent law. -/
theorem different_histories (s : Fin 2) :
    jointLaw (stationaryProfile policy) [] s =
      jointLaw (stationaryProfile policy) history s := by
  rw [jointLaw_stationary, jointLaw_stationary]

/-- The actual stage at state one is one even at an unreachable history. -/
theorem stage_at_one :
    game.stage (stationaryProfile policy) 0 0 history 1 = 1 := by
  rw [Game.stage, jointLaw_stationary]
  change (FinDist.productD (fun i ↦ FinDist.pure (chooseAction 1 i))).expect _ = _
  rw [FinDist.productD_pure, FinDist.expect_pure]
  norm_num [game, chooseAction]

/-- The hypothetical example also checks the actual statewise stage recursion. -/
theorem next_stage_at_one :
    game.stage (stationaryProfile policy) 0 1 [] 1 = 1 := by
  rw [stage_stationary_succ]
  change (StrategicGame.mixedTransitionRow game.transition policy 1).expect _ = _
  rw [StrategicGame.mixedTransitionRow]
  change (FinDist.finMixture
    (FinDist.productD (fun i ↦ FinDist.pure (chooseAction 1 i))) _).expect _ = _
  rw [FinDist.productD_pure, FinDist.finMixture_pure_left]
  change (FinDist.pure (1 : Fin 2)).expect _ = _
  rw [FinDist.expect_pure]
  rw [stage_stationary_history game policy 0 0 [] history 1]
  exact stage_at_one

/-- Every current mixed action has immediate reward plus half the continuation
at most the candidate continuation. Finite expectation monotonicity supplies
the bound, regardless of the remaining player's law. -/
theorem statewise_certificate (i : Fin 2) (s : Fin 2) (μ : FinDist (Actions s i)) :
    (FinDist.productD (Function.update (policy s) i μ)).expect
      (fun a ↦ (game.stageGame s).payoff i a +
        (1 / 2 : ℝ) * (game.transition s a).expect continuation)
      ≤ continuation s + 0 := by
  calc
    _ ≤ (FinDist.productD (Function.update (policy s) i μ)).expect
      (fun _ ↦ continuation s + 0) := by
      apply FinDist.expect_mono
      intro a
      have hn : (a i).val ≤ s.val := Nat.le_of_lt_succ (a i).isLt
      have hr : ((a i).val : ℝ) ≤ s.val := by exact_mod_cast hn
      change (a i).val + (1 / 2 : ℝ) * (FinDist.pure s).expect continuation ≤ _
      rw [FinDist.expect_pure]
      unfold continuation
      linarith
    _ = _ := FinDist.expect_const _ _

/-- The checked certificate covers a current move from every behavioral replacement
at every history, with zero permitted one-shot improvement. -/
theorem local_deviation (i : Fin 2) (ρ : Strategy Actions i) (h : History Actions) (s : Fin 2) :
    (jointLaw (Function.update (stationaryProfile policy) i ρ) h s).expect
      (fun a ↦ (game.stageGame s).payoff i a +
        (1 / 2 : ℝ) * (game.transition s a).expect continuation)
      ≤ continuation s + 0 :=
  oneShot_le game policy i (1 / 2) 0 continuation (statewise_certificate i) ρ h s

end MathEconLib.Examples.GameTheory.StationaryProfileRegression
