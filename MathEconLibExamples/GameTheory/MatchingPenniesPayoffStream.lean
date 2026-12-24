/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs
public import MathEconLibExamples.GameTheory.MatchingPennies

/-!
# Repeated matching pennies as a payoff-stream client

Second worked client of the all-profiles payoff-stream interface
(`MathEconLib.GameTheory.Stochastic.Payoffs`), structurally different from
the Solan–Vieille quitting client: a two-player zero-sum game on a single
state, built from the library's `matchingPennies` stage game.

The stationary uniform profile has stream identically `0` for both players
at every time, hence discounted value `0`. The boundary control is the pure
stationary profile (player 0 always heads, player 1 always tails), whose
time-`0` stream for player 0 is `-1`: the interface computes real payoffs,
not just zeros.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.MatchingPenniesPayoffStream

open MathEconLibExamples.GameTheory.MatchingPennies

/-- One state, two players, two actions each. -/
abbrev Act : Unit → Fin 2 → Type := fun _ _ ↦ Fin 2

/-- The one-state stochastic game whose stage game is matching pennies and
whose state never changes. -/
noncomputable def mpGame : Stochastic.Game Act where
  transition _ _ := FinDist.pure ()
  stageGame _ := matchingPennies

/-- The stationary uniform profile of matching pennies. -/
noncomputable def uniformStationary : ∀ s, StrategicGame.FiniteMixedStrategy (Act s) :=
  fun _ ↦ uniformProfile

/-- Time `0` of the uniform stream is the finite expected payoff, which is
the product of the two heads biases. -/
private lemma stream_zero_uniform (i : Fin 2) :
    mpGame.stream () (Stochastic.stationary Act uniformStationary) i 0 =
      matchingPennies.finiteExpectedPayoff i uniformProfile := by
  rw [Stochastic.Game.stream_zero, StrategicGame.finiteExpectedPayoff_eq_sum,
    FinDist.expect_eq_sum]
  rfl

/-- The uniform stationary stream is identically zero, for both players at
every time: stage `0` is the bias product `0 * 0`, and the one-step
recursion (`stream_succ`) propagates the zero through the pure transition. -/
theorem stream_uniform_zero (t : ℕ) (i : Fin 2) :
    mpGame.stream () (Stochastic.stationary Act uniformStationary) i t = 0 := by
  induction t generalizing i with
  | zero =>
      rw [stream_zero_uniform]
      have h0 : matchingPennies.finiteExpectedPayoff p0 uniformProfile = 0 := by
        rw [expectedPayoff_p0_closed]
        simp [headsBias, uniformProfile, uniformAction]
      have h1 : matchingPennies.finiteExpectedPayoff p1 uniformProfile = 0 := by
        rw [expectedPayoff_p1_closed]
        simp [headsBias, uniformProfile, uniformAction]
      fin_cases i
      · exact h0
      · exact h1
  | succ t ih =>
      rw [mpGame.stream_succ]
      have hinner : ∀ a : Stochastic.JointAction Act (),
          (mpGame.transition () a).expect (fun s' ↦
            mpGame.stream s'
              (Stochastic.Profile.after Act
                (Stochastic.stationary Act uniformStationary) [] () a) i t) = 0 := by
        intro a
        have htr : mpGame.transition () a = FinDist.pure () := rfl
        rw [htr, FinDist.expect_pure, Stochastic.stationary_after]
        exact ih i
      rw [funext hinner]
      exact FinDist.expect_const _ _

/-- The discounted uniform stream is zero for every `0 < l ≤ 1`. -/
theorem discounted_uniform_zero {l : ℝ} (i : Fin 2) :
    Stochastic.discounted
      (mpGame.stream () (Stochastic.stationary Act uniformStationary) i) l = 0 := by
  simp [Stochastic.discounted, stream_uniform_zero]

/-- The pure stationary profile: player 0 always heads, player 1 always
tails. -/
noncomputable def pureStationary : ∀ s, StrategicGame.FiniteMixedStrategy (Act s) :=
  fun _ i ↦ if i = 0 then FinDist.pure heads else FinDist.pure tails

/-- Boundary control (nonzero falsifier): against tails, always-heads loses
one unit at time `0` for player 0. -/
theorem stream_pure_zero :
    mpGame.stream () (Stochastic.stationary Act pureStationary) 0 0 = -1 := by
  rw [Stochastic.Game.stream_zero]
  have hjoint : Stochastic.jointLaw Act
        (Stochastic.stationary Act pureStationary) [] () =
      FinDist.productD (fun i ↦ FinDist.pure (if i = 0 then heads else tails)) := by
    apply FinDist.ext
    intro a
    show (∏ i, (Stochastic.stationary Act pureStationary) i [] () (a i)) =
      ∏ i, (FinDist.pure (if i = 0 then heads else tails)) (a i)
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0 <;>
      simp [hi, Stochastic.stationary, pureStationary]
  rw [hjoint, StochasticGame.productD_pure_expect]
  show matchingPennies.payoff 0 (fun i ↦ if i = 0 then heads else tails) = -1
  simp [matchingPennies, heads, tails, p0, p1]

end MathEconLibExamples.GameTheory.MatchingPenniesPayoffStream
