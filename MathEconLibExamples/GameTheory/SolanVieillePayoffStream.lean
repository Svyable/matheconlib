/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs
public import MathEconLibExamples.GameTheory.SolanVieillePhase3

/-!
# Solan–Vieille quitting benchmark as a payoff-stream client

First worked client of the all-profiles payoff-stream interface
(`MathEconLib.GameTheory.Stochastic.Payoffs`): the period-2 behavioral
profile of the Solan–Vieille four-player quitting benchmark, using the
benchmark data of `MathEconLibExamples.GameTheory.SolanVieillePhase3`
(fork #161: `State = Bool`, alive actions `Bool`, absorbed actions `Unit`,
witness quit probabilities, `survival_phase = 9/16`).

The game here is a *survival-reward client* of the benchmark witness, not
the full Solan–Vieille payoff table: any quit absorbs the game, the
all-continue action stays alive, the absorbed state is a self-loop, and the
stage payoff is `1` exactly for the all-continue joint action at the alive
state (the same for every player). Under the period-2 profile the stream
from the alive state is `9/16` at time `0` and `81/256` at time `1` (two
survived phases), for every player. Boundary controls: at the absorbed
state every stream entry is `0`, and a history of length `1` flips the
phase — player 0's continue probability changes from `3/4` to `1` while the
joint all-continue probability stays `9/16`.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.SolanVieillePayoffStream

open MathEconLibExamples.GameTheory.SolanVieillePhase3

/-- State-dependent actions of the benchmark: binary alive, singleton
absorbed. -/
abbrev Act (s : Bool) (_ : Fin 4) : Type := if s then Unit else Bool

instance : ∀ s i, Fintype (Act s i) := fun s i ↦ by
  cases s
  · exact Bool.fintype
  · exact Unit.fintype

instance : ∀ s i, DecidableEq (Act s i) := fun s i ↦ by
  cases s
  · exact Bool.decEq
  · exact inferInstanceAs (DecidableEq Unit)

/-- The benchmark witness quit probability, cast to `ℝ`. -/
noncomputable def quitProb (i : Fin 4) (h : Stochastic.History Act) (s : Bool) : ℝ :=
  (witness i h s : ℝ)

/-- Witness quit probabilities lie in `[0, 1]`. -/
lemma quitProb_mem (i : Fin 4) (h : Stochastic.History Act) :
    (0 : ℝ) ≤ quitProb i h false ∧ quitProb i h false ≤ 1 := by
  have hq : (0 : ℚ) ≤ witness i h false ∧ witness i h false ≤ 1 := by
    by_cases hp : h.length % 2 = 0 <;>
      by_cases hi : i = 0 ∨ i = 2 <;>
      by_cases hj : i = 1 ∨ i = 3 <;>
      simp [witness, hp, hi, hj] <;> norm_num
  simp only [quitProb]
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

/-- The witness quit probability as a mixture weight. -/
noncomputable def quitWeight (i : Fin 4) (h : Stochastic.History Act) : unitInterval :=
  ⟨quitProb i h false, quitProb_mem i h⟩

@[simp] lemma quitWeight_coe (i : Fin 4) (h : Stochastic.History Act) :
    (quitWeight i h : ℝ) = quitProb i h false :=
  rfl

/-- The period-2 behavioral profile in the payoff-stream interface: at the
alive state, player `i` quits with the witness probability
`witness i h false` (continue `= true` with the complementary probability);
at the absorbed state the action is trivial. -/
noncomputable def period2 : Stochastic.Profile Act := fun i h s ↦
  match s with
  | true => FinDist.pure ()
  | false => FinDist.mixture (quitWeight i h)
      (FinDist.pure false) (FinDist.pure true)

/-- The survival-reward game: any quit absorbs, all-continue stays alive,
the absorbed state is a self-loop; stage payoff `1` exactly for
all-continue at the alive state, for every player. -/
noncomputable def survivalGame : Stochastic.Game Act where
  transition := fun s ↦ match s with
    | true => fun _ ↦ FinDist.pure true
    | false => fun a ↦
        if (∀ i, a i = true) then FinDist.pure false else FinDist.pure true
  stageGame := fun s ↦ match s with
    | true => { payoff := fun _ _ ↦ 0 }
    | false => { payoff := fun _ a ↦ if (∀ i, a i = true) then 1 else 0 }

/-- The all-continue joint action at the alive state. -/
def allContinue : Stochastic.JointAction Act false := fun _ ↦ true

/-- The probability of continuing under the period-2 profile is the
complement of the witness quit probability. -/
lemma period2_pmf_true (i : Fin 4) (h : Stochastic.History Act) :
    (period2 i h false).pmf true = 1 - quitProb i h false := by
  have hper : period2 i h false =
      FinDist.mixture (quitWeight i h) (FinDist.pure false) (FinDist.pure true) :=
    rfl
  rw [hper, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf,
    quitWeight_coe, if_neg (show ¬ (false = true) by decide), if_pos rfl]
  ring

/-- In either phase, the joint all-continue probability is `9/16`: the two
phases swap which pair of players continues surely, and
`(3/4) * 1 * (3/4) * 1 = 1 * (3/4) * 1 * (3/4) = 9/16`. -/
lemma allContinueProb (h : Stochastic.History Act) :
    (Stochastic.jointLaw Act period2 h false).pmf allContinue = 9 / 16 := by
  have hprod : (Stochastic.jointLaw Act period2 h false).pmf allContinue =
      ∏ i : Fin 4, (period2 i h false).pmf true := rfl
  rw [hprod]
  rw [Fin.prod_univ_four]
  by_cases hp : h.length % 2 = 0
  · have h0 : quitProb 0 h false = 1 / 4 := by
      norm_num [quitProb, witness, hp]
    have h1 : quitProb 1 h false = 0 := by
      have hn : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) := by decide
      norm_num [quitProb, witness, hp, hn]
    have h2 : quitProb 2 h false = 1 / 4 := by
      have hy : (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 2 := Or.inr rfl
      norm_num [quitProb, witness, hp, hy]
    have h3 : quitProb 3 h false = 0 := by
      have hn : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) := by decide
      norm_num [quitProb, witness, hp, hn]
    rw [period2_pmf_true, period2_pmf_true, period2_pmf_true, period2_pmf_true,
      h0, h1, h2, h3]
    norm_num
  · have hp1 : h.length % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one h.length
      omega
    have h0 : quitProb 0 h false = 0 := by
      have hn : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) := by decide
      norm_num [quitProb, witness, hp, hp1, hn]
    have h1 : quitProb 1 h false = 1 / 4 := by
      have hy : (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3 := Or.inl rfl
      norm_num [quitProb, witness, hp, hp1, hy]
    have h2 : quitProb 2 h false = 0 := by
      have hn : ¬ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3) := by decide
      norm_num [quitProb, witness, hp, hp1, hn]
    have h3 : quitProb 3 h false = 1 / 4 := by
      have hy : (3 : Fin 4) = 1 ∨ (3 : Fin 4) = 3 := Or.inr rfl
      norm_num [quitProb, witness, hp, hp1, hy]
    rw [period2_pmf_true, period2_pmf_true, period2_pmf_true, period2_pmf_true,
      h0, h1, h2, h3]
    norm_num

/-- Expectation of a multiple of the all-continue indicator is the
all-continue probability times the multiple. -/
private lemma expect_allContinue (d : FinDist (Stochastic.JointAction Act false))
    (c : ℝ) :
    d.expect (fun a ↦ if (∀ i, a i = true) then c else 0) =
      d.pmf allContinue * c := by
  rw [FinDist.expect_eq_sum]
  rw [Finset.sum_eq_single allContinue]
  · show d.pmf allContinue • (if (∀ i, allContinue i = true) then c else 0) =
      d.pmf allContinue * c
    have hall : (∀ i, allContinue i = true) := fun i ↦ rfl
    rw [if_pos hall, smul_eq_mul]
  · intro a _ ha
    have hna : ¬ (∀ i, a i = true) := by
      intro hall
      exact ha (funext hall)
    simp [hna]
  · simp

/-- Time `0` from the alive state: every player's stream is the one-phase
survival probability `9/16`. -/
theorem stream_zero_alive (i : Fin 4) :
    survivalGame.stream false period2 i 0 = 9 / 16 := by
  rw [Stochastic.Game.stream_zero]
  have hpay : (survivalGame.stageGame false).payoff i =
      (fun a ↦ if (∀ i, a i = true) then (1 : ℝ) else 0) := rfl
  rw [hpay, expect_allContinue, allContinueProb]
  norm_num

/-- Time `1` from the alive state: two survived phases, `(9/16)^2 =
81/256`, for every player. -/
theorem stream_one_alive (i : Fin 4) :
    survivalGame.stream false period2 i 1 = 81 / 256 := by
  have hsucc : survivalGame.stream false period2 i 1 =
      (Stochastic.jointLaw Act period2 [] false).expect fun a ↦
        (survivalGame.transition false a).expect fun s' ↦
          survivalGame.stream s'
            (Stochastic.Profile.after Act period2 [] false a) i 0 :=
    survivalGame.stream_succ false period2 i 0
  rw [hsucc]
  have hinner : ∀ a : Stochastic.JointAction Act false,
      (survivalGame.transition false a).expect (fun s' ↦
        survivalGame.stream s'
          (Stochastic.Profile.after Act period2 [] false a) i 0) =
        if (∀ i, a i = true) then 9 / 16 else 0 := by
    intro a
    by_cases hall : ∀ i, a i = true
    · have htr : survivalGame.transition false a = FinDist.pure false := by
        simp [survivalGame, hall]
      rw [htr, FinDist.expect_pure]
      have hcont : survivalGame.stream false
            (Stochastic.Profile.after Act period2 [] false a) i 0 =
          (Stochastic.jointLaw Act period2 [⟨false, a⟩] false).expect
            (fun a' ↦ if (∀ i, a' i = true) then (1 : ℝ) else 0) := by
        rw [Stochastic.Game.stream_zero]
        congr 1
      rw [hcont, expect_allContinue, allContinueProb]
      simp [hall]
    · have htr : survivalGame.transition false a = FinDist.pure true := by
        simp [survivalGame, hall]
      rw [htr, FinDist.expect_pure]
      have habs : survivalGame.stream true
            (Stochastic.Profile.after Act period2 [] false a) i 0 = 0 := by
        rw [Stochastic.Game.stream_zero]
        have hpay : (survivalGame.stageGame true).payoff i =
            (fun _ ↦ (0 : ℝ)) := rfl
        rw [hpay]
        exact FinDist.expect_const _ _
      rw [habs]
      simp [hall]
  rw [funext hinner, expect_allContinue, allContinueProb]
  norm_num

/-- Boundary control: at the absorbed state every stream entry is `0`,
for every profile. -/
theorem stream_absorbed (t : ℕ) (σ : Stochastic.Profile Act) (i : Fin 4) :
    survivalGame.stream true σ i t = 0 := by
  induction t generalizing σ with
  | zero =>
      rw [Stochastic.Game.stream_zero]
      have hpay : (survivalGame.stageGame true).payoff i =
          (fun _ ↦ (0 : ℝ)) := rfl
      rw [hpay]
      exact FinDist.expect_const _ _
  | succ t ih =>
      rw [survivalGame.stream_succ]
      have hinner : ∀ a : Stochastic.JointAction Act true,
          (survivalGame.transition true a).expect (fun s' ↦
            survivalGame.stream s'
              (Stochastic.Profile.after Act σ [] true a) i t) = 0 := by
        intro a
        have htr : survivalGame.transition true a = FinDist.pure true := rfl
        rw [htr, FinDist.expect_pure]
        exact ih _
      rw [funext hinner]
      exact FinDist.expect_const _ _

/-- Falsifier: a history of length `1` uses the other phase. Player 0's
continue probability is `3/4` at the empty history and `1` after one
completed stage, while the joint all-continue probability is `9/16` at
both histories. -/
theorem phase_flip :
    (period2 0 [] false).pmf true = 3 / 4 ∧
      (period2 0 [⟨false, allContinue⟩] false).pmf true = 1 ∧
      (Stochastic.jointLaw Act period2 [⟨false, allContinue⟩] false).pmf
        allContinue = 9 / 16 := by
  refine ⟨?_, ?_, allContinueProb _⟩
  · rw [period2_pmf_true]
    have h0 : quitProb 0 ([] : Stochastic.History Act) false = 1 / 4 := by
      norm_num [quitProb, witness]
    rw [h0]
    norm_num
  · rw [period2_pmf_true]
    have h0 : quitProb 0 [⟨false, allContinue⟩] false = 0 := by
      have hn : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) := by decide
      have hp1 : ([⟨false, allContinue⟩] : Stochastic.History Act).length % 2 = 1 :=
        rfl
      norm_num [quitProb, witness, hp1, hn]
    rw [h0]
    norm_num

end MathEconLibExamples.GameTheory.SolanVieillePayoffStream
