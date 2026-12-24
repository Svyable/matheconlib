/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Florian Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Payoff streams for finite stochastic games with state-dependent actions

One all-profiles payoff-stream interface for finite stochastic games whose
action sets depend on the state: a `Game` (transition law and stage game at
every state), the expected stage-payoff stream of an arbitrary behavioral
profile, its Cesàro average and its normalized discounted evaluation, and the
one-step recursions (`stream_succ`, `discounted_step`) that every profile
satisfies. Stationary profiles specialize to the familiar step recursion
(`discounted_stationary`, `discounted_stationary_divided`).

## Design and provenance

This is the state-dependent companion proposed in MathEconLib issue #991
(Bo Cowgill's design): the existing state-independent `StochasticGame` in
`Stochastic/Basic.lean` is deliberately untouched. The need is downstream
adoption, not another parallel definition:

* Schiffner's #991 comment (UG1) notes that the law of the next state under a
  mixed profile appears in 43 files of his uniform-equilibrium library, so
  the general mixed transition row "will be used a lot"; he compiled the
  proposed definitions against his whole library.
* Schiffner's #991 comment supplying `stream_succ` / `discounted_step` for
  every profile, with a compiled proof, explicitly offered for use: the two
  recursions here, and their proofs, are adapted from that comment, with
  credit to Florian Schiffner.
* Hardie's #991 comment confirms these definitions fit the Solan–Vieille
  benchmark (the period-2 profile is `h.length % 2`); see the worked client
  in `MathEconLibExamples.GameTheory.SolanVieillePayoffStream`.
* The stationary foundation is Sven Benson's #491/#578 stationary stochastic
  game work; the stationary step shape proved here is the one
  `StationaryEvaluation.eq_value_of_step_eq` consumes.

## Non-claims

No uniform-equilibrium theorem is stated or proved here. The identification
of `discounted_stationary_divided` with the #578/#1023 stationary evaluation
is the Phase 3 follow-up, once the uniform-equilibrium signatures settle
upstream; this module does not import that stack.

## Main definitions

* `Stochastic.JointAction`, `Stochastic.Game`, `Stochastic.History`,
  `Stochastic.Strategy`, `Stochastic.Profile`, `Stochastic.jointLaw`.
* `Stochastic.Game.stage`, `Stochastic.Game.stream`, `Stochastic.average`,
  `Stochastic.discounted`.
* `Stochastic.Profile.after`, `Stochastic.stationary`.

## Main statements

* `Stochastic.deviation_iff`: the Schiffner-requested UG2 characterization
  of unilateral deviations.
* `Stochastic.Game.stage_after`, `Stochastic.Game.stream_succ`: the one-step
  stream recursion for every profile.
* `Stochastic.Game.stage_bound`: a uniform bound on every stage payoff.
* `Stochastic.Game.hasSum_discounted`: the discounted series sums.
* `Stochastic.Game.discounted_step`: the one-step discounted recursion for
  every profile.
* `Stochastic.Game.discounted_stationary`,
  `Stochastic.Game.discounted_stationary_divided`: the stationary step
  recursion and its divided (`step V = V`) form.

## Tags

stochastic games, payoff streams, discounted evaluation, behavioral strategies
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- Joint action at state `s`: one action per player, from the
state-dependent action sets. -/
abbrev JointAction (A : S → I → Type*) (s : S) := ∀ i, A s i

/-- A finite stochastic game with state-dependent actions: a transition law
and a finite strategic stage game at every state. -/
structure Game (A : S → I → Type*) [∀ s i, Fintype (A s i)] where
  /-- Transition law on the next state, per state and joint action. -/
  transition : ∀ s, JointAction A s → FinDist S
  /-- Stage game played at each state. -/
  stageGame : ∀ s, StrategicGame I (A s) ℝ

/-- Public history: completed state/joint-action pairs, most recent first. -/
abbrev History (A : S → I → Type*) := List (Σ s, JointAction A s)

/-- A behavioral strategy: a distribution over actions given the public
history and the current state. -/
abbrev Strategy (A : S → I → Type*) [∀ s i, Fintype (A s i)] (i : I) := History A → (s : S) → FinDist (A s i)

/-- A profile of behavioral strategies, one per player. -/
abbrev Profile (A : S → I → Type*) [∀ s i, Fintype (A s i)] := ∀ i, Strategy A i

/-- The independent joint law of a profile at a history and state. This is
the general mixed transition row of Schiffner's UG1 feedback. -/
noncomputable def jointLaw (A : S → I → Type*) [∀ s i, Fintype (A s i)] (σ : Profile A) (h : History A) (s : S) : FinDist (JointAction A s) :=
  FinDist.productD fun i ↦ σ i h s

omit [Fintype I] [Fintype S] in
/-- UG2 (Schiffner, #991): a profile differs from `σ` in at most player
`i`'s coordinate exactly when it is a unilateral deviation of `σ` at `i`. -/
theorem deviation_iff {σ τ : Profile A} {i : I} :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ, τ = Function.update σ i ρ := by
  constructor
  · intro h
    refine ⟨τ i, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact h j hj
  · rintro ⟨ρ, rfl⟩
    intro j hj
    rw [Function.update_of_ne hj]

/-- Continuation of a profile after a first stage: `σ.after h s a` plays, at
each later history `h'`, what `σ` plays at `h'` followed by the completed
first stage `⟨s, a⟩` and the earlier history `h`. -/
def Profile.after (A : S → I → Type*) [∀ s i, Fintype (A s i)] (σ : Profile A) (h : History A) (s : S) (a : JointAction A s) :
    Profile A :=
  fun i h' s' ↦ σ i (h' ++ ⟨s, a⟩ :: h) s'

/-- A stationary profile: at state `s` every player uses the mixed action
`x s`, ignoring history. -/
def stationary (A : S → I → Type*) [∀ s i, Fintype (A s i)] (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) : Profile A :=
  fun i _ s ↦ x s i

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- A stationary profile is its own continuation after any first stage. -/
@[simp] theorem stationary_after (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : History A) (s : S) (a : JointAction A s) :
    Profile.after A (stationary A x) h s a = stationary A x :=
  rfl

/-- Expectation respects pointwise equality of the integrand. -/
private lemma expect_congr {α : Type*} [Fintype α] (d : FinDist α)
    {f g : α → ℝ} (h : ∀ a, f a = g a) : d.expect f = d.expect g := by
  simp only [FinDist.expect_eq_sum, h]

/-- Scalar multiplication factors out of a finite expectation. -/
private lemma expect_mul {α : Type*} [Fintype α] (d : FinDist α) (c : ℝ)
    (f : α → ℝ) : d.expect (fun a ↦ c * f a) = c * d.expect f := by
  have h := FinDist.expect_smul d c f
  rwa [show (c • f) = (fun a ↦ c * f a) from
    funext fun a ↦ by rw [Pi.smul_apply, smul_eq_mul], smul_eq_mul] at h

/-- A finite expectation of convergent series converges to the expectation
of the sums: finite sums and series commute. -/
private lemma hasSum_expect {α : Type*} [Fintype α] (d : FinDist α)
    (g : α → ℕ → ℝ) (hg : ∀ a, Summable (g a)) :
    HasSum (fun t ↦ d.expect (fun a ↦ g a t))
      (d.expect (fun a ↦ ∑' t, g a t)) := by
  have h := hasSum_sum (s := Finset.univ)
    (f := fun a t ↦ d.pmf a • g a t)
    (a := fun a ↦ d.pmf a • ∑' t, g a t)
    (fun a _ ↦ (hg a).hasSum.const_smul (d.pmf a))
  simpa only [FinDist.expect_eq_sum, Finset.sum_apply] using h

/-- A finite expectation of summable sequences is summable. -/
private lemma summable_expect {α : Type*} [Fintype α] (d : FinDist α)
    (g : α → ℕ → ℝ) (hg : ∀ a, Summable (g a)) :
    Summable (fun t ↦ d.expect (fun a ↦ g a t)) :=
  (hasSum_expect d g hg).summable

namespace Game

variable (G : Game A)

/-- Expected payoff `t` stages ahead, starting from history `h` at state
`s` under profile `σ`: the stage-`t` stage-game payoff, averaged over the
independent joint law and the transition law at every intervening stage. -/
noncomputable def stage (G : Game A) :
    ℕ → History A → S → Profile A → I → ℝ
  | 0, h, s, σ, i => (jointLaw A σ h s).expect fun a ↦ (G.stageGame s).payoff i a
  | t + 1, h, s, σ, i =>
      (jointLaw A σ h s).expect fun a ↦
        (G.transition s a).expect fun s' ↦ G.stage t (⟨s, a⟩ :: h) s' σ i

/-- The payoff stream of a profile from state `s` with empty history. -/
noncomputable def stream (s : S) (σ : Profile A) (i : I) : ℕ → ℝ :=
  fun t ↦ G.stage t [] s σ i

/-- Stage `0` is the expected stage-game payoff under the joint law. -/
@[simp] lemma stage_zero (h : History A) (s : S) (σ : Profile A) (i : I) :
    G.stage 0 h s σ i =
      (jointLaw A σ h s).expect fun a ↦ (G.stageGame s).payoff i a :=
  rfl

/-- One stage unfolds to the expected continuation stage. -/
lemma stage_succ (t : ℕ) (h : History A) (s : S) (σ : Profile A) (i : I) :
    G.stage (t + 1) h s σ i =
      (jointLaw A σ h s).expect fun a ↦
        (G.transition s a).expect fun s' ↦ G.stage t (⟨s, a⟩ :: h) s' σ i :=
  rfl

/-- The stream at time `0` is the expected stage-game payoff. -/
@[simp] lemma stream_zero (s : S) (σ : Profile A) (i : I) :
    G.stream s σ i 0 =
      (jointLaw A σ [] s).expect fun a ↦ (G.stageGame s).payoff i a :=
  rfl

/-- Playing a continuation profile from history `h'` is the same as playing
the original profile from `h'` followed by the completed first stage. -/
theorem stage_after (σ : Profile A) (h : History A) (s₀ : S) (a : JointAction A s₀) :
    ∀ (t : ℕ) (h' : History A) (s : S) (i : I),
      G.stage t h' s (Profile.after A σ h s₀ a) i =
        G.stage t (h' ++ ⟨s₀, a⟩ :: h) s σ i := by
  intro t
  induction t with
  | zero => intro h' s i; rfl
  | succ t ih =>
      intro h' s i
      rw [G.stage_succ, G.stage_succ]
      refine expect_congr _ fun a ↦ ?_
      refine expect_congr _ fun s' ↦ ?_
      rw [ih]
      rfl

/-- The one-step stream recursion, for every profile (Schiffner, #991):
tomorrow's stream is today's joint law and transition law applied to the
continuation profiles' streams. -/
theorem stream_succ (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    G.stream s σ i (t + 1) =
      (jointLaw A σ [] s).expect fun a ↦
        (G.transition s a).expect fun s' ↦
          G.stream s' (Profile.after A σ [] s a) i t := by
  rw [stream, G.stage_succ]
  refine expect_congr _ fun a ↦ ?_
  refine expect_congr _ fun s' ↦ ?_
  rw [stream, G.stage_after σ [] s a t [] s' i]
  rfl

/-- Absolute expectation is at most the expectation of absolute values. -/
private lemma abs_expect_le {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ) :
    |d.expect f| ≤ d.expect (fun a ↦ |f a|) := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg (d.nonneg a)]

/-- A uniform bound on all stage payoffs: `B = ∑ s i a, |payoff|` bounds
every stage of every stream, at every history, state, profile and player. -/
theorem stage_bound :
    ∃ B : ℝ, ∀ (t : ℕ) (h : History A) (s : S) (σ : Profile A) (i : I),
      |G.stage t h s σ i| ≤ B := by
  refine ⟨∑ s, ∑ i, ∑ a : JointAction A s, |(G.stageGame s).payoff i a|, ?_⟩
  intro t
  induction t with
  | zero =>
      intro h s σ i
      rw [G.stage_zero]
      refine le_trans (abs_expect_le _ _) ?_
      refine le_trans (FinDist.expect_mono _ _ _ fun a ↦ ?_)
        (FinDist.expect_const _ _).le
      calc |(G.stageGame s).payoff i a|
          ≤ ∑ a' : JointAction A s, |(G.stageGame s).payoff i a'| :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun a' : JointAction A s ↦ |(G.stageGame s).payoff i a'|)
              (fun a' _ ↦ abs_nonneg _) (Finset.mem_univ a)
        _ ≤ ∑ i', ∑ a' : JointAction A s, |(G.stageGame s).payoff i' a'| :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun i' ↦ ∑ a' : JointAction A s,
                |(G.stageGame s).payoff i' a'|)
              (fun i' _ ↦ Finset.sum_nonneg fun a' _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
        _ ≤ ∑ s', ∑ i', ∑ a' : JointAction A s',
              |(G.stageGame s').payoff i' a'| :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun s' ↦ ∑ i', ∑ a' : JointAction A s',
                |(G.stageGame s').payoff i' a'|)
              (fun s' _ ↦ Finset.sum_nonneg fun i' _ ↦
                Finset.sum_nonneg fun a' _ ↦ abs_nonneg _)
              (Finset.mem_univ s)
  | succ t ih =>
      intro h s σ i
      rw [G.stage_succ]
      refine le_trans (abs_expect_le _ _) ?_
      refine le_trans (FinDist.expect_mono _ _ _ fun a ↦ ?_)
        (FinDist.expect_const _ _).le
      refine le_trans (abs_expect_le _ _) ?_
      refine le_trans (FinDist.expect_mono _ _ _ fun s' ↦ ih _ s' σ i)
        (FinDist.expect_const _ _).le

/-- The stage bound bounds every stream entry. -/
theorem stream_le_stage_bound {B : ℝ}
    (hB : ∀ (t : ℕ) (h : History A) (s : S) (σ : Profile A) (i : I),
      |G.stage t h s σ i| ≤ B) (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    |G.stream s σ i t| ≤ B :=
  hB t [] s σ i

end Game

/-- Cesàro average of a payoff stream over the first `n` stages (`0` when
`n = 0`, by the empty-sum convention). -/
noncomputable def average (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, x t) / n

/-- Normalized discounted evaluation of a payoff stream: `l` is the
first-stage weight, `discounted x l = ∑' t, l * (1 - l)^t * x t`. -/
noncomputable def discounted (x : ℕ → ℝ) (l : ℝ) : ℝ :=
  ∑' t, l * (1 - l) ^ t * x t

namespace Game

variable (G : Game A)

/-- Expectation commutes with the discounted sum, by finiteness. -/
private lemma tsum_expect {α : Type*} [Fintype α] (d : FinDist α)
    (g : α → ℕ → ℝ) (hg : ∀ a, Summable (g a)) :
    (∑' t, d.expect (fun a ↦ g a t)) = d.expect (fun a ↦ ∑' t, g a t) :=
  (hasSum_expect d g hg).tsum_eq

/-- The discounted terms of any stream are summable for `0 < l ≤ 1`:
they are dominated by the geometric series with ratio `1 - l`. -/
theorem summable_discounted_terms {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (σ : Profile A) (i : I) :
    Summable (fun t ↦ l * (1 - l) ^ t * G.stream s σ i t) := by
  obtain ⟨B, hB⟩ := G.stage_bound
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 [] s σ i)
  have hr0 : (0 : ℝ) ≤ 1 - l := by linarith
  have hr1 : (1 : ℝ) - l < 1 := by linarith
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (B * l)) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hl0.le,
    abs_of_nonneg (pow_nonneg hr0 t)]
  calc l * (1 - l) ^ t * |G.stream s σ i t|
      ≤ l * (1 - l) ^ t * B :=
        mul_le_mul_of_nonneg_left (hB t [] s σ i)
          (mul_nonneg hl0.le (pow_nonneg hr0 t))
    _ = (B * l) * (1 - l) ^ t := by ring

/-- The discounted evaluation of a stream is the sum of its discounted
terms, for `0 < l ≤ 1`. -/
theorem hasSum_discounted {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (σ : Profile A) (i : I) :
    HasSum (fun t ↦ l * (1 - l) ^ t * G.stream s σ i t)
      (discounted (G.stream s σ i) l) :=
  (G.summable_discounted_terms hl0 hl1 s σ i).hasSum

/-- The one-step discounted recursion, for every profile (Schiffner,
#991): the discounted stream is `l` times the expected stage payoff plus
the discounted continuation, in normalized (`/ l`) form. -/
theorem discounted_step {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (s : S) (σ : Profile A) (i : I) :
    discounted (G.stream s σ i) l =
      l * (jointLaw A σ [] s).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l / l := by
  have hsum := G.summable_discounted_terms hl0 hl1 s σ i
  have hshift : ∀ t, l * (1 - l) ^ (t + 1) * G.stream s σ i (t + 1) =
      (1 - l) * (jointLaw A σ [] s).expect fun a ↦
        (G.transition s a).expect fun s' ↦
          l * (1 - l) ^ t * G.stream s' (Profile.after A σ [] s a) i t := by
    intro t
    rw [G.stream_succ]
    have step1 : l * (1 - l) ^ (t + 1) *
          (jointLaw A σ [] s).expect (fun a ↦
            (G.transition s a).expect fun s' ↦
              G.stream s' (Profile.after A σ [] s a) i t) =
        (1 - l) * ((l * (1 - l) ^ t) *
          (jointLaw A σ [] s).expect (fun a ↦
            (G.transition s a).expect fun s' ↦
              G.stream s' (Profile.after A σ [] s a) i t)) := by
      ring
    rw [step1, ← expect_mul]
    refine congrArg _ (expect_congr _ fun a ↦ ?_)
    rw [← expect_mul]
  have htail : (∑' t, l * (1 - l) ^ (t + 1) * G.stream s σ i (t + 1)) =
      (1 - l) * (jointLaw A σ [] s).expect fun a ↦
        (G.transition s a).expect fun s' ↦
          discounted (G.stream s' (Profile.after A σ [] s a) i) l := by
    have houter : ∀ a : JointAction A s,
        Summable (fun t ↦ (G.transition s a).expect fun s' ↦
          l * (1 - l) ^ t * G.stream s' (Profile.after A σ [] s a) i t) :=
      fun a ↦ summable_expect (G.transition s a)
        (fun s' t ↦ l * (1 - l) ^ t * G.stream s' (Profile.after A σ [] s a) i t)
        (fun s' ↦
          G.summable_discounted_terms hl0 hl1 s' (Profile.after A σ [] s a) i)
    rw [tsum_congr hshift, tsum_mul_left,
      tsum_expect (jointLaw A σ [] s) (fun a t ↦ (G.transition s a).expect fun s' ↦
        l * (1 - l) ^ t * G.stream s' (Profile.after A σ [] s a) i t) houter]
    refine congrArg (fun y ↦ (1 - l) * y) ?_
    refine congrArg (fun f : JointAction A s → ℝ ↦
      (jointLaw A σ [] s).expect f) (funext fun a ↦ ?_)
    rw [tsum_expect (G.transition s a) (fun s' t ↦
        l * (1 - l) ^ t * G.stream s' (Profile.after A σ [] s a) i t)
      (fun s' ↦ G.summable_discounted_terms hl0 hl1 s' (Profile.after A σ [] s a) i)]
    rfl
  have hmain : discounted (G.stream s σ i) l =
      l * G.stream s σ i 0 +
        (1 - l) * (jointLaw A σ [] s).expect fun a ↦
          (G.transition s a).expect fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l := by
    have hzero_add := hsum.tsum_eq_zero_add
    rw [discounted, hzero_add]
    have hf0 : l * (1 - l) ^ 0 * G.stream s σ i 0 = l * G.stream s σ i 0 := by
      ring
    rw [hf0, htail]
  have hE : ∀ a : JointAction A s,
      (G.transition s a).expect (fun s' ↦
          discounted (G.stream s' (Profile.after A σ [] s a) i) l / l) =
        (G.transition s a).expect (fun s' ↦
          discounted (G.stream s' (Profile.after A σ [] s a) i) l) / l := by
    intro a
    have hfun : (fun s' ↦ discounted (G.stream s' (Profile.after A σ [] s a) i) l / l) =
        (fun s' ↦ l⁻¹ * discounted (G.stream s' (Profile.after A σ [] s a) i) l) :=
      funext fun s' ↦ by rw [div_eq_inv_mul]
    rw [hfun, expect_mul, div_eq_inv_mul]
  have key : ∀ a : JointAction A s,
      l * ((G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l / l)) =
        l * (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l) := by
    intro a
    rw [hE a]
    have hl : (l : ℝ) ≠ 0 := hl0.ne'
    field_simp
  have hRHS : l * (jointLaw A σ [] s).expect (fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l / l)) =
      l * (jointLaw A σ [] s).expect (fun a ↦ (G.stageGame s).payoff i a) +
        (1 - l) * (jointLaw A σ [] s).expect (fun a ↦
          (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l)) := by
    rw [← expect_mul,
      expect_congr _ (fun a ↦ key a),
      show (fun a ↦ l * (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l)) =
        (fun a ↦ l * (G.stageGame s).payoff i a) +
          (fun a ↦ (1 - l) * (G.transition s a).expect (fun s' ↦
            discounted (G.stream s' (Profile.after A σ [] s a) i) l)) from rfl,
      FinDist.expect_add, expect_mul, expect_mul]
  rw [hmain, G.stream_zero, hRHS]

/-- The discounted step recursion for a stationary profile: the joint law
is the product of the stationary mixed actions and every continuation is
the same stationary profile. -/
theorem discounted_stationary {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (s : S) (i : I) :
    discounted (G.stream s (stationary A x) i) l =
      l * (FinDist.productD (x s)).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect fun s' ↦
            discounted (G.stream s' (stationary A x) i) l / l := by
  have h := G.discounted_step hl0 hl1 s (stationary A x) i
  simp only [stationary_after] at h
  exact h

/-- The divided stationary step form: the normalized discounted value
`V s i = discounted (stream s (stationary A x) i) l / l` satisfies
`V = step V`, the exact shape consumed by the #578/#1023 stationary
evaluation (`StationaryEvaluation.eq_value_of_step_eq`) once that stack
lands; the identification itself is the Phase 3 follow-up. -/
theorem discounted_stationary_divided {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (s : S) (i : I) :
    discounted (G.stream s (stationary A x) i) l / l =
      (FinDist.productD (x s)).expect fun a ↦
        (G.stageGame s).payoff i a + (1 - l) *
          (G.transition s a).expect fun s' ↦
            discounted (G.stream s' (stationary A x) i) l / l := by
  rw [G.discounted_stationary hl0 hl1 x s i]
  exact mul_div_cancel_left₀ _ hl0.ne'

end Game

end MathEconLib.GameTheory.Stochastic
