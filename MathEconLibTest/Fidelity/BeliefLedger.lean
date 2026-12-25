/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibTest.Fidelity.BeliefSourceSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fidelity ledger for the belief-state theorems

Each definition beneath the belief-state theorems (`beliefValue_eq_massValue`,
`policyValue_le_beliefValue`, `isGreatest_beliefValue`, `beliefValue_ofObserved`,
`compress_beliefValue_le`, `mergeLoss_eq_zero_iff`) is checked against the frozen source
tests of `BeliefSourceSpec`, following the Golden Library verification method (Anthropic
and David Jordan, December 2026): the library definition meets the tests, a planted wrong
definition of the same type fails them, and a nondegenerate witness exercises the
definition on the two-state test model.

One finding about the frozen tests themselves is recorded as a theorem: the hidden state of
the test model never moves, so the `witness` clause of `SignalSpec` passes a signal law read
off the current state (`currentSignal_passes_witness`); the `formula` clause catches it on a
model whose state flips.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.BeliefState.Fidelity

open MathEconLib.Probability NNReal

/-! ### Computing on the test model -/

theorem coin_apply (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Bool) :
    coin p h0 h1 x = if x then p else 1 - p := rfl

theorem half_apply (x : Bool) : half x = 1 / 2 := by
  cases x <;> norm_num [half, coin_apply]

theorem testM_menu : testM.menu = Finset.univ := rfl

theorem testM_reward (x a : Bool) :
    testM.reward x a = if a then (if x then 1 else -1) else 0 := rfl

theorem testM_row (x a : Bool) : testM.row x a = FinDist.pure x := rfl

theorem testM_signal (a x' y : Bool) :
    testM.signal a x' y = if y then (if x' then 3 / 4 else 1 / 4) else
      1 - (if x' then 3 / 4 else 1 / 4) := rfl

/-- A maximum over both Boolean actions. -/
theorem sup'_bool (f : Bool → ℝ) (H : (Finset.univ : Finset Bool).Nonempty) :
    Finset.univ.sup' H f = max (f true) (f false) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ true))
      (Finset.le_sup' f (Finset.mem_univ false)))
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem finMixture_coe {β : Type*} [Fintype β] (w : FinDist β) (k : β → FinDist Bool)
    (x : Bool) : FinDist.finMixture w k x = ∑ s, w s * k s x := rfl

/-- A maximum over the menu of any model offering both actions. -/
theorem sup'_full {Z : Type*} [Fintype Z] (P : Model X Act Z) (hP : P.menu = Finset.univ)
    (f : Bool → ℝ) : P.menu.sup' P.available f = max (f true) (f false) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_)
    (max_le (Finset.le_sup' f (hP ▸ Finset.mem_univ true))
      (Finset.le_sup' f (hP ▸ Finset.mem_univ false)))
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- The signal probability is the library's signal law. -/
theorem srcSignal_eq (P : M) (b : FinDist X) (a : Act) (y : Y) :
    srcSignal P b a y = (P.signalLaw b a).pmf y := by
  simp only [srcSignal, srcJoint, srcPredict, Model.signalLaw, Model.predict,
    FinDist.finMixture_pmf]

/-- Two laws that satisfy Bayes' rule at a positive signal agree. -/
theorem bayes_unique (P : M) (b : FinDist X) (a : Act) (y : Y) (q r : FinDist X)
    (hpos : 0 < srcSignal P b a y)
    (hq : ∀ x', q.pmf x' * srcSignal P b a y = srcJoint P b a y x')
    (hr : ∀ x', r.pmf x' * srcSignal P b a y = srcJoint P b a y x') : q = r :=
  FinDist.ext _ _ fun x' ↦ mul_right_cancel₀ hpos.ne' ((hq x').trans (hr x').symm)

/-! ### The library definitions meet the source tests -/

theorem predict_meets_source : PredictSpec fun P b a ↦ P.predict b a :=
  ⟨fun P b a x' ↦ by simp only [Model.predict, FinDist.finMixture_pmf, srcPredict]⟩

theorem posterior_bayes (P : M) (b : FinDist X) (a : Act) (y : Y) (x' : X) :
    (P.posterior b a y).pmf x' * srcSignal P b a y = srcJoint P b a y x' := by
  have h := FinDist.garblingPosterior_mass (P.predict b a) (P.signal a) x' y
  rw [srcSignal_eq, mul_comm]
  simpa only [Model.posterior, Model.signalLaw, srcJoint, srcPredict, Model.predict,
    FinDist.finMixture_pmf] using h

theorem signalLaw_test (a y : Bool) : (testM.signalLaw half a).pmf y = 1 / 2 := by
  simp only [Model.signalLaw, Model.predict, FinDist.finMixture_pmf]
  cases y <;> norm_num [Fintype.sum_bool, half_apply, testM_row, testM_signal]

theorem signalLaw_meets_source : SignalSpec fun P b a ↦ P.signalLaw b a :=
  ⟨fun P b a y ↦ (srcSignal_eq P b a y).symm, signalLaw_test⟩

theorem srcSignal_test (a y : Bool) : srcSignal testM half a y = 1 / 2 := by
  rw [srcSignal_eq, signalLaw_test]

theorem posterior_meets_source : PosteriorSpec fun P b a y ↦ P.posterior b a y := by
  refine ⟨fun P b a y x' _ ↦ posterior_bayes P b a y x', fun a ↦ ?_⟩
  have h := posterior_bayes testM half a true true
  rw [srcSignal_test] at h
  have hj : srcJoint testM half a true true = 3 / 8 := by
    norm_num [srcJoint, srcPredict, Fintype.sum_bool, half_apply, testM_row, testM_signal]
  linarith

theorem sup'_testM (f : Bool → ℝ) (H : testM.menu.Nonempty) :
    testM.menu.sup' H f = max (f true) (f false) := sup'_bool f H

theorem beliefValue_succ_source (P : M) (β : ℝ≥0) (n : ℕ) (b : FinDist X)
    (q : Act → Y → FinDist X)
    (hq : ∀ a y x', 0 < srcSignal P b a y →
      (q a y).pmf x' * srcSignal P b a y = srcJoint P b a y x') :
    P.beliefValue β (n + 1) b = P.menu.sup' P.available fun a ↦
      (∑ x, b.pmf x * P.reward x a) +
        (β : ℝ) * ∑ y, srcSignal P b a y * P.beliefValue β n (q a y) := by
  rw [Model.beliefValue_succ]
  refine Finset.sup'_congr _ rfl fun a _ ↦ ?_
  simp only [Model.beliefQ, FinDist.expect_eq_sum, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [srcSignal_eq]
  rcases ((P.signalLaw b a).nonneg y).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [bayes_unique P b a y (q a y) (P.posterior b a y) (by rwa [srcSignal_eq])
      (fun x' ↦ hq a y x' (by rwa [srcSignal_eq])) (posterior_bayes P b a y)]

theorem beliefValue_test : testM.beliefValue 1 2 half = 1 / 4 := by
  rw [Model.beliefValue_eq_massValue]
  simp only [Model.massValue_succ, Model.massQ, Model.massValue_zero, sup'_testM,
    Model.joint, Fintype.sum_bool, testM_row, testM_reward, testM_signal, FinDist.pmf_eq_coe,
    FinDist.pure_apply, half_apply]
  norm_num

theorem beliefValue_meets_source : BeliefValueSpec fun P β n b ↦ P.beliefValue β n b :=
  ⟨fun _ _ _ ↦ rfl, beliefValue_succ_source, beliefValue_test⟩

theorem feasible_meets_source : FeasibleSpec fun P σ ↦ P.Feasible σ :=
  ⟨fun _ _ ↦ Iff.rfl⟩

theorem policyValue_meets_source :
    PolicyValueSpec fun P β σ n h x ↦ P.policyValue β σ n h x :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

theorem ofObserved_meets_source :
    OfObservedSpec fun N menu h ↦ Model.ofObserved N menu h :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

theorem compress_meets_source : CompressSpec fun P κ ↦ P.compress κ :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun P κ a x' z ↦ by
    simp only [Model.compress, FinDist.finMixture_pmf]⟩

theorem actOrPass_meets_source : ActOrPassSpec actOrPass :=
  ⟨fun _ _ ↦ rfl⟩

theorem mergeLoss_meets_source : MergeLossSpec mergeLoss :=
  ⟨fun f u v ↦ by simp only [mergeLoss, actOrPass, Pi.add_apply]⟩

/-! ### Planted wrong definitions fail the source tests -/

/-- A model whose hidden state flips every period. -/
noncomputable def flipM : M := { testM with row := fun x _ ↦ FinDist.pure (!x) }

/-- A model whose menu offers only `false`. -/
noncomputable def menuM : M :=
  { testM with menu := {false}, available := Finset.singleton_nonempty false }

/-- Planted: predict with the current belief, forgetting the transition. -/
noncomputable def currentPredict (_P : M) (b : FinDist X) (_a : Act) : FinDist X := b

theorem currentPredict_caught : ¬ PredictSpec currentPredict := fun h ↦ by
  have := h.formula flipM (FinDist.pure true) true true
  norm_num [currentPredict, srcPredict, flipM, Fintype.sum_bool] at this

/-- Planted: read the signal off the current state instead of the next one. -/
noncomputable def currentSignal (P : M) (b : FinDist X) (a : Act) : FinDist Y :=
  FinDist.finMixture b (P.signal a)

theorem currentSignal_caught : ¬ SignalSpec currentSignal := fun h ↦ by
  have := h.formula flipM (FinDist.pure true) true true
  norm_num [currentSignal, srcSignal, srcJoint, srcPredict, flipM, Fintype.sum_bool,
    testM_signal, finMixture_coe] at this

/-- Finding: the hidden state of the test model never moves, so the `witness` clause of
`SignalSpec` cannot tell the next-state signal from the current-state one; only the
`formula` clause catches the planted definition (on the flipping model). -/
theorem currentSignal_passes_witness (a y : Bool) : (currentSignal testM half a).pmf y = 1 / 2 := by
  cases y <;> norm_num [currentSignal, Fintype.sum_bool, half_apply, testM_signal, finMixture_coe]

/-- Planted: keep the predicted law and ignore the signal. -/
noncomputable def priorPosterior (P : M) (b : FinDist X) (a : Act) (_y : Y) : FinDist X :=
  P.predict b a

theorem priorPosterior_caught : ¬ PosteriorSpec priorPosterior := fun h ↦ by
  have := h.witness true
  norm_num [priorPosterior, Model.predict, Fintype.sum_bool, half_apply, testM_row,
    finMixture_coe] at this

/-- Planted: the myopic value, which drops the continuation. -/
noncomputable def myopicValue (P : M) (_β : ℝ≥0) (n : ℕ) (b : FinDist X) : ℝ :=
  if n = 0 then 0 else P.menu.sup' P.available fun a ↦ ∑ x, b.pmf x * P.reward x a

theorem myopicValue_caught : ¬ BeliefValueSpec myopicValue := fun h ↦ by
  have := h.witness
  simp only [myopicValue, sup'_testM, Fintype.sum_bool, testM_reward, FinDist.pmf_eq_coe,
    half_apply] at this
  norm_num at this

/-- Planted: every policy is feasible. -/
def anyFeasible (_P : M) (_σ : List (Act × Y) → FinDist Act) : Prop := True

theorem anyFeasible_caught : ¬ FeasibleSpec anyFeasible := fun h ↦ by
  have := ((h.formula menuM fun _ ↦ FinDist.pure true).1 trivial) [] true (by decide)
  norm_num at this

/-- Planted: the myopic policy value. -/
noncomputable def myopicPolicyValue (P : M) (_β : ℝ≥0) (σ : List (Act × Y) → FinDist Act)
    (n : ℕ) (h : List (Act × Y)) (x : X) : ℝ :=
  if n = 0 then 0 else ∑ a, (σ h).pmf a * P.reward x a

theorem myopicPolicyValue_caught : ¬ PolicyValueSpec myopicPolicyValue := fun h ↦ by
  have := h.succ testM 1 (fun _ ↦ FinDist.pure true) 1 [] true
  simp only [myopicPolicyValue, Fintype.sum_bool, testM_reward, testM_row, testM_signal,
    FinDist.pmf_eq_coe, FinDist.pure_apply] at this
  norm_num at this

/-- Planted: the observed state is hidden behind a constant signal. -/
noncomputable def blindObserved (N : StochasticBellman.Model Bool Act) (menu : Finset Act)
    (h : menu.Nonempty) : M where
  menu := menu
  available := h
  reward := N.reward
  row := N.row
  signal := fun _ _ ↦ FinDist.pure true

/-- A perfectly observed test problem whose state flips every period. -/
noncomputable def flipN : StochasticBellman.Model Bool Act where
  menu := fun _ ↦ Finset.univ
  available := fun _ ↦ Finset.univ_nonempty
  reward := testM.reward
  row := fun x _ ↦ FinDist.pure (!x)

theorem blindObserved_caught : ¬ OfObservedSpec blindObserved := fun h ↦ by
  have := congrArg (fun d : FinDist Bool ↦ d.pmf true)
    (h.signal flipN Finset.univ Finset.univ_nonempty true false)
  norm_num [blindObserved] at this

/-- Planted: compression that forgets the garbling. -/
noncomputable def ignoreGarbling (P : M) (_κ : Act → Y → FinDist Bool) : Model X Act Bool :=
  P

theorem ignoreGarbling_caught : ¬ CompressSpec ignoreGarbling := fun h ↦ by
  have := h.signal testM (fun _ _ ↦ FinDist.pure true) true true false
  norm_num [ignoreGarbling, Fintype.sum_bool, testM_signal] at this

/-- Planted: always act. -/
def alwaysAct (f u : X → ℝ) : ℝ := ∑ x, u x * f x

theorem alwaysAct_caught : ¬ ActOrPassSpec alwaysAct := fun h ↦ by
  have := h.formula (fun _ ↦ -1) (fun _ ↦ 1)
  norm_num [alwaysAct, Fintype.sum_bool] at this

/-- Planted: merging never loses value. -/
def zeroLoss (_f _u _v : X → ℝ) : ℝ := 0

/-- The test payoff and two pure cells. -/
def payoff (x : X) : ℝ := if x then 1 else -1

def cellTrue (x : X) : ℝ := if x then 1 else 0

def cellFalse (x : X) : ℝ := if x then 0 else 1

theorem zeroLoss_caught : ¬ MergeLossSpec zeroLoss := fun h ↦ by
  have := h.formula payoff cellTrue cellFalse
  norm_num [zeroLoss, payoff, cellTrue, cellFalse, Fintype.sum_bool] at this

/-! ### Witnesses -/

theorem feasible_witness :
    menuM.Feasible (fun _ ↦ FinDist.pure false) ∧
      ¬ menuM.Feasible (fun _ ↦ FinDist.pure true) := by
  refine ⟨fun h a ha ↦ ?_, fun hf ↦ ?_⟩
  · have : a ≠ false := fun e ↦ ha (by simp [menuM, e])
    simp [Ne.symm this]
  · have := hf [] true (by decide)
    norm_num at this

theorem policyValue_witness :
    testM.policyValue 1 (fun _ ↦ FinDist.pure true) 2 [] true = 2 := by
  simp only [Model.policyValue, Fintype.sum_bool, testM_reward, testM_row, testM_signal,
    FinDist.pmf_eq_coe, FinDist.pure_apply]
  norm_num

/-- With a perfectly observed flipping state, the signal after `true` is surely `false`. -/
theorem ofObserved_witness (a : Act) :
    ((Model.ofObserved flipN Finset.univ Finset.univ_nonempty).signalLaw
      (FinDist.pure true) a).pmf false = 1 := by
  simp only [Model.signalLaw, Model.predict, Model.ofObserved, flipN, FinDist.finMixture_pmf]
  norm_num [Fintype.sum_bool]

/-- A constant garbling destroys the value of information: `1/4` falls to `0`. -/
theorem compress_witness :
    (testM.compress fun _ _ ↦ FinDist.pure true).beliefValue 1 2 half = 0 := by
  rw [Model.beliefValue_eq_massValue, Model.massValue_succ, sup'_full _ rfl]
  simp only [Model.massQ, Model.massValue_succ, sup'_testM, Model.massValue_zero,
    Model.joint, Model.compress, Fintype.sum_bool, testM_row, testM_reward, testM_signal,
    FinDist.pmf_eq_coe, finMixture_coe, FinDist.pure_apply, half_apply]
  norm_num

theorem actOrPass_witness : actOrPass payoff cellTrue = 1 := by
  norm_num [actOrPass, payoff, cellTrue, Fintype.sum_bool]

/-- Merging the two fully revealing cells loses `1`. -/
theorem mergeLoss_witness : mergeLoss payoff cellTrue cellFalse = 1 := by
  norm_num [mergeLoss, actOrPass, payoff, cellTrue, cellFalse, Fintype.sum_bool]

/-! ### Summary -/

theorem belief_definitions_meet_sources :
    PredictSpec (fun P b a ↦ P.predict b a) ∧ SignalSpec (fun P b a ↦ P.signalLaw b a) ∧
      PosteriorSpec (fun P b a y ↦ P.posterior b a y) ∧
      BeliefValueSpec (fun P β n b ↦ P.beliefValue β n b) ∧
      FeasibleSpec (fun P σ ↦ P.Feasible σ) ∧
      PolicyValueSpec (fun P β σ n h x ↦ P.policyValue β σ n h x) ∧
      OfObservedSpec (fun N menu h ↦ Model.ofObserved N menu h) ∧
      CompressSpec (fun P κ ↦ P.compress κ) ∧ ActOrPassSpec actOrPass ∧
      MergeLossSpec mergeLoss :=
  ⟨predict_meets_source, signalLaw_meets_source, posterior_meets_source,
    beliefValue_meets_source, feasible_meets_source, policyValue_meets_source,
    ofObserved_meets_source, compress_meets_source, actOrPass_meets_source,
    mergeLoss_meets_source⟩

theorem belief_planted_definitions_caught :
    ¬ PredictSpec currentPredict ∧ ¬ SignalSpec currentSignal ∧
      ¬ PosteriorSpec priorPosterior ∧ ¬ BeliefValueSpec myopicValue ∧
      ¬ FeasibleSpec anyFeasible ∧ ¬ PolicyValueSpec myopicPolicyValue ∧
      ¬ OfObservedSpec blindObserved ∧ ¬ CompressSpec ignoreGarbling ∧
      ¬ ActOrPassSpec alwaysAct ∧ ¬ MergeLossSpec zeroLoss :=
  ⟨currentPredict_caught, currentSignal_caught, priorPosterior_caught, myopicValue_caught,
    anyFeasible_caught, myopicPolicyValue_caught, blindObserved_caught,
    ignoreGarbling_caught, alwaysAct_caught, zeroLoss_caught⟩

end MathEconLib.DynamicProgramming.BeliefState.Fidelity

end
