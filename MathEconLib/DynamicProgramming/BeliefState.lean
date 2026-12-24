/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.KullbackLeiblerGarbling
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Posterior-state Bellman recursion for finite partially observed control

A controller faces a hidden state in a finite set `X`. Each period it picks an action from a
fixed finite menu, earns a reward that depends on the hidden state, the state moves by a
finite transition law, and the controller sees a signal drawn from a finite law that depends on
the action and the new state. A policy may use the whole history of actions and signals and may
randomize.

This file proves that the optimal finite-horizon discounted value over **all** such
history-dependent behavior policies equals the posterior-state Bellman recursion
`beliefValue`, whose state is the Bayes posterior `posterior b a y`
(`FinDist.garblingPosterior`, already used for exact KL loss under garbling). A deterministic
policy that reads only the current posterior and the remaining horizon attains it.

## Method

The proof runs in joint-mass coordinates. `joint a y m` is the unnormalized mass of the next
state and signal `y` after action `a` from a mass vector `m`. The recursion `massValue` on mass
vectors has no division, is positively homogeneous and subadditive. The policy bound and its
attainment are proved for `massValue` with no Bayes step. Bayes' rule enters once, in
`joint_eq_smul_posterior`, which identifies `massValue` with `beliefValue`.

## Main statements

* `policyValue_le_beliefValue`: no history-dependent behavior policy beats the posterior-state
  recursion.
* `policyValue_posteriorPolicy`: the posterior-feedback greedy policy attains it.
* `isGreatest_beliefValue`: the recursion is the exact optimum over history-dependent policies.
* `beliefValue_ofObserved`: with a perfectly observed state the recursion at a point mass is the
  iterated stochastic Bellman operator of `StochasticBellman.Model`.
* `compress_massValue_le`: replacing the signal by any garbling of it never raises the value.
* `compress_massValue_eq`: if the original signal is itself a garbling of the compressed one
  (sufficiency in the Blackwell sense), the compressed recursion is exactly lossless for every
  prior, reward and horizon.
* `mergeLoss_eq_zero_iff`: two signal cells merge without loss for every two-action decision
  exactly when their joint masses have the same posterior (equal cross products).
* `droppedSignal_value`: a load-bearing falsifier. Dropping a perfectly informative signal
  lowers the horizon-two value from at least `1/2` to `0`.

## References

* Karl J. Åström (1965), *Optimal control of Markov processes with incomplete state
  information*, J. Math. Anal. Appl. 10, 174–205.
  <https://doi.org/10.1016/0022-247X(65)90154-X>. Belief-state reduction.
* Richard D. Smallwood and Edward J. Sondik (1973), *The optimal control of partially observable
  Markov processes over a finite horizon*, Operations Research 21, 1071–1088.
  <https://doi.org/10.1287/opre.21.5.1071>. Finite-horizon value is piecewise-linear convex.
* David Blackwell (1953), *Equivalent comparisons of experiments*, Ann. Math. Statist. 24,
  265–272. <https://doi.org/10.1214/aoms/1177729032>. Garbling and sufficiency.

## Tags

partially observed Markov decision process, belief state, Bayes' rule, sufficiency, garbling
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.BeliefState

/-- A finite partially observed decision problem. The menu cannot depend on the hidden state. -/
structure Model (X A Y : Type*) [Fintype X] [Fintype Y] where
  /-- Feasible actions. -/
  menu : Finset A
  /-- Some action is feasible. -/
  available : menu.Nonempty
  /-- One-period reward at the hidden state. -/
  reward : X → A → ℝ
  /-- Law of the next hidden state. -/
  row : X → A → FinDist X
  /-- Law of the signal given the action and the new hidden state. -/
  signal : A → X → FinDist Y

variable {X A Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

namespace Model

variable (P : Model X A Y) (β : ℝ≥0)

/-! ### Joint-mass recursion -/

/-- Unnormalized joint mass of the next state `x'` and the signal `y` after action `a`. -/
def joint (a : A) (y : Y) (m : X → ℝ) (x' : X) : ℝ :=
  (∑ x, m x * (P.row x a).pmf x') * (P.signal a x').pmf y

theorem joint_nonneg (a : A) (y : Y) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (x' : X) :
    0 ≤ P.joint a y m x' :=
  mul_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm x) ((P.row x a).nonneg x'))
    ((P.signal a x').nonneg y)

theorem joint_add (a : A) (y : Y) (m₁ m₂ : X → ℝ) :
    P.joint a y (m₁ + m₂) = P.joint a y m₁ + P.joint a y m₂ := by
  funext x'
  simp only [joint, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem joint_smul (a : A) (y : Y) (c : ℝ) (m : X → ℝ) :
    P.joint a y (c • m) = c • P.joint a y m := by
  funext x'
  simp only [joint, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Optimal value on unnormalized joint masses; no division is involved. -/
def massValue (P : Model X A Y) (β : ℝ≥0) : ℕ → (X → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, m => P.menu.sup' P.available fun a ↦
      (∑ x, m x * P.reward x a) + (β : ℝ) * ∑ y, massValue P β n (P.joint a y m)

/-- Action value in mass coordinates with `n` periods of continuation. -/
def massQ (n : ℕ) (m : X → ℝ) (a : A) : ℝ :=
  (∑ x, m x * P.reward x a) + (β : ℝ) * ∑ y, P.massValue β n (P.joint a y m)

@[simp] theorem massValue_zero (m : X → ℝ) : P.massValue β 0 m = 0 := rfl

theorem massValue_succ (n : ℕ) (m : X → ℝ) :
    P.massValue β (n + 1) m = P.menu.sup' P.available (P.massQ β n m) := rfl

theorem massQ_le_massValue (n : ℕ) (m : X → ℝ) {a : A} (ha : a ∈ P.menu) :
    P.massQ β n m a ≤ P.massValue β (n + 1) m :=
  Finset.le_sup' (P.massQ β n m) ha

private theorem sup'_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  obtain ⟨i, hi, he⟩ := Finset.exists_max_image s f hs
  have hf : s.sup' hs f = f i := le_antisymm (Finset.sup'_le _ _ he) (Finset.le_sup' f hi)
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j hj ↦ by
      rw [hf]
      exact mul_le_mul_of_nonneg_left (he j hj) hc
  · rw [hf]
    exact Finset.le_sup' (fun i ↦ c * f i) hi

/-- Positive homogeneity: scaling the mass scales the value. -/
theorem massValue_smul (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (m : X → ℝ) :
    P.massValue β n (c • m) = c * P.massValue β n m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h : ∀ a, P.massQ β n (c • m) a = c * P.massQ β n m a := by
      intro a
      simp only [massQ, joint_smul, ih, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
      ring
    rw [massValue_succ, massValue_succ, ← sup'_mul _ _ _ hc]
    exact Finset.sup'_congr P.available rfl fun a _ ↦ h a

theorem massQ_smul (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (m : X → ℝ) (a : A) :
    P.massQ β n (c • m) a = c * P.massQ β n m a := by
  simp only [massQ, joint_smul, massValue_smul P β n hc, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, mul_assoc]
  ring

@[simp] theorem massValue_zero_mass (n : ℕ) : P.massValue β n 0 = 0 := by
  have h := P.massValue_smul β n (le_refl (0 : ℝ)) 0
  rwa [zero_smul, zero_mul] at h

/-- Subadditivity: splitting a mass can only help the controller. -/
theorem massValue_add_le (n : ℕ) (m₁ m₂ : X → ℝ) :
    P.massValue β n (m₁ + m₂) ≤ P.massValue β n m₁ + P.massValue β n m₂ := by
  induction n generalizing m₁ m₂ with
  | zero => simp
  | succ n ih =>
    rw [massValue_succ]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have h₁ := P.massQ_le_massValue β n m₁ ha
    have h₂ := P.massQ_le_massValue β n m₂ ha
    have hs : ∑ y, P.massValue β n (P.joint a y (m₁ + m₂)) ≤
        ∑ y, P.massValue β n (P.joint a y m₁) + ∑ y, P.massValue β n (P.joint a y m₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ ↦ by
        rw [joint_add]
        exact ih _ _
    have hb := mul_le_mul_of_nonneg_left hs β.coe_nonneg
    rw [mul_add] at hb
    have hr : ∑ x, (m₁ + m₂) x * P.reward x a =
        ∑ x, m₁ x * P.reward x a + ∑ x, m₂ x * P.reward x a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, add_mul]
    simp only [massQ] at h₁ h₂ ⊢
    rw [hr]
    linarith only [h₁, h₂, hb]

/-- Finite nonnegative combinations: the value is sublinear on masses. -/
theorem massValue_sum_le {ι : Type*} (s : Finset ι) (n : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : ι → X → ℝ) :
    P.massValue β n (∑ i ∈ s, w i • m i) ≤ ∑ i ∈ s, w i * P.massValue β n (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h := P.massValue_add_le β n (w i • m i) (∑ j ∈ s, w j • m j)
    rw [P.massValue_smul β n (hw i)] at h
    linarith only [h, ih]

/-! ### History-dependent policies -/

/-- A behavior policy may use the whole action–signal history and randomize. -/
def Feasible [Fintype A] (σ : List (A × Y) → FinDist A) : Prop :=
  ∀ h a, a ∉ P.menu → (σ h).pmf a = 0

/-- Expected discounted reward of a policy over `n` more periods after history `h`, when the
current hidden state is `x`. The policy sees only actions and signals. -/
def policyValue [Fintype A] (P : Model X A Y) (β : ℝ≥0) (σ : List (A × Y) → FinDist A) :
    ℕ → List (A × Y) → X → ℝ
  | 0, _, _ => 0
  | n + 1, h, x => ∑ a, (σ h).pmf a * (P.reward x a + (β : ℝ) *
      ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y *
        policyValue P β σ n (h ++ [(a, y)]) x')

/-- Continuation term of `policyValue`, named for rewriting. -/
def continuation [Fintype A] (σ : List (A × Y) → FinDist A) (n : ℕ) (h : List (A × Y))
    (a : A) (x : X) : ℝ :=
  ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y *
    P.policyValue β σ n (h ++ [(a, y)]) x'

theorem mass_continuation [Fintype A] (σ : List (A × Y) → FinDist A) (n : ℕ)
    (h : List (A × Y)) (a : A) (m : X → ℝ) :
    ∑ x, m x * P.continuation β σ n h a x =
      ∑ y, ∑ x', P.joint a y m x' * P.policyValue β σ n (h ++ [(a, y)]) x' := by
  calc ∑ x, m x * P.continuation β σ n h a x
      = ∑ x, ∑ x', ∑ y, m x * (P.row x a).pmf x' * ((P.signal a x').pmf y *
          P.policyValue β σ n (h ++ [(a, y)]) x') :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [continuation, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x', ∑ y, ∑ x, m x * (P.row x a).pmf x' * ((P.signal a x').pmf y *
          P.policyValue β σ n (h ++ [(a, y)]) x') :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun x' _ ↦ Finset.sum_comm)
    _ = ∑ y, ∑ x', P.joint a y m x' * P.policyValue β σ n (h ++ [(a, y)]) x' :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x' _ ↦ by
          rw [joint, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by ring)

/-- One step of the policy value in mass coordinates. No Bayes step is needed. -/
theorem mass_policyValue_succ [Fintype A] (σ : List (A × Y) → FinDist A) (n : ℕ)
    (h : List (A × Y)) (m : X → ℝ) :
    ∑ x, m x * P.policyValue β σ (n + 1) h x =
      ∑ a, (σ h).pmf a * ((∑ x, m x * P.reward x a) + (β : ℝ) *
        ∑ y, ∑ x', P.joint a y m x' * P.policyValue β σ n (h ++ [(a, y)]) x') := by
  have e : ∀ x, m x * P.policyValue β σ (n + 1) h x =
      ∑ a, m x * ((σ h).pmf a * (P.reward x a + (β : ℝ) * P.continuation β σ n h a x)) :=
    fun x ↦ by rw [policyValue, Finset.mul_sum]; rfl
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← P.mass_continuation β σ n h a m]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ by ring)
    (Finset.sum_congr rfl fun x _ ↦ by ring)

/-- **Upper bound.** From any nonnegative mass, no feasible history-dependent behavior policy
beats the mass recursion. -/
theorem mass_policyValue_le [Fintype A] (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ)
    (n : ℕ) (h : List (A × Y)) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :
    ∑ x, m x * P.policyValue β σ n h x ≤ P.massValue β n m := by
  induction n generalizing h m with
  | zero => simp [policyValue]
  | succ n ih =>
    rw [mass_policyValue_succ]
    have hG : ∀ a, (∑ x, m x * P.reward x a) + (β : ℝ) *
        ∑ y, ∑ x', P.joint a y m x' * P.policyValue β σ n (h ++ [(a, y)]) x' ≤
          P.massQ β n m a := fun a ↦ by
      unfold massQ
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
        ih _ _ (P.joint_nonneg a y hm)) β.coe_nonneg)
    calc _ ≤ ∑ a, (σ h).pmf a * P.massValue β (n + 1) m :=
          Finset.sum_le_sum fun a _ ↦ by
            by_cases ha : a ∈ P.menu
            · exact mul_le_mul_of_nonneg_left
                ((hG a).trans (P.massQ_le_massValue β n m ha)) ((σ h).nonneg a)
            · refine le_of_eq ?_
              change (σ h).pmf a * _ = (σ h).pmf a * _
              rw [hσ h a ha, zero_mul, zero_mul]
      _ = P.massValue β (n + 1) m := by rw [← Finset.sum_mul, (σ h).sum_one, one_mul]

/-- Joint mass carried forward along a history. -/
def forward (m₀ : X → ℝ) (h : List (A × Y)) : X → ℝ :=
  h.foldl (fun m e ↦ P.joint e.1 e.2 m) m₀

theorem forward_append (m₀ : X → ℝ) (h : List (A × Y)) (a : A) (y : Y) :
    P.forward m₀ (h ++ [(a, y)]) = P.joint a y (P.forward m₀ h) := by
  simp [forward, List.foldl_append]

/-- **Attainment.** A deterministic policy that picks, after each history of length below `N`,
an action maximizing the mass action value at the forward mass attains the mass recursion. -/
theorem mass_policyValue_pick [Fintype A] [DecidableEq A] (N : ℕ) (m₀ : X → ℝ)
    (pick : List (A × Y) → A)
    (hpick : ∀ h n, h.length + (n + 1) = N →
      P.massQ β n (P.forward m₀ h) (pick h) = P.massValue β (n + 1) (P.forward m₀ h)) :
    ∀ n h, h.length + n = N →
      ∑ x, P.forward m₀ h x * P.policyValue β (fun h ↦ FinDist.pure (pick h)) n h x =
        P.massValue β n (P.forward m₀ h) := by
  intro n
  induction n with
  | zero => intro h _; simp [policyValue]
  | succ n ih =>
    intro h hl
    rw [mass_policyValue_succ, ← hpick h n hl]
    simp only [FinDist.pure_pmf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, massQ]
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy := ih (h ++ [(pick h, y)]) (by rw [List.length_append, List.length_singleton]; omega)
    rw [forward_append] at hy
    exact hy

/-- Optimal action in mass coordinates. -/
def massGreedy (n : ℕ) (m : X → ℝ) : A :=
  Classical.choose (Finset.exists_max_image P.menu (P.massQ β n m) P.available)

theorem massGreedy_mem (n : ℕ) (m : X → ℝ) : P.massGreedy β n m ∈ P.menu :=
  (Classical.choose_spec (Finset.exists_max_image P.menu (P.massQ β n m) P.available)).1

theorem massQ_massGreedy (n : ℕ) (m : X → ℝ) :
    P.massQ β n m (P.massGreedy β n m) = P.massValue β (n + 1) m := by
  have hs := Classical.choose_spec (Finset.exists_max_image P.menu (P.massQ β n m) P.available)
  exact le_antisymm (P.massQ_le_massValue β n m hs.1) (Finset.sup'_le _ _ hs.2)

/-! ### The posterior-state recursion -/

/-- Predicted law of the next hidden state. -/
def predict (b : FinDist X) (a : A) : FinDist X := FinDist.finMixture b fun x ↦ P.row x a

/-- Predicted law of the signal. -/
def signalLaw (b : FinDist X) (a : A) : FinDist Y :=
  FinDist.finMixture (P.predict b a) (P.signal a)

/-- Bayes posterior after action `a` and signal `y`. -/
def posterior (b : FinDist X) (a : A) (y : Y) : FinDist X :=
  FinDist.garblingPosterior (P.predict b a) (P.signal a) y

/-- **Bayes' rule in mass form.** The joint mass is the signal probability times the posterior,
including at null signals. -/
theorem joint_eq_smul_posterior (b : FinDist X) (a : A) (y : Y) :
    P.joint a y b.pmf = (P.signalLaw b a).pmf y • (P.posterior b a y).pmf := by
  funext x'
  have h := FinDist.garblingPosterior_mass (P.predict b a) (P.signal a) x' y
  simp only [Pi.smul_apply, smul_eq_mul]
  exact h.symm

/-- The posterior-state Bellman recursion. -/
def beliefValue (P : Model X A Y) (β : ℝ≥0) : ℕ → FinDist X → ℝ
  | 0, _ => 0
  | n + 1, b => P.menu.sup' P.available fun a ↦
      b.expect (fun x ↦ P.reward x a) +
        (β : ℝ) * ∑ y, (P.signalLaw b a).pmf y * beliefValue P β n (P.posterior b a y)

/-- Action value in posterior coordinates. -/
def beliefQ (n : ℕ) (b : FinDist X) (a : A) : ℝ :=
  b.expect (fun x ↦ P.reward x a) +
    (β : ℝ) * ∑ y, (P.signalLaw b a).pmf y * P.beliefValue β n (P.posterior b a y)

theorem beliefValue_succ (n : ℕ) (b : FinDist X) :
    P.beliefValue β (n + 1) b = P.menu.sup' P.available (P.beliefQ β n b) := rfl

/-- **Belief-state reduction (Åström).** On probability vectors the mass recursion is the
posterior-state recursion. -/
theorem beliefValue_eq_massValue (n : ℕ) (b : FinDist X) :
    P.beliefValue β n b = P.massValue β n b.pmf := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [beliefValue_succ, massValue_succ]
    refine Finset.sup'_congr P.available rfl fun a _ ↦ ?_
    simp only [beliefQ, massQ, FinDist.expect_eq_sum, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ih, joint_eq_smul_posterior, P.massValue_smul β n ((P.signalLaw b a).nonneg y)]

theorem beliefQ_eq_massQ (n : ℕ) (b : FinDist X) (a : A) :
    P.beliefQ β n b a = P.massQ β n b.pmf a := by
  simp only [beliefQ, massQ, FinDist.expect_eq_sum, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [beliefValue_eq_massValue, joint_eq_smul_posterior,
    P.massValue_smul β n ((P.signalLaw b a).nonneg y)]

/-- Posterior carried along a history by repeated Bayes updates. -/
def beliefAlong (b₀ : FinDist X) (h : List (A × Y)) : FinDist X :=
  h.foldl (fun b e ↦ P.posterior b e.1 e.2) b₀

/-- The forward mass is a nonnegative multiple of the posterior along every history. -/
theorem forward_eq_smul_beliefAlong (h : List (A × Y)) :
    ∀ (b : FinDist X) (c : ℝ), 0 ≤ c →
      ∃ d : ℝ, 0 ≤ d ∧ P.forward (c • b.pmf) h = d • (P.beliefAlong b h).pmf := by
  induction h with
  | nil => intro b c hc; exact ⟨c, hc, rfl⟩
  | cons e t ih =>
    intro b c hc
    have hstep : P.joint e.1 e.2 (c • b.pmf) =
        (c * (P.signalLaw b e.1).pmf e.2) • (P.posterior b e.1 e.2).pmf := by
      rw [joint_smul, joint_eq_smul_posterior, smul_smul]
    obtain ⟨d, hd, he⟩ := ih (P.posterior b e.1 e.2) (c * (P.signalLaw b e.1).pmf e.2)
      (mul_nonneg hc ((P.signalLaw b e.1).nonneg e.2))
    refine ⟨d, hd, ?_⟩
    have hf : P.forward (c • b.pmf) (e :: t) =
        P.forward (P.joint e.1 e.2 (c • b.pmf)) t := rfl
    have hb : P.beliefAlong b (e :: t) = P.beliefAlong (P.posterior b e.1 e.2) t := rfl
    rw [hf, hb, hstep, he]

/-- Optimal action in posterior coordinates. -/
def beliefGreedy (n : ℕ) (b : FinDist X) : A :=
  Classical.choose (Finset.exists_max_image P.menu (P.beliefQ β n b) P.available)

theorem beliefGreedy_mem (n : ℕ) (b : FinDist X) : P.beliefGreedy β n b ∈ P.menu :=
  (Classical.choose_spec (Finset.exists_max_image P.menu (P.beliefQ β n b) P.available)).1

theorem beliefQ_beliefGreedy (n : ℕ) (b : FinDist X) :
    P.beliefQ β n b (P.beliefGreedy β n b) = P.beliefValue β (n + 1) b := by
  have hs := Classical.choose_spec (Finset.exists_max_image P.menu (P.beliefQ β n b) P.available)
  exact le_antisymm (Finset.le_sup' (P.beliefQ β n b) hs.1) (Finset.sup'_le _ _ hs.2)

/-- The posterior-feedback policy for horizon `N`: it reads only the current posterior and the
number of periods left. -/
def posteriorPolicy [Fintype A] [DecidableEq A] (N : ℕ) (b₀ : FinDist X)
    (h : List (A × Y)) : FinDist A :=
  FinDist.pure (P.beliefGreedy β (N - (h.length + 1)) (P.beliefAlong b₀ h))

theorem posteriorPolicy_feasible [Fintype A] [DecidableEq A] (N : ℕ) (b₀ : FinDist X) :
    P.Feasible (P.posteriorPolicy β N b₀) := by
  intro h a ha
  refine FinDist.pure_pmf_of_ne fun he ↦ ha ?_
  rw [← he]
  exact P.beliefGreedy_mem β _ _

/-- **Upper bound in posterior form.** No feasible history-dependent behavior policy beats the
posterior-state recursion from the prior. -/
theorem policyValue_le_beliefValue [Fintype A] (σ : List (A × Y) → FinDist A)
    (hσ : P.Feasible σ) (N : ℕ) (b₀ : FinDist X) :
    b₀.expect (P.policyValue β σ N []) ≤ P.beliefValue β N b₀ := by
  rw [beliefValue_eq_massValue, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  exact P.mass_policyValue_le β σ hσ N [] b₀.pmf b₀.nonneg

/-- **Attainment in posterior form.** The posterior-feedback policy attains the recursion. -/
theorem policyValue_posteriorPolicy [Fintype A] [DecidableEq A] (N : ℕ) (b₀ : FinDist X) :
    b₀.expect (P.policyValue β (P.posteriorPolicy β N b₀) N []) = P.beliefValue β N b₀ := by
  have hpick : ∀ h n, h.length + (n + 1) = N →
      P.massQ β n (P.forward b₀.pmf h)
          (P.beliefGreedy β (N - (h.length + 1)) (P.beliefAlong b₀ h)) =
        P.massValue β (n + 1) (P.forward b₀.pmf h) := by
    intro h n hl
    have hn : N - (h.length + 1) = n := by omega
    rw [hn]
    obtain ⟨d, hd, he⟩ := P.forward_eq_smul_beliefAlong h b₀ 1 zero_le_one
    rw [one_smul] at he
    rw [he, massQ_smul P β n hd, massValue_smul P β (n + 1) hd, ← beliefQ_eq_massQ,
      beliefQ_beliefGreedy, beliefValue_eq_massValue]
  have h := P.mass_policyValue_pick β N b₀.pmf
    (fun h ↦ P.beliefGreedy β (N - (h.length + 1)) (P.beliefAlong b₀ h)) hpick N [] (by simp)
  rw [beliefValue_eq_massValue, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  exact h

/-- **Exact equivalence.** Over all feasible history-dependent behavior policies, the optimal
expected discounted value from the prior is the posterior-state recursion. -/
theorem isGreatest_beliefValue [Fintype A] (N : ℕ) (b₀ : FinDist X) :
    IsGreatest {v | ∃ σ : List (A × Y) → FinDist A, P.Feasible σ ∧
      v = b₀.expect (P.policyValue β σ N [])} (P.beliefValue β N b₀) := by
  classical
  exact ⟨⟨P.posteriorPolicy β N b₀, P.posteriorPolicy_feasible β N b₀,
      (P.policyValue_posteriorPolicy β N b₀).symm⟩,
    fun v ⟨σ, hσ, hv⟩ ↦ by rw [hv]; exact P.policyValue_le_beliefValue β σ hσ N b₀⟩

/-! ### Perfect observation recovers the stochastic Bellman operator -/

section Observed

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A perfectly observed stochastic model with a state-independent menu. -/
def ofObserved (M : StochasticBellman.Model S A) (menu : Finset A) (hmenu : menu.Nonempty) :
    Model S A S where
  menu := menu
  available := hmenu
  reward := M.reward
  row := M.row
  signal := fun _ x' ↦ FinDist.pure x'

private theorem sum_pure_mul (s : S) (f : S → ℝ) : ∑ x, (FinDist.pure s).pmf x * f x = f s := by
  have := FinDist.expect_pure s f
  rwa [FinDist.expect_eq_sum] at this

theorem joint_ofObserved (M : StochasticBellman.Model S A) (menu : Finset A)
    (hmenu : menu.Nonempty) (s : S) (a : A) (y : S) :
    (ofObserved M menu hmenu).joint a y (FinDist.pure s).pmf =
      (M.row s a).pmf y • (FinDist.pure y).pmf := by
  funext x'
  simp only [joint, ofObserved, Pi.smul_apply, smul_eq_mul]
  rw [sum_pure_mul s (fun x ↦ (M.row x a).pmf x')]
  by_cases h : x' = y
  · subst h
    rfl
  · rw [FinDist.pure_pmf_of_ne h, FinDist.pure_pmf_of_ne (Ne.symm h), mul_zero, mul_zero]

/-- **Composition with `StochasticBellman`.** With a perfectly observed state, the
posterior-state recursion at a point mass is the iterated stochastic Bellman operator. -/
theorem beliefValue_ofObserved (M : StochasticBellman.Model S A) (menu : Finset A)
    (hmenu : menu.Nonempty) (hM : ∀ s, M.menu s = menu) (β : ℝ≥0) (n : ℕ) (s : S) :
    (ofObserved M menu hmenu).beliefValue β n (FinDist.pure s) =
      (StochasticBellman.bellman M β)^[n] 0 s := by
  rw [beliefValue_eq_massValue]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [massValue_succ, Function.iterate_succ_apply', StochasticBellman.bellman]
    refine Finset.sup'_congr _ (hM s).symm fun a _ ↦ ?_
    simp only [massQ, StochasticBellman.score, FinDist.expect_eq_sum, smul_eq_mul]
    rw [sum_pure_mul s (fun x ↦ (ofObserved M menu hmenu).reward x a)]
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [joint_ofObserved, massValue_smul _ β n ((M.row s a).nonneg y), ih]

end Observed

/-! ### Compressed signals -/

/-- Replace the signal by a garbling of it. Menu, rewards and transitions are unchanged. -/
def compress (κ : A → Y → FinDist Z) : Model X A Z where
  menu := P.menu
  available := P.available
  reward := P.reward
  row := P.row
  signal := fun a x' ↦ FinDist.finMixture (P.signal a x') (κ a)

theorem joint_compress (κ : A → Y → FinDist Z) (a : A) (z : Z) (m : X → ℝ) :
    (P.compress κ).joint a z m = ∑ y, (κ a y).pmf z • P.joint a y m := by
  funext x'
  simp only [joint, compress, FinDist.finMixture_pmf, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Compression never helps.** Any garbling of the signal weakly lowers the value from every
nonnegative mass and every horizon. -/
theorem compress_massValue_le (κ : A → Y → FinDist Z) (n : ℕ) (m : X → ℝ)
    (hm : ∀ x, 0 ≤ m x) : (P.compress κ).massValue β n m ≤ P.massValue β n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [massValue_succ]
    refine Finset.sup'_le _ _ fun a ha ↦ (le_trans ?_ (P.massQ_le_massValue β n m ha))
    simp only [massQ]
    have hc : ∑ z, (P.compress κ).massValue β n ((P.compress κ).joint a z m) ≤
        ∑ y, P.massValue β n (P.joint a y m) := by
      calc ∑ z, (P.compress κ).massValue β n ((P.compress κ).joint a z m)
          ≤ ∑ z, P.massValue β n ((P.compress κ).joint a z m) :=
            Finset.sum_le_sum fun z _ ↦ ih _ ((P.compress κ).joint_nonneg a z hm)
        _ ≤ ∑ z, ∑ y, (κ a y).pmf z * P.massValue β n (P.joint a y m) :=
            Finset.sum_le_sum fun z _ ↦ by
              rw [joint_compress]
              exact P.massValue_sum_le β Finset.univ n _ (fun y ↦ (κ a y).nonneg z) _
        _ = ∑ y, P.massValue β n (P.joint a y m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_mul, (κ a y).sum_one, one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc β.coe_nonneg)

theorem compress_compress_eq (κ : A → Y → FinDist Z) (ρ : A → Z → FinDist Y)
    (hρ : ∀ a x', FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) (ρ a) =
      P.signal a x') :
    (P.compress κ).compress ρ = P := by
  cases P
  simp only [compress, Model.mk.injEq, true_and]
  funext a x'
  exact hρ a x'

/-- **Sufficiency makes compression lossless.** If the original signal is a garbling of the
compressed one, the compressed recursion equals the original for every nonnegative mass,
reward and horizon. -/
theorem compress_massValue_eq (κ : A → Y → FinDist Z) (ρ : A → Z → FinDist Y)
    (hρ : ∀ a x', FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) (ρ a) =
      P.signal a x') (n : ℕ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (P.compress κ).massValue β n m = P.massValue β n m := by
  refine le_antisymm (P.compress_massValue_le β κ n m hm) ?_
  have h := (P.compress κ).compress_massValue_le β ρ n m hm
  rwa [P.compress_compress_eq κ ρ hρ] at h

theorem compress_beliefValue_le (κ : A → Y → FinDist Z) (n : ℕ) (b : FinDist X) :
    (P.compress κ).beliefValue β n b ≤ P.beliefValue β n b := by
  rw [beliefValue_eq_massValue, beliefValue_eq_massValue]
  exact P.compress_massValue_le β κ n b.pmf b.nonneg

theorem compress_beliefValue_eq (κ : A → Y → FinDist Z) (ρ : A → Z → FinDist Y)
    (hρ : ∀ a x', FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) (ρ a) =
      P.signal a x') (n : ℕ) (b : FinDist X) :
    (P.compress κ).beliefValue β n b = P.beliefValue β n b := by
  rw [beliefValue_eq_massValue, beliefValue_eq_massValue]
  exact P.compress_massValue_eq β κ ρ hρ n b.pmf b.nonneg

end Model

/-! ### Exact merge loss for two signal cells -/

/-- Value of the two-action decision "act with payoff `f`, or pass" at a mass `u`. -/
def actOrPass (f : X → ℝ) (u : X → ℝ) : ℝ := max (∑ x, u x * f x) 0

/-- Loss from merging two signal cells with joint masses `u` and `v`. -/
def mergeLoss (f u v : X → ℝ) : ℝ := actOrPass f u + actOrPass f v - actOrPass f (u + v)

theorem mergeLoss_nonneg (f u v : X → ℝ) : 0 ≤ mergeLoss f u v := by
  unfold mergeLoss actOrPass
  have h : ∑ x, (u + v) x * f x = ∑ x, u x * f x + ∑ x, v x * f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, add_mul]
  rw [h]
  have : max (∑ x, u x * f x + ∑ x, v x * f x) 0 ≤
      max (∑ x, u x * f x) 0 + max (∑ x, v x * f x) 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith

private theorem cross_sum (u v f : X → ℝ) (hc : ∀ x x', u x * v x' = u x' * v x) :
    (∑ x, u x * f x) * ∑ x', v x' = (∑ x, v x * f x) * ∑ x', u x' := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  linear_combination f x * hc x x'

/-- **Exact merge criterion.** Two nonnegative signal cells merge without loss for every
two-action decision exactly when their joint masses have equal cross products, which is equality
of their posteriors whenever both cells have positive mass. When the criterion fails at
`x, x'`, the payoff `(u x' + v x') • 1_x − (u x + v x) • 1_{x'}` loses exactly the cross-product
gap. -/
theorem mergeLoss_eq_zero_iff (u v : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 ≤ v x) :
    (∀ f : X → ℝ, mergeLoss f u v = 0) ↔ ∀ x x', u x * v x' = u x' * v x := by
  classical
  constructor
  · intro h x x'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `u x' * v x > u x * v x'`: use the payoff with the roles of `x` and `x'` swapped.
      have hxx : x' ≠ x := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
      set f : X → ℝ := fun z ↦ (if z = x' then u x + v x else 0) -
        (if z = x then u x' + v x' else 0) with hf
      have su : ∑ z, u z * f z = u x' * v x - u x * v x' := by
        simp only [hf, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have sv : ∑ z, v z * f z = -(u x' * v x - u x * v x') := by
        simp only [hf, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have suv : ∑ z, (u + v) z * f z = 0 := by
        have : ∑ z, (u + v) z * f z = ∑ z, u z * f z + ∑ z, v z * f z := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ ↦ by rw [Pi.add_apply, add_mul]
        rw [this, su, sv]
        ring
      have h0 := h f
      unfold mergeLoss actOrPass at h0
      rw [su, sv, suv, max_eq_left (by linarith), max_eq_right (by linarith), max_self] at h0
      linarith
    · have hxx : x ≠ x' := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
      set f : X → ℝ := fun z ↦ (if z = x then u x' + v x' else 0) -
        (if z = x' then u x + v x else 0) with hf
      have su : ∑ z, u z * f z = u x * v x' - u x' * v x := by
        simp only [hf, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have sv : ∑ z, v z * f z = -(u x * v x' - u x' * v x) := by
        simp only [hf, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have suv : ∑ z, (u + v) z * f z = 0 := by
        have : ∑ z, (u + v) z * f z = ∑ z, u z * f z + ∑ z, v z * f z := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ ↦ by rw [Pi.add_apply, add_mul]
        rw [this, su, sv]
        ring
      have h0 := h f
      unfold mergeLoss actOrPass at h0
      rw [su, sv, suv, max_eq_left (by linarith), max_eq_right (by linarith), max_self] at h0
      linarith
  · intro hc f
    unfold mergeLoss actOrPass
    have hsplit : ∑ x, (u + v) x * f x = ∑ x, u x * f x + ∑ x, v x * f x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, add_mul]
    rw [hsplit]
    have hcs := cross_sum u v f hc
    set p := ∑ x, u x * f x
    set q := ∑ x, v x * f x
    have hU : 0 ≤ ∑ x, u x := Finset.sum_nonneg fun x _ ↦ hu x
    have hV : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ ↦ hv x
    -- `p` and `q` never have strictly opposite signs.
    have hsame : 0 ≤ p * q := by
      rcases eq_or_lt_of_le hU with hU0 | hU0
      · have hu0 : ∀ x, u x = 0 := fun x ↦ le_antisymm
          ((Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ x)).trans hU0.symm.le) (hu x)
        have : p = 0 := Finset.sum_eq_zero fun x _ ↦ by rw [hu0 x, zero_mul]
        rw [this, zero_mul]
      rcases eq_or_lt_of_le hV with hV0 | hV0
      · have hv0 : ∀ x, v x = 0 := fun x ↦ le_antisymm
          ((Finset.single_le_sum (fun i _ ↦ hv i) (Finset.mem_univ x)).trans hV0.symm.le) (hv x)
        have : q = 0 := Finset.sum_eq_zero fun x _ ↦ by rw [hv0 x, zero_mul]
        rw [this, mul_zero]
      have hq : q = p * (∑ x, v x) / ∑ x, u x := by
        rw [hcs, mul_div_assoc, div_self hU0.ne', mul_one]
      rw [hq, mul_div_assoc', ← mul_assoc]
      exact div_nonneg (mul_nonneg (mul_self_nonneg p) hV) hU0.le
    rcases le_total 0 p with hp | hp
    · rcases le_total 0 q with hq | hq
      · rw [max_eq_left hp, max_eq_left hq, max_eq_left (add_nonneg hp hq)]; ring
      · have : q = 0 ∨ p = 0 := by
          rcases eq_or_lt_of_le hq with h | h
          · exact Or.inl h
          · right; nlinarith
        rcases this with h | h <;> simp [h, max_eq_left hp]
    · rcases le_total 0 q with hq | hq
      · have : p = 0 ∨ q = 0 := by
          rcases eq_or_lt_of_le hp with h | h
          · exact Or.inl h
          · right; nlinarith
        rcases this with h | h <;> simp [h, max_eq_left hq]
      · rw [max_eq_right hp, max_eq_right hq, max_eq_right (add_nonpos hp hq)]; ring

/-! ### Load-bearing falsifier: dropping a perfectly informative signal -/

namespace Dropped

/-- Static good/bad state, act or pass, perfectly informative signal. -/
def model : Model Bool Bool Bool where
  menu := Finset.univ
  available := Finset.univ_nonempty
  reward := fun x a ↦ if a then (if x then 1 else -1) else 0
  row := fun x _ ↦ FinDist.pure x
  signal := fun _ x' ↦ FinDist.pure x'

/-- The compressed model sees nothing. -/
def blind : Model Bool Bool Unit := model.compress fun _ _ ↦ FinDist.pure ()

/-- The uniform prior as a mass vector. -/
def half : Bool → ℝ := fun _ ↦ 1 / 2

theorem blind_joint (a : Bool) (u : Unit) (m : Bool → ℝ) : blind.joint a u m = m := by
  funext x'
  have h1 : ∀ d : FinDist Unit, d.pmf u = 1 := fun d ↦ by
    have := d.sum_one
    rwa [Fintype.sum_unique] at this
  rw [Model.joint, h1, mul_one, Fintype.sum_bool]
  cases x' <;> simp [blind, Model.compress, model]

theorem blind_massValue_half (n : ℕ) : blind.massValue 1 n half = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.massValue_succ]
    have hq : ∀ a, blind.massQ 1 n half a = ∑ x, half x * blind.reward x a := fun a ↦ by
      rw [Model.massQ, Fintype.sum_unique (α := Unit), blind_joint, ih, mul_zero, add_zero]
    have hr : ∀ a, ∑ x, half x * blind.reward x a = 0 := fun a ↦ by
      rw [Fintype.sum_bool]
      cases a <;> simp [blind, Model.compress, model, half]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by rw [hq, hr]) ?_
    calc (0 : ℝ) = blind.massQ 1 n half false := by rw [hq, hr]
      _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ false)

theorem model_joint (a y : Bool) (m : Bool → ℝ) :
    model.joint a y m = fun x' ↦ if x' = y then m x' else 0 := by
  funext x'
  simp only [Model.joint, model]
  rw [Fintype.sum_bool]
  cases x' <;> cases y <;> simp

theorem model_massValue_nonneg (n : ℕ) (m : Bool → ℝ) (hm : ∀ x, 0 ≤ m x) :
    0 ≤ model.massValue 1 n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_trans ?_ (model.massQ_le_massValue 1 n m (Finset.mem_univ false))
    have h0 : ∑ x, m x * model.reward x false = 0 := by simp [model]
    simp only [Model.massQ, h0, zero_add]
    exact mul_nonneg zero_le_one
      (Finset.sum_nonneg fun y _ ↦ ih _ (model.joint_nonneg false y hm))

/-- **Falsifier.** With the uniform prior and horizon two, the perfectly observed model is worth
at least `1/2`, and the same model with the signal dropped is worth `0`. The signal is not
sufficient for the dropped one: its two cells have posteriors `1_true` and `1_false`. -/
theorem droppedSignal_value :
    blind.massValue 1 2 half = 0 ∧ 1 / 2 ≤ model.massValue 1 2 half := by
  refine ⟨blind_massValue_half 2, ?_⟩
  refine le_trans ?_ (model.massQ_le_massValue 1 1 half (Finset.mem_univ false))
  have h0 : ∑ x, half x * model.reward x false = 0 := by simp [model]
  have hT : 1 / 2 ≤ model.massValue 1 1 (model.joint false true half) := by
    refine le_trans ?_ (model.massQ_le_massValue 1 0 _ (Finset.mem_univ true))
    simp only [Model.massQ, Model.massValue_zero, Finset.sum_const_zero, mul_zero, add_zero]
    rw [model_joint, Fintype.sum_bool]
    norm_num [model, half]
  have hF := model_massValue_nonneg 1 (model.joint false false half)
    (model.joint_nonneg false false fun _ ↦ by norm_num [half])
  simp only [Model.massQ, h0, zero_add, NNReal.coe_one, one_mul]
  rw [Fintype.sum_bool]
  linarith

end Dropped

end MathEconLib.DynamicProgramming.BeliefState
