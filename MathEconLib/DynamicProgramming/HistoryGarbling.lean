/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# No-delay history garbling

A controller can sample a coarse report from each fine report, and retain those private
samples. To remove that memory, condition the distribution of simulated coarse histories on
the observed fine action-signal history. The resulting ordinary behavior policy uses native
finite action distributions and sees only the fine history.

The unnormalized weight of a possible simulated history is the product of the garbling and
coarse-policy action probabilities. Hidden-state transitions and fine-signal probabilities
cancel from the conditioning calculation. Summing out the next private sample gives the old
weight times the new behavioral action probability, even for null histories. This telescopes
over every finite action history and therefore gives equality of all joint hidden-state,
action and fine-signal trajectory masses, not just an inequality of optimized values.

A null history is assigned an arbitrary feasible action. The reconstructed policy does not
need the hidden state, prior, horizon, discount or reward.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.HistoryGarbling

variable {A Y Z : Type*} [Fintype A] [Fintype Z]

/-- Sum a function over the simulated coarse histories compatible with a fixed fine history.
The weights include action selection and private garbling probabilities only. -/
def latentSum (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z) :
    List (A × Y) → List (A × Z) → (List (A × Z) → ℝ) → ℝ
  | [], g, f => f g
  | e :: h, g, f =>
      ∑ z, (σ g).pmf e.1 * (κ e.1 e.2).pmf z *
        latentSum σ κ h (g ++ [(e.1, z)]) f

private theorem latentSum_zero (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) (g : List (A × Z)) :
    latentSum σ κ h g (fun _ ↦ 0) = 0 := by
  induction h generalizing g with
  | nil => rfl
  | cons e h ih =>
    simp only [latentSum, ih, mul_zero, Finset.sum_const_zero]

private theorem latentSum_add (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) (g : List (A × Z)) (f f' : List (A × Z) → ℝ) :
    latentSum σ κ h g (fun l ↦ f l + f' l) =
      latentSum σ κ h g f + latentSum σ κ h g f' := by
  induction h generalizing g with
  | nil => rfl
  | cons e h ih =>
    simp only [latentSum, ih, mul_add, Finset.sum_add_distrib]

private theorem latentSum_finset_sum {ι : Type*} (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (h : List (A × Y)) (g : List (A × Z))
    (s : Finset ι) (f : ι → List (A × Z) → ℝ) :
    latentSum σ κ h g (fun l ↦ ∑ i ∈ s, f i l) =
      ∑ i ∈ s, latentSum σ κ h g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [latentSum_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [latentSum_add, ih]

private theorem latentSum_nonneg (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) (g : List (A × Z)) (f : List (A × Z) → ℝ)
    (hf : ∀ l, 0 ≤ f l) : 0 ≤ latentSum σ κ h g f := by
  induction h generalizing g with
  | nil => exact hf g
  | cons e h ih =>
    rw [latentSum]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg ((σ g).nonneg e.1) ((κ e.1 e.2).nonneg z)) (ih _)

/-- Composition over consecutive history segments. -/
theorem latentSum_append (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h k : List (A × Y)) (g : List (A × Z)) (f : List (A × Z) → ℝ) :
    latentSum σ κ (h ++ k) g f =
      latentSum σ κ h g (fun l ↦ latentSum σ κ k l f) := by
  induction h generalizing g with
  | nil => rfl
  | cons e h ih =>
    simp only [List.cons_append, latentSum, ih]

/-- Total compatible simulated-history weight, excluding the common state/signal factors. -/
def weight (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) : ℝ :=
  latentSum σ κ h [] (fun _ ↦ 1)

/-- Weight of choosing the next action, summing all compatible simulated histories. -/
def actionMass (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) (a : A) : ℝ :=
  latentSum σ κ h [] (fun g ↦ (σ g).pmf a)

private theorem weight_nonneg (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) : 0 ≤ weight σ κ h :=
  latentSum_nonneg σ κ h [] _ (fun _ ↦ zero_le_one)

/-- Compatible-history action mass is nonnegative. -/
theorem actionMass_nonneg (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (h : List (A × Y)) (a : A) : 0 ≤ actionMass σ κ h a :=
  latentSum_nonneg σ κ h [] _ (fun g ↦ (σ g).nonneg a)

/-- The total next-action mass equals the compatible history weight. -/
theorem sum_actionMass (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) : ∑ a, actionMass σ κ h a = weight σ κ h := by
  unfold actionMass weight
  rw [← latentSum_finset_sum]
  have hf : (fun g : List (A × Z) ↦ ∑ a, (σ g).pmf a) = fun _ ↦ 1 :=
    funext fun g ↦ (σ g).sum_one
  rw [hf]

private theorem actionMass_eq_zero (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (h : List (A × Y)) (a : A) (hw : weight σ κ h = 0) :
    actionMass σ κ h a = 0 := by
  have ha : actionMass σ κ h a ≤ ∑ b, actionMass σ κ h b :=
    Finset.single_le_sum (fun b _ ↦ actionMass_nonneg σ κ h b) (Finset.mem_univ a)
  rw [sum_actionMass, hw] at ha
  exact le_antisymm ha (actionMass_nonneg σ κ h a)

/-- The next observed fine signal is irrelevant to the total compatible weight of the fixed
action prefix, because the private sample's conditional probabilities sum to one. -/
theorem weight_append (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) (a : A) (y : Y) :
    weight σ κ (h ++ [(a, y)]) = actionMass σ κ h a := by
  unfold weight actionMass
  rw [latentSum_append]
  have hf : (fun g : List (A × Z) ↦ latentSum σ κ [(a, y)] g (fun _ ↦ 1)) =
      fun g ↦ (σ g).pmf a := by
    funext g
    simp only [latentSum, mul_one, ← Finset.mul_sum, FinDist.sum_one]
  rw [hf]

/-- Ordinary fine-history behavior obtained by normalizing compatible simulated histories.
On null histories, play the given fallback action. -/
def lift (fallback : A) (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (h : List (A × Y)) : FinDist A := by
  classical
  exact if hw : 0 < weight σ κ h then
    ⟨fun a ↦ actionMass σ κ h a / weight σ κ h,
      ⟨fun a ↦ div_nonneg (actionMass_nonneg σ κ h a) hw.le,
        by rw [← Finset.sum_div, sum_actionMass, div_self hw.ne']⟩⟩
    else FinDist.pure fallback

/-- The null-history fallback and normalization give the exact mass identity for every
history, not just positive-weight histories. -/
theorem weight_mul_lift (fallback : A) (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (h : List (A × Y)) (a : A) :
    weight σ κ h * (lift fallback σ κ h).pmf a = actionMass σ κ h a := by
  classical
  unfold lift
  split
  · rename_i hw
    change weight σ κ h * (actionMass σ κ h a / weight σ κ h) = actionMass σ κ h a
    calc _ = actionMass σ κ h a * (weight σ κ h / weight σ κ h) := by ring
      _ = _ := by rw [div_self hw.ne', mul_one]
  · rename_i hw
    have hz : weight σ κ h = 0 :=
      le_antisymm (le_of_not_gt hw) (weight_nonneg σ κ h)
    rw [hz, zero_mul, actionMass_eq_zero σ κ h a hz]

/-- A feasible coarse policy yields a feasible ordinary fine behavior policy. -/
theorem lift_feasible (fallback : A) (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (menu : Finset A) (hf : fallback ∈ menu)
    (hσ : ∀ g a, a ∉ menu → (σ g).pmf a = 0) :
    ∀ h a, a ∉ menu → (lift fallback σ κ h).pmf a = 0 := by
  classical
  intro h a ha
  unfold lift
  split
  · rename_i hw
    change actionMass σ κ h a / weight σ κ h = 0
    have hf : (fun g : List (A × Z) ↦ (σ g).pmf a) = fun _ ↦ 0 :=
      funext fun g ↦ hσ g a ha
    unfold actionMass
    rw [hf, latentSum_zero, zero_div]
  · exact FinDist.pure_pmf_of_ne fun he ↦ ha (he ▸ hf)

/-- Product of action probabilities along a fine action-signal history.
Signal probabilities are kept separate. -/
def actionProduct (τ : List (A × Y) → FinDist A) :
    List (A × Y) → List (A × Y) → ℝ
  | [], _ => 1
  | e :: h, g => (τ g).pmf e.1 * actionProduct τ h (g ++ [e])

private theorem actionProduct_append (τ : List (A × Y) → FinDist A)
    (h k g : List (A × Y)) :
    actionProduct τ (h ++ k) g =
      actionProduct τ h g * actionProduct τ k (g ++ h) := by
  induction h generalizing g with
  | nil => simp [actionProduct]
  | cons e h ih =>
    simp only [List.cons_append, actionProduct, ih]
    rw [show (g ++ [e]) ++ h = g ++ e :: h by simp]
    ring

/-- Telescoping: the lift's action-history likelihood is exactly the marginalized simulator
weight, including null histories. -/
theorem actionProduct_lift (fallback : A) (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (h : List (A × Y)) :
    actionProduct (lift fallback σ κ) h [] = weight σ κ h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e ih =>
    obtain ⟨a, y⟩ := e
    rw [actionProduct_append, ih, weight_append]
    simp only [List.nil_append, actionProduct, mul_one]
    exact weight_mul_lift fallback σ κ h a

variable {X : Type*} [Fintype X] [Fintype Y]

/-- A hidden-state trajectory also records the realized actions and fine reports. -/
def observedHistory (t : List (A × (Y × X))) : List (A × Y) :=
  t.map fun e ↦ (e.1, e.2.1)

/-- Common state-transition and fine-observation probability along a specified trajectory. -/
def stateTrajectoryMass (row : X → A → FinDist X) (signal : A → X → FinDist Y) :
    X → List (A × (Y × X)) → ℝ
  | _, [] => 1
  | x, e :: t => (row x e.1).pmf e.2.2 * (signal e.1 e.2.2).pmf e.2.1 *
      stateTrajectoryMass row signal e.2.2 t

/-- Probability of the specified trajectory under an ordinary fine-history behavior policy. -/
def fineTrajectoryMass (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (τ : List (A × Y) → FinDist A) :
    List (A × Y) → X → List (A × (Y × X)) → ℝ
  | _, _, [] => 1
  | h, x, e :: t =>
      (τ h).pmf e.1 * (row x e.1).pmf e.2.2 * (signal e.1 e.2.2).pmf e.2.1 *
        fineTrajectoryMass row signal τ (h ++ [(e.1, e.2.1)]) e.2.2 t

/-- Probability of the same specified trajectory under the private-memory simulator,
summing out all its private garbling samples. -/
def simulatedTrajectoryMass (row : X → A → FinDist X) (signal : A → X → FinDist Y)
    (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) : List (A × Z) → X → List (A × (Y × X)) → ℝ
  | _, _, [] => 1
  | g, x, e :: t =>
      ∑ z, (σ g).pmf e.1 * (row x e.1).pmf e.2.2 * (signal e.1 e.2.2).pmf e.2.1 *
        (κ e.1 e.2.1).pmf z *
        simulatedTrajectoryMass row signal σ κ (g ++ [(e.1, z)]) e.2.2 t

private theorem fineTrajectoryMass_factor (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (τ : List (A × Y) → FinDist A)
    (h : List (A × Y)) (x : X) (t : List (A × (Y × X))) :
    fineTrajectoryMass row signal τ h x t =
      actionProduct τ (observedHistory t) h * stateTrajectoryMass row signal x t := by
  induction t generalizing h x with
  | nil => simp [fineTrajectoryMass, observedHistory, actionProduct, stateTrajectoryMass]
  | cons e t ih =>
    simp only [fineTrajectoryMass, observedHistory, List.map_cons, actionProduct,
      stateTrajectoryMass, ih]
    ring

private theorem simulatedTrajectoryMass_factor (row : X → A → FinDist X)
    (signal : A → X → FinDist Y)
    (σ : List (A × Z) → FinDist A) (κ : A → Y → FinDist Z)
    (g : List (A × Z)) (x : X) (t : List (A × (Y × X))) :
    simulatedTrajectoryMass row signal σ κ g x t =
      latentSum σ κ (observedHistory t) g (fun _ ↦ 1) * stateTrajectoryMass row signal x t := by
  induction t generalizing g x with
  | nil => simp [simulatedTrajectoryMass, observedHistory, latentSum, stateTrajectoryMass]
  | cons e t ih =>
    simp only [simulatedTrajectoryMass, observedHistory, List.map_cons, latentSum,
      stateTrajectoryMass, ih]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- **Exact law-preserving behavioralization.** For every initial hidden state and every
finite trajectory of hidden states, actions and fine reports, the ordinary fine policy
matches the simulator's marginal probability. No hidden state, prior or remembered private
sample is used by the lift itself. -/
theorem trajectoryMass_lift (fallback : A) (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (x : X) (t : List (A × (Y × X))) :
    fineTrajectoryMass row signal (lift fallback σ κ) [] x t =
      simulatedTrajectoryMass row signal σ κ [] x t := by
  rw [fineTrajectoryMass_factor, simulatedTrajectoryMass_factor, actionProduct_lift, weight]

/-- A single ordinary feasible policy implements the marginalized simulation at every horizon
and initial hidden state. The common-menu condition is explicit, independent of any
controlled-process structure. -/
theorem exists_behavioral_lift (fallback : A) (row : X → A → FinDist X)
    (signal : A → X → FinDist Y) (σ : List (A × Z) → FinDist A)
    (κ : A → Y → FinDist Z) (menu : Finset A) (hf : fallback ∈ menu)
    (hσ : ∀ g a, a ∉ menu → (σ g).pmf a = 0) :
    ∃ τ : List (A × Y) → FinDist A, (∀ h a, a ∉ menu → (τ h).pmf a = 0) ∧
      ∀ x t, fineTrajectoryMass row signal τ [] x t =
        simulatedTrajectoryMass row signal σ κ [] x t :=
  ⟨lift fallback σ κ, lift_feasible fallback σ κ menu hf hσ,
    trajectoryMass_lift fallback row signal σ κ⟩

end MathEconLib.DynamicProgramming.HistoryGarbling
