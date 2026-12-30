/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BeliefState

/-!
# No-delay simulation of a garbled history

The fine controller can sample the coarse observation immediately after each fine observation
and retain it as private memory. Its decisions then match the coarse policy pointwise in
expected discounted value, even conditional on any given hidden state and simulated history.
The augmented observation alphabet is a bookkeeping device for this private memory, not an
additional observation of the hidden state.

The ordinary fine behavior policy, which has only an action/fine-signal history as input,
can also attain at least the value of every feasible coarse policy by posterior-state
optimization. We do not identify that ordinary optimal policy with the randomized simulator
or claim that it preserves the simulator's entire path law.

This is the implementation companion to the existing Blackwell comparison in BeliefState.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.BeliefState.Model

variable {X A Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Keep the fine report and generate a private coarse sample through the garbling kernel. -/
def augment (P : Model X A Y) (κ : A → Y → FinDist Z) : Model X A (Y × Z) where
  menu := P.menu
  available := P.available
  reward := P.reward
  row := P.row
  signal := fun a x ↦ ⟨fun yz ↦ (P.signal a x).pmf yz.1 * (κ a yz.1).pmf yz.2,
    ⟨fun yz ↦ mul_nonneg ((P.signal a x).nonneg yz.1) ((κ a yz.1).nonneg yz.2),
      by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, FinDist.sum_one, mul_one]⟩⟩

/-- Summing out the private sample gives the original fine observation law. -/
theorem augment_fine_marginal (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) (y : Y) :
    ∑ z, ((P.augment κ).signal a x).pmf (y, z) = (P.signal a x).pmf y := by
  change ∑ z, (P.signal a x).pmf y * (κ a y).pmf z = (P.signal a x).pmf y
  rw [← Finset.mul_sum, (κ a y).sum_one, mul_one]

/-- Summing out the fine observation gives exactly the compressed observation law. -/
theorem augment_coarse_marginal (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) (z : Z) :
    ∑ y, ((P.augment κ).signal a x).pmf (y, z) = ((P.compress κ).signal a x).pmf z := by
  rfl

/-- Drop the fine reports from the simulator's stored history. -/
def coarseHistory (h : List (A × (Y × Z))) : List (A × Z) :=
  h.map fun e ↦ (e.1, e.2.2)

/-- A coarse behavior policy can be executed on the augmented history with no delay. -/
def simulatePolicy [Fintype A] (σ : List (A × Z) → FinDist A)
    (h : List (A × (Y × Z))) : FinDist A :=
  σ (coarseHistory h)

/-- Feasibility survives execution of a coarse policy, since the action menu is unchanged. -/
theorem simulatePolicy_feasible [Fintype A] (P : Model X A Y) (κ : A → Y → FinDist Z)
    (σ : List (A × Z) → FinDist A) (hσ : (P.compress κ).Feasible σ) :
    (P.augment κ).Feasible (simulatePolicy (Y := Y) σ) := by
  intro h a ha
  exact hσ (coarseHistory h) a ha

private theorem augment_reward (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) : (P.augment κ).reward x a = P.reward x a := rfl

private theorem compress_reward (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) : (P.compress κ).reward x a = P.reward x a := rfl

private theorem augment_row_pmf (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x x' : X) : ((P.augment κ).row x a).pmf x' = (P.row x a).pmf x' := rfl

private theorem compress_row_pmf (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x x' : X) : ((P.compress κ).row x a).pmf x' = (P.row x a).pmf x' := rfl

private theorem augment_signal_pmf (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) (yz : Y × Z) :
    ((P.augment κ).signal a x).pmf yz =
      (P.signal a x).pmf yz.1 * (κ a yz.1).pmf yz.2 := rfl

private theorem compress_signal_pmf (P : Model X A Y) (κ : A → Y → FinDist Z)
    (a : A) (x : X) (z : Z) :
    ((P.compress κ).signal a x).pmf z =
      ∑ y, (P.signal a x).pmf y * (κ a y).pmf z := rfl

/-- The simulator implements the entire coarse expected-value recursion, from every stored
history and hidden state. The private garbling samples are retained and used by later actions. -/
theorem policyValue_simulatePolicy [Fintype A] (P : Model X A Y) (β : ℝ≥0)
    (κ : A → Y → FinDist Z) (σ : List (A × Z) → FinDist A)
    (n : ℕ) (h : List (A × (Y × Z))) (x : X) :
    (P.augment κ).policyValue β (simulatePolicy σ) n h x =
      (P.compress κ).policyValue β σ n (coarseHistory h) x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    simp only [policyValue, augment_reward, compress_reward, augment_row_pmf,
      compress_row_pmf, augment_signal_pmf, compress_signal_pmf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (simulatePolicy σ h).pmf a = (σ (coarseHistory h)).pmf a from rfl]
    refine congrArg (fun v : ℝ ↦ (σ (coarseHistory h)).pmf a *
      (P.reward x a + (β : ℝ) * v)) ?_
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    refine congrArg (fun v : ℝ ↦ (P.row x a).pmf x' * v) ?_
    rw [Fintype.sum_prod_type]
    simp only [ih, coarseHistory, List.map_append, List.map_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]

/-- In the ordinary fine history API, a single feasible posterior-feedback policy dominates
every feasible coarse policy. No private-memory convention is needed for this inequality. -/
theorem exists_fine_policy_dominates [Fintype A] (P : Model X A Y) (β : ℝ≥0)
    (κ : A → Y → FinDist Z) (n : ℕ) (b : FinDist X) :
    ∃ τ : List (A × Y) → FinDist A, P.Feasible τ ∧
      ∀ σ : List (A × Z) → FinDist A, (P.compress κ).Feasible σ →
        b.expect ((P.compress κ).policyValue β σ n []) ≤ b.expect (P.policyValue β τ n []) := by
  classical
  refine ⟨P.posteriorPolicy β n b, P.posteriorPolicy_feasible β n b, ?_⟩
  intro σ hσ
  rw [P.policyValue_posteriorPolicy β n b]
  exact ((P.compress κ).policyValue_le_beliefValue β σ hσ n b).trans
    (P.compress_beliefValue_le β κ n b)

end MathEconLib.DynamicProgramming.BeliefState.Model
