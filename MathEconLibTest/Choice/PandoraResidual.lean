/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.PandoraResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sharp residual and dependent conditional mean controls -/

@[expose] public section

noncomputable section

namespace MathEconLib.Pandora.ResidualRegression

open Probability Finset

/-- Open the unique box whenever it remains. -/
def inspect : Policy Unit := fun s _ _ ↦ if h : () ∈ s then some ⟨(), h⟩ else none

/-- With fee one, reservation and outside option zero, the deterministic prize
is one plus the reservation-equation error. -/
def prizes (δ : ℝ) (_ : Unit) (_ : Unit) : ℝ := 1 + δ

/-- The conditional excess residual is exactly δ on the only box. -/
theorem residual (δ : ℝ) (hδ : 0 ≤ δ) :
    ExcessResidual (FinDist.pure ()) (prizes δ) univ
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ δ) := by
  intro i _
  refine ⟨fun _ _ _ ↦ rfl, fun g _ ↦ ?_⟩
  simp [FinDist.expect_pure, excess, prizes, max_eq_left (by linarith : 0 ≤ 1 + δ)]

private theorem rule_value (δ : ℝ) :
    payoff (rule (fun _ : Unit ↦ 0)) univ 0 (fun _ ↦ 1) (prizes δ ()) = 0 := by
  have hstop : rule (fun _ : Unit ↦ 0) univ 0 [] = none :=
    (rule_none ..).mpr (fun _ _ ↦ le_rfl)
  norm_num [payoff, run, hstop, net]

private theorem inspect_value (δ : ℝ) (hδ : 0 ≤ δ) :
    payoff inspect univ 0 (fun _ ↦ 1) (prizes δ ()) = δ := by
  have hp : 0 ≤ 1 + δ := by linarith
  norm_num [payoff, run, inspect, net, prizes, max_eq_right hp]

/-- The coefficient one is attained for every nonnegative residual magnitude. -/
theorem sharp (δ : ℝ) (hδ : 0 ≤ δ) :
    (FinDist.pure ()).expect (fun u ↦ payoff inspect univ 0 (fun _ ↦ 1) (prizes δ u)) -
      (FinDist.pure ()).expect (fun u ↦ payoff (rule (fun _ ↦ 0)) univ 0
        (fun _ ↦ 1) (prizes δ u)) =
      ∑ _ ∈ (univ : Finset Unit), (FinDist.pure ()).expect (fun _ ↦ |δ|) := by
  rw [FinDist.expect_pure, FinDist.expect_pure, inspect_value δ hδ, rule_value]
  simp [FinDist.expect_pure, abs_of_nonneg hδ]

/-- Jointly dependent prizes can satisfy exactly the required conditional equations.
For the existing correlated binary model, zero fees and reservation two make all excess zero. -/
theorem dependent_zero_excess :
    ¬ Independent FinDist.uniform Correlated.prizes ∧
      ExcessResidual FinDist.uniform Correlated.prizes univ
        (fun _ ↦ 0) (fun _ ↦ 2) (fun _ _ ↦ 0) := by
  refine ⟨Correlated.dependent, fun i _ ↦ ⟨fun _ _ _ ↦ rfl, fun g _ ↦ ?_⟩⟩
  have hz (u : Bool) : excess (Correlated.prizes u) (fun _ ↦ 2) i = 0 := by
    cases u <;> norm_num [excess, Correlated.prizes, max_def]
  simp only [hz, add_zero, mul_zero]

end MathEconLib.Pandora.ResidualRegression
