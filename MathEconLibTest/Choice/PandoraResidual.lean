/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.PandoraResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
  have hc : (univ : Finset Unit).card = 1 := by decide
  rw [payoff, hc, run, hstop]
  simp [net]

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


namespace PositiveFeeDependent

/-- Independent high-prize flags, but a shared low-prize bit. Each other prize
leaves the expected excess above one unchanged, although the full prizes are dependent. -/
def prizes (u : Bool × Bool × Bool) (i : Bool) : ℝ :=
  if (if i then u.2.2 else u.2.1) then 2 else if u.1 then 1 else 0

private lemma average (f : Bool × Bool × Bool → ℝ) :
    FinDist.uniform.expect f =
      (f (false, false, false) + f (false, false, true) +
       f (false, true, false) + f (false, true, true) +
       f (true, false, false) + f (true, false, true) +
       f (true, true, false) + f (true, true, true)) / 8 := by
  simp [FinDist.expect_eq_sum, smul_eq_mul, Fintype.sum_prod_type]
  ring

/-- The two low-prize outcomes are perfectly linked when both high flags are false,
but conditioning on the other prize preserves the half-unit expected excess. -/
theorem conditional_zero :
    ExcessResidual FinDist.uniform prizes univ
      (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ _ ↦ 0) := by
  intro i _
  refine ⟨fun _ _ _ ↦ rfl, fun g hg ↦ ?_⟩
  cases i
  · have h₀ := hg (false, false, false) (false, true, false) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₁ := hg (false, false, true) (false, true, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₂ := hg (true, false, false) (true, true, false) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₃ := hg (true, false, true) (true, true, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    rw [average, average]
    norm_num [prizes, excess, max_def, h₀, h₁, h₂, h₃]
    ring
  · have h₀ := hg (false, false, false) (false, false, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₁ := hg (false, true, false) (false, true, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₂ := hg (true, false, false) (true, false, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    have h₃ := hg (true, true, false) (true, true, true) (by
      intro j _ hj
      cases j <;> first | exact False.elim (hj rfl) | rfl)
    rw [average, average]
    norm_num [prizes, excess, max_def, h₀, h₁, h₂, h₃]
    ring

/-- The full prizes are not mutually independent: their two different low values
cannot occur together, although each has positive marginal probability. -/
theorem not_independent : ¬ Independent FinDist.uniform prizes := by
  intro h
  let g (u : Bool × Bool × Bool) : ℝ := if prizes u true = 1 then 1 else 0
  let f (x : ℝ) : ℝ := if x = 0 then 1 else 0
  have he := h false f g (fun u v huv ↦ by
    dsimp [g]
    rw [huv true (by decide)])
  rw [average, average, average] at he
  norm_num [g, f, prizes] at he

/-- The conditional theorem really applies to a positive-fee dependent search domain. -/
theorem optimal (p : Policy Bool) (a : ℝ) :
    FinDist.uniform.expect (fun u ↦ payoff p univ a (fun _ ↦ 1 / 2) (prizes u)) ≤
      FinDist.uniform.expect (fun u ↦ payoff (rule (fun _ ↦ 1)) univ a
        (fun _ ↦ 1 / 2) (prizes u)) :=
  optimal_of_conditional_excess p univ a _ _ _ _ conditional_zero

end PositiveFeeDependent

end MathEconLib.Pandora.ResidualRegression
