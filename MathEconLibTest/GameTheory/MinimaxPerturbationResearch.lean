/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite minimax perturbation (research client of #254)

Use Arthur Freitas Ramos's merged finite minimax theorem (#390) and the existing
independent mixed-law expectation bound (#472). The cross-profile comparison
does not require a matrix, new mixed-strategy carrier, or a second minimax proof.
This is a fork-only candidate for coordination with #581, not an upstream API.
-/

set_option linter.privateModule false

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.MinimaxPerturbation

variable {A : Fin 2 → Type*} [∀ i, Fintype (A i)]

private theorem cross_update (σ τ : StrategicGame.FiniteMixedStrategy A) :
    Function.update σ 1 (τ 1) = Function.update τ 0 (σ 0) := by
  classical
  funext i
  fin_cases i <;> simp

private theorem mixed_error (G H : StrategicGame (Fin 2) A ℝ)
    (σ : StrategicGame.FiniteMixedStrategy A) (C : ℝ)
    (h : ∀ a, |G.payoff 0 a - H.payoff 0 a| ≤ C) :
    |G.finiteExpectedPayoff 0 σ - H.finiteExpectedPayoff 0 σ| ≤ C := by
  change |(FinDist.productD σ).expect (G.payoff 0) -
    (FinDist.productD σ).expect (H.payoff 0)| ≤ C
  exact (FinDist.productD σ).abs_expect_sub_le_of_forall _ _ h

/-- One-sided comparison of the values at two saddle profiles. -/
private theorem saddle_le (G H : StrategicGame (Fin 2) A ℝ)
    (σ τ : StrategicGame.FiniteMixedStrategy A) (C : ℝ)
    (h : ∀ a, |G.payoff 0 a - H.payoff 0 a| ≤ C)
    (hG : ∀ y : FinDist (A 1), G.finiteExpectedPayoff 0 σ ≤
      G.finiteExpectedPayoff 0 (Function.update σ 1 y))
    (hH : ∀ x : FinDist (A 0), H.finiteExpectedPayoff 0 (Function.update τ 0 x) ≤
      H.finiteExpectedPayoff 0 τ) :
    G.finiteExpectedPayoff 0 σ ≤ H.finiteExpectedPayoff 0 τ + C := by
  have h₁ := hG (τ 1)
  have h₂ := hH (σ 0)
  rw [← cross_update σ τ] at h₂
  have h₃ := (abs_le.mp (mixed_error G H (Function.update σ 1 (τ 1)) C h)).2
  linarith

/-- The security values of any two finite games differ by at most their uniform
pure-payoff perturbation. Existence of both saddle profiles is discharged by #390. -/
theorem abs_securityValue_sub_le [∀ i, Nonempty (A i)]
    (G H : StrategicGame (Fin 2) A ℝ) (C : ℝ)
    (h : ∀ a, |G.payoff 0 a - H.payoff 0 a| ≤ C) :
    |(⨆ σ : StrategicGame.FiniteMixedStrategy A, ⨅ y : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 y)) -
      (⨆ τ : StrategicGame.FiniteMixedStrategy A, ⨅ y : FinDist (A 1),
        H.finiteExpectedPayoff 0 (Function.update τ 1 y))| ≤ C := by
  classical
  obtain ⟨σ, hσ₀, hσ₁⟩ := G.exists_saddlePoint_finiteExpectedPayoff
  obtain ⟨τ, hτ₀, hτ₁⟩ := H.exists_saddlePoint_finiteExpectedPayoff
  rw [G.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint hσ₀ hσ₁,
      H.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint hτ₀ hτ₁]
  have hGH := saddle_le G H σ τ C h hσ₁ hτ₀
  have hHG := saddle_le H G τ σ C (fun a ↦ by rw [abs_sub_comm]; exact h a) hτ₁ hσ₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MathEconLibTest.GameTheory.MinimaxPerturbation
