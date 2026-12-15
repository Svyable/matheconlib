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

open MathEconLib.GameTheory MathEconLib.Probability NNReal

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

section Discounted

variable {S : Type*} [Fintype S] [∀ i, Nonempty (A i)]

/-- The finite stage game at a proposed continuation value. Payoffs are
zero-sum, and transitions are existing FinDist rows on the joint action. -/
private noncomputable def stageGame (r : S → (∀ i, A i) → ℝ)
    (P : S → (∀ i, A i) → FinDist S) (β : ℝ≥0) (v : S → ℝ) (s : S) :
    StrategicGame (Fin 2) A ℝ where
  payoff i a := if i = 0 then r s a + (β : ℝ) * (P s a).expect v
    else -(r s a + (β : ℝ) * (P s a).expect v)

/-- Test-local Shapley operator uses the existing security-level expression
from #390, with no additional stage-value-existence hypothesis. -/
private noncomputable def shapleyStep (r : S → (∀ i, A i) → ℝ)
    (P : S → (∀ i, A i) → FinDist S) (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ :=
  ⨆ σ : StrategicGame.FiniteMixedStrategy A, ⨅ y : FinDist (A 1),
    (stageGame r P β v s).finiteExpectedPayoff 0 (Function.update σ 1 y)

/-- General finite discounted Shapley contraction. The stage minimax theorem
has already supplied both saddle witnesses in the perturbation lemma. -/
private theorem shapley_contractingWith (r : S → (∀ i, A i) → ℝ)
    (P : S → (∀ i, A i) → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (shapleyStep r P β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖shapleyStep r P β v s - shapleyStep r P β w s‖ ≤ _
  rw [Real.norm_eq_abs]
  unfold shapleyStep
  apply abs_securityValue_sub_le
  intro a
  have hrow := (P s a).abs_expect_sub_le_of_forall v w (C := ‖v - w‖) (fun t ↦ by
    have h := norm_le_pi_norm (v - w) t
    change ‖v t - w t‖ ≤ ‖v - w‖ at h
    simpa only [Real.norm_eq_abs] using h)
  change |(r s a + (β : ℝ) * (P s a).expect v) -
    (r s a + (β : ℝ) * (P s a).expect w)| ≤ (β : ℝ) * ‖v - w‖
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left hrow β.coe_nonneg

/-- Every finite discounted model with nonempty action sets has a unique
Shapley fixed point. This does not yet identify the fixed point with the
payoff of an arbitrary history-dependent strategy. -/
example (r : S → (∀ i, A i) → ℝ) (P : S → (∀ i, A i) → FinDist S)
    (β : ℝ≥0) (hβ : β < 1) :
    ∃! v : S → ℝ, shapleyStep r P β v = v := by
  have hT := shapley_contractingWith r P β hβ
  exact ⟨ContractingWith.fixedPoint (shapleyStep r P β) hT,
    hT.fixedPoint_isFixedPt, fun _ hv ↦ hT.fixedPoint_unique hv⟩

end Discounted

end MathEconLibTest.GameTheory.MinimaxPerturbation
