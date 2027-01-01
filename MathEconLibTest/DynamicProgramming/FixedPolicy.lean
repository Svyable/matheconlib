/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Fixed-policy evaluator: public interface, native clients and boundaries

The game client below takes the joint action law and action-conditioned rows directly.
It is not an import of unmerged #578/#163/#1023.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal

variable {S A : Type*} [Fintype S]

/-- The existing stochastic model's policy step is definitionally the shared step. -/
example (M : StochasticBellman.Model S A) (π : S → A) (β : ℝ≥0) :
    StochasticBellman.policyStep M β π =
      FixedPolicy.step (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β := rfl

/-- Native model client: no new policy or model carrier. -/
example (M : StochasticBellman.Model S A) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (StochasticBellman.policyStep M β π) :=
  FixedPolicy.contracts (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β hβ

/-- Native model client: the shared evaluator solves its existing policy-step equation. -/
example (M : StochasticBellman.Model S A) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    StochasticBellman.policyStep M β π
      (FixedPolicy.value (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β hβ) =
      FixedPolicy.value (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β hβ :=
  FixedPolicy.fixed (fun s ↦ M.reward s (π s)) (fun s ↦ M.row s (π s)) β hβ

/-- Mixed-law algebraic client: the action-conditioned payoff equals the shared update.
The law can later be supplied by a stationary independent mixed profile. -/
example {B : S → Type*} [∀ s, Fintype (B s)] (μ : ∀ s, FinDist (B s))
    (P : ∀ s, B s → FinDist S) (r : ∀ s, B s → ℝ) (β : ℝ≥0) (v : S → ℝ) (s : S) :
    (μ s).expect (fun a ↦ r s a + (β : ℝ) * (P s a).expect v) =
      FixedPolicy.step (fun t ↦ (μ t).expect (r t))
        (fun t ↦ FinDist.finMixture (μ t) (P t)) β v s := by
  rw [FixedPolicy.step, FinDist.expect_finMixture]
  change (μ s).expect (r s + (β : ℝ) • (fun a ↦ (P s a).expect v)) = _
  simp only [FinDist.expect_add, FinDist.expect_smul, smul_eq_mul]

/-- At discount zero the value is immediate reward, with no sign restriction on reward. -/
example (R : S → ℝ) (K : S → FinDist S) :
    FixedPolicy.value R K 0 (by norm_num) = R := by
  symm
  apply FixedPolicy.eq_value
  funext s
  simp [FixedPolicy.step]

/-- A negative constant residual attains the sharp bound at discount one half. -/
example :
    FixedPolicy.value (fun _ : Unit ↦ -1) (fun _ ↦ FinDist.pure ()) (1 / 2)
      (by norm_num) = fun _ ↦ -2 := by
  symm
  apply FixedPolicy.eq_value
  funext s
  norm_num [FixedPolicy.step, FinDist.expect_const]

/-- Discount one permits multiple solutions even for a single state. -/
example (c : ℝ) :
    FixedPolicy.step (fun _ : Unit ↦ 0) (fun _ ↦ FinDist.pure ()) 1 (fun _ ↦ c) =
      fun _ ↦ c := by
  funext s
  simp [FixedPolicy.step, FinDist.expect_const]

/-- Discount one can instead have no solution. -/
example : ¬ ∃ v : Unit → ℝ,
    FixedPolicy.step (fun _ ↦ 1) (fun _ ↦ FinDist.pure ()) 1 v = v := by
  rintro ⟨v, h⟩
  have hv := congrFun h ()
  simp [FixedPolicy.step, FinDist.expect_pure] at hv
