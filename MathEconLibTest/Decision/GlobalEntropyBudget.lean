/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# One global entropy budget through the public import

Compile-time pins for `MathEconLib.Decision.GlobalEntropyBudget`, reached only through the public
root `MathEconLib`, and premise-removal controls: the certificate and the saturation boundary
both fail for a negative budget.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.DynamicProgramming

/-! ### Public-import pins -/

section Pins

variable {α : Type} [Fintype α]

example {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x - K / γ ≤ robustExpect d K x :=
  entropicCE_sub_le_robustExpect hγ hK d x

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d (gibbsBudget γ d x))
      ((d.tilt fun a ↦ -γ * x a).expect x) :=
  isLeast_expect_klBudgetSet_gibbsBudget hγ d x

example {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    robustExpect d (gibbsBudget γ d x) x = entropicCE γ d x - gibbsBudget γ d x / γ :=
  robustExpect_gibbsBudget hγ d x

example {A : ℕ → Type} [∀ t, Fintype (A t)] {γ : ℝ} (hγ : 0 < γ)
    (p : ∀ t, PathHistory A t → FinDist (A t)) (r : ∀ t, PathHistory A t → A t → ℝ)
    (g : ∀ t, PathHistory A t → ℝ) (n : ℕ) :
    IsLeast ((fun Q : FinDist (PathHistory A n) ↦ Q.expect (totalReward r g n)) ''
        klBudgetSet (FinDist.pathLaw p n)
          (gibbsBudget γ (FinDist.pathLaw p n) (totalReward r g n)))
      ((FinDist.pathLaw (gibbsKernel γ p r g n) n).expect (totalReward r g n)) :=
  isLeast_pathLaw_gibbsKernel hγ p r g n

example {d : FinDist α} {x : α → ℝ} {m : ℝ} {a₀ : α} (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ} (hK0 : 0 ≤ K) :
    (∃ q ∈ klBudgetSet d K, q.expect x = m) ↔
      -Real.log (d.probEvent (minEvent d x m)) ≤ K :=
  exists_mem_klBudgetSet_expect_eq_min_iff ha₀ hx₀ hmin hK0

end Pins

/-! ### Premise-removal controls -/

/-- **The certificate needs `K ≥ 0`.** At `K = -1` the budget set is still `{d}`, but the
certificate would assert `1 ≤ 0` for the zero payoff. -/
example : ¬ ∀ (K : ℝ) (d q : FinDist Bool), q ∈ klBudgetSet d K →
    entropicCE 1 d (fun _ ↦ 0) - K / 1 ≤ q.expect (fun _ ↦ 0) := by
  intro h
  have := h (-1) (FinDist.pure true) (FinDist.pure true) (self_mem_klBudgetSet _ _)
  norm_num [entropicCE, FinDist.expect_const] at this

/-- **The saturation boundary needs `K ≥ 0`.** For a constant payoff the reference law attains
the minimum at every budget, while `-log d(A) ≥ 0` exceeds `K = -1`. -/
example : ¬ ∀ K : ℝ,
    ((∃ q ∈ klBudgetSet (FinDist.pure true) K, q.expect (fun _ : Bool ↦ (0 : ℝ)) = 0) ↔
      -Real.log ((FinDist.pure true).probEvent
        (minEvent (FinDist.pure true) (fun _ : Bool ↦ (0 : ℝ)) 0)) ≤ K) := by
  intro h
  have hL : ∃ q ∈ klBudgetSet (FinDist.pure true) (-1),
      q.expect (fun _ : Bool ↦ (0 : ℝ)) = 0 :=
    ⟨_, self_mem_klBudgetSet _ _, FinDist.expect_const _ _⟩
  have hR := (h (-1)).1 hL
  have := Real.log_nonpos
    (FinDist.probEvent_nonneg (FinDist.pure true)
      (minEvent (FinDist.pure true) (fun _ : Bool ↦ (0 : ℝ)) 0))
    (FinDist.probEvent_le_one (FinDist.pure true)
      (minEvent (FinDist.pure true) (fun _ : Bool ↦ (0 : ℝ)) 0))
  linarith
