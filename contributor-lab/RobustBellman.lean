/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic.Linarith

/-!
# Robust action certification for deterministic Bellman problems

D is the computed model and E a possible true model. On their common menus the
one-step objective error at v may have arbitrary level. Only its spread matters.
For equal rewards the error is the discounted change in successor value.
-/

open NNReal
namespace MathEconLib.DynamicProgramming.FiniteDecisionProblem

variable {S A : Type*} (D E : FiniteDecisionProblem S A)

/-- Transfer a nominal residual span using only errors on feasible pairs. -/
theorem residual_span_transfer (β : ℝ≥0) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε) :
    ∀ x y, (v x - E.bellman β v x) - (v y - E.bellman β v y) ≤ δ + ε := by
  intro x y
  obtain ⟨a, ha, hxa⟩ := D.exists_bellman_eq β v x
  obtain ⟨b, hb, hyb⟩ := E.exists_bellman_eq β v y
  have hb' : b ∈ D.feasible y := by rwa [hm y]
  have ha' : a ∈ E.feasible x := by rwa [← hm x]
  linarith only [hr x y, he x y a b ha hb', hxa, hyb,
    E.objective_le_bellman β v x ha', D.objective_le_bellman β v y hb']

variable [Fintype S]

/-- A nominal gap certifies a true optimal action before convergence.
The error budget covers both the local comparison and residual transfer.
A common successor in the true model permits exact cancellation. -/
theorem robust_action_of_gap (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ D.feasible s)
    (hg : ∀ b ∈ D.feasible s,
      (E.transition s a = E.transition s b ∧ E.reward s b ≤ E.reward s a) ∨
      ε + (β : ℝ) * ((δ + ε) / (1 - (β : ℝ))) ≤
        D.objective β v s a - D.objective β v s b) :
    E.valueFunction β hβ s = E.objective β (E.valueFunction β hβ) s a := by
  refine E.valueFunction_eq_objective_of_gap β hβ v
    (D.residual_span_transfer E β v hm hr he) s (a := a) (by rwa [← hm s]) ?_
  intro b hb
  rw [← hm s] at hb
  rcases hg b hb with h | h
  · exact Or.inl h
  · right
    linarith only [h, he s s a b ha hb]

#print axioms residual_span_transfer
#print axioms robust_action_of_gap

end MathEconLib.DynamicProgramming.FiniteDecisionProblem
