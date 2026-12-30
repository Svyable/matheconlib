/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.MonotoneGreedy
import Mathlib.Tactic.Choose

/-!
# Finite-horizon monotone greedy policy certificate

Held downstream client of #929, exact 252d82a59184c084926ebe44d612c3de77aa0bf7.
The increasing-differences premise is required at each actual Bellman iterate
from the supplied terminal value. No primitive preservation or stationarity is
assumed. At index n the policy is used with n+1 steps remaining.
-/

@[expose] public noncomputable section

open MathEconLib.Choice MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.MonotoneGreedyHorizon

variable {S A : Type*}

/-- Evaluate a policy indexed by the number of remaining continuation steps. -/
def policyReturn (D : FiniteDecisionProblem S A) (β : ℝ≥0) (terminal : S → ℝ) (π : ℕ → S → A) : ℕ → S → ℝ
  | 0 => terminal
  | n+1 => fun s => D.objective β (policyReturn D β terminal π n) s (π n s)

variable (D : FiniteDecisionProblem S A)

/-- A stagewise attaining policy realizes the Bellman iterate from the terminal value. -/
theorem policyReturn_eq_iterate (β : ℝ≥0) (terminal : S → ℝ) (π : ℕ → S → A)
    (h : ∀ n s, ((D.bellman β)^[n+1] terminal) s =
      D.objective β ((D.bellman β)^[n] terminal) s (π n s)) :
    ∀ n, policyReturn D β terminal π n = (D.bellman β)^[n] terminal := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext s
      change D.objective β (policyReturn D β terminal π n) s (π n s) =
        ((D.bellman β)^[n+1] terminal) s
      rw [ih]
      exact (h n s).symm

variable [Preorder S] [LinearOrder A]

/-- Every finite horizon has state-monotone least and greatest greedy policies,
chosen simultaneously for all horizons. Both evaluation recursions attain the
corresponding optimal Bellman iterate. -/
theorem exists_monotone_horizon_extrema (β : ℝ≥0) (terminal : S → ℝ)
    (menus : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (↑(D.feasible s) : Set A) ↑(D.feasible t))
    (inc : ∀ n : ℕ, ∀ ⦃a b s t⦄, a ≤ b → s ≤ t →
      D.objective β ((D.bellman β)^[n] terminal) s b +
          D.objective β ((D.bellman β)^[n] terminal) t a ≤
        D.objective β ((D.bellman β)^[n] terminal) t b +
          D.objective β ((D.bellman β)^[n] terminal) s a) :
    ∃ lo hi : ℕ → S → A, (∀ n, Monotone (lo n)) ∧ (∀ n, Monotone (hi n)) ∧
      (∀ n s, IsLeast
        (ChoiceFunction.ofValue (D.objective β ((D.bellman β)^[n] terminal) s)
          ↑(D.feasible s)) (lo n s) ∧ IsGreatest
        (ChoiceFunction.ofValue (D.objective β ((D.bellman β)^[n] terminal) s)
          ↑(D.feasible s)) (hi n s)) ∧
      (∀ n, policyReturn D β terminal lo n = (D.bellman β)^[n] terminal) ∧
      (∀ n, policyReturn D β terminal hi n = (D.bellman β)^[n] terminal) := by
  classical
  have hs := fun n : ℕ =>
    D.exists_monotone_greedy_extrema β ((D.bellman β)^[n] terminal) menus (inc n)
  choose lo hi hgreedy using hs
  have hstep (n : ℕ) (s : S) :
      ((D.bellman β)^[n+1] terminal) s =
        D.objective β ((D.bellman β)^[n] terminal) s (lo n s) ∧
      ((D.bellman β)^[n+1] terminal) s =
        D.objective β ((D.bellman β)^[n] terminal) s (hi n s) := by
    obtain ⟨hl, hh⟩ := (hgreedy n).2.2 s
    have hL := (ChoiceFunction.mem_ofValue _).mp hl.1
    have hH := (ChoiceFunction.mem_ofValue _).mp hh.1
    rw [Function.iterate_succ_apply']
    exact ⟨D.bellman_eq_of_isMax β _ s hL.1 hL.2,
      D.bellman_eq_of_isMax β _ s hH.1 hH.2⟩
  exact ⟨lo, hi, fun n => (hgreedy n).1, fun n => (hgreedy n).2.1,
    fun n s => (hgreedy n).2.2 s,
    policyReturn_eq_iterate D β terminal lo (fun n s => (hstep n s).1),
    policyReturn_eq_iterate D β terminal hi (fun n s => (hstep n s).2)⟩

end MathEconLibTest.MonotoneGreedyHorizon

#print axioms MathEconLib.DynamicProgramming.FiniteDecisionProblem.exists_monotone_greedy_extrema
#print axioms MathEconLibTest.MonotoneGreedyHorizon.policyReturn
#print axioms MathEconLibTest.MonotoneGreedyHorizon.policyReturn_eq_iterate
#print axioms MathEconLibTest.MonotoneGreedyHorizon.exists_monotone_horizon_extrema
