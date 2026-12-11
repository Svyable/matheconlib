/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.ForMathlib.Order.LipschitzSupremum

/-!
# Bellman operators with stochastic continuation values

On a finite state space, the Bellman operator with stochastic continuation value
`r s a + β * (P s a).expect v` takes the supremum over a fixed nonempty menu `M s` of actions
at each state. The menu may be infinite and need not contain a maximizing action. The operator
is `β`-Lipschitz in the finite-state sup norm, so it is a contraction for `β < 1`, and Mathlib's
`ContractingWith` supplies the fixed point, value iteration and error certificates.

The proof is the second specialization planned in MathEconLib issue #488: the common
continuation error passes through a transition row by
`FinDist.abs_expect_sub_le_of_forall` and through the menu supremum by
`MathEconLib.abs_sSup_image_sub_le`. With point-mass transitions on the finite feasible menus,
the operator is the deterministic `FiniteDecisionProblem.bellman`.

## Main definitions

* `stochasticBellman`: the supremum over the menu of reward plus discounted expected
  continuation value.
* `stochasticValueFunction`: its unique fixed point for `β < 1`.

## Main statements

* `norm_stochasticBellman_sub_le`: the operator is `β`-Lipschitz in the sup norm.
* `stochasticBellman_contractingWith`: it is a contraction for `β < 1`.
* `FiniteDecisionProblem.bellman_eq_stochasticBellman_pure`: point-mass transitions recover
  the deterministic finite Bellman operator.
* `norm_sub_stochasticValueFunction_le`, `norm_iterate_sub_stochasticValueFunction_le`,
  `tendsto_iterate_stochasticValueFunction`: residual and a priori error certificates and
  convergence of value iteration.
* `FiniteDecisionProblem.valueFunction_eq_stochasticValueFunction_pure`: point-mass
  transitions recover the deterministic value function.

## Scope

States are finite and transitions are finite distributions. Measurable state spaces,
attainment, policies and lifetime-policy verification (MathEconLib issue #469) are not covered.

## References

* Richard Bellman (1957), *Dynamic Programming*, Princeton University Press.
  <https://press.princeton.edu/books/paperback/9780691146683/dynamic-programming>.
* David Blackwell (1965), *Discounted Dynamic Programming*, Annals of Mathematical
  Statistics 36(1), 226–235. <https://doi.org/10.1214/aoms/1177700285>.
  Blackwell treats countable states with bounded rewards; here states are finite and the
  rewards on a menu need not be bounded above.

## Tags

dynamic programming, Bellman operator, contraction, Markov decision process
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open MathEconLib.Probability NNReal Function

variable {S A : Type*} [Fintype S]

/-- The Bellman operator with stochastic continuation values: at each state, the supremum
over the menu `M s` of the reward plus the discounted expected continuation value under the
transition row `P s a`. Rewards and transitions off the menu do not enter. -/
noncomputable def stochasticBellman (M : S → Set A) (r : S → A → ℝ) (P : S → A → FinDist S)
    (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ :=
  sSup ((fun a => r s a + (β : ℝ) * (P s a).expect v) '' M s)

/-- On nonempty menus, the stochastic Bellman operator is `β`-Lipschitz in the finite-state
sup norm. No menu needs to be finite or to contain a maximizing action. -/
theorem norm_stochasticBellman_sub_le (M : S → Set A) (hM : ∀ s, (M s).Nonempty)
    (r : S → A → ℝ) (P : S → A → FinDist S) (β : ℝ≥0) (v w : S → ℝ) :
    ‖stochasticBellman M r P β v - stochasticBellman M r P β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖stochasticBellman M r P β v s - stochasticBellman M r P β w s‖ ≤ _
  rw [Real.norm_eq_abs, stochasticBellman, stochasticBellman]
  refine MathEconLib.abs_sSup_image_sub_le (M s) (hM s) _ _ _ ?_
  intro a _
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ β.coe_nonneg
  refine FinDist.abs_expect_sub_le_of_forall (P s a) v w fun t => ?_
  have h := norm_le_pi_norm (v - w) t
  change ‖v t - w t‖ ≤ ‖v - w‖ at h
  rwa [Real.norm_eq_abs] at h

/-- On nonempty menus, the stochastic Bellman operator contracts for a nonnegative discount
strictly below one. -/
theorem stochasticBellman_contractingWith (M : S → Set A) (hM : ∀ s, (M s).Nonempty)
    (r : S → A → ℝ) (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (stochasticBellman M r P β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using norm_stochasticBellman_sub_le M hM r P β v w⟩

namespace FiniteDecisionProblem

/-- With point-mass transitions on the finite feasible menus, the stochastic Bellman operator
is the deterministic finite Bellman operator. -/
theorem bellman_eq_stochasticBellman_pure [DecidableEq S] (D : FiniteDecisionProblem S A)
    (β : ℝ≥0) (v : S → ℝ) :
    D.bellman β v = stochasticBellman (fun s => (↑(D.feasible s) : Set A)) D.reward
      (fun s a => FinDist.pure (D.transition s a)) β v := by
  funext s
  rw [D.bellman_eq_sSup_image β v s, stochasticBellman]
  simp only [FinDist.expect_pure]
  rfl

end FiniteDecisionProblem

section ValueFunction

variable (M : S → Set A) (hM : ∀ s, (M s).Nonempty) (r : S → A → ℝ) (P : S → A → FinDist S)

/-- The unique fixed point of the discounted stochastic Bellman operator on nonempty menus. -/
noncomputable def stochasticValueFunction (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (stochasticBellman M r P β)
    (stochasticBellman_contractingWith M hM r P β hβ)

/-- The stochastic value function solves the Bellman equation. -/
theorem stochasticBellman_stochasticValueFunction (β : ℝ≥0) (hβ : β < 1) :
    stochasticBellman M r P β (stochasticValueFunction M hM r P β hβ) =
      stochasticValueFunction M hM r P β hβ :=
  (stochasticBellman_contractingWith M hM r P β hβ).fixedPoint_isFixedPt

/-- Every solution of the stochastic Bellman equation is the stochastic value function. -/
theorem eq_stochasticValueFunction (β : ℝ≥0) (hβ : β < 1) {v : S → ℝ}
    (hv : stochasticBellman M r P β v = v) : v = stochasticValueFunction M hM r P β hβ :=
  (stochasticBellman_contractingWith M hM r P β hβ).fixedPoint_unique hv

/-- A Bellman residual certifies the sup-norm distance to the stochastic value function. -/
theorem norm_sub_stochasticValueFunction_le (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - stochasticValueFunction M hM r P β hβ‖ ≤
      ‖v - stochasticBellman M r P β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, stochasticValueFunction] using
    (stochasticBellman_contractingWith M hM r P β hβ).dist_fixedPoint_le v

/-- A priori geometric error bound for stochastic value iteration in the sup norm. -/
theorem norm_iterate_sub_stochasticValueFunction_le (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (n : ℕ) :
    ‖(stochasticBellman M r P β)^[n] v - stochasticValueFunction M hM r P β hβ‖ ≤
      ‖v - stochasticBellman M r P β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, stochasticValueFunction] using
    (stochasticBellman_contractingWith M hM r P β hβ).apriori_dist_iterate_fixedPoint_le v n

/-- Stochastic value iteration converges from every initial value function. -/
theorem tendsto_iterate_stochasticValueFunction (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (stochasticBellman M r P β)^[n] v) Filter.atTop
      (nhds (stochasticValueFunction M hM r P β hβ)) :=
  (stochasticBellman_contractingWith M hM r P β hβ).tendsto_iterate_fixedPoint v

end ValueFunction

namespace FiniteDecisionProblem

/-- With point-mass transitions on the finite feasible menus, the stochastic value function is
the deterministic finite value function. -/
theorem valueFunction_eq_stochasticValueFunction_pure [DecidableEq S]
    (D : FiniteDecisionProblem S A) (β : ℝ≥0) (hβ : β < 1) :
    D.valueFunction β hβ =
      stochasticValueFunction (fun s => (↑(D.feasible s) : Set A))
        (fun s => Finset.coe_nonempty.2 (D.feasible_nonempty s)) D.reward
        (fun s a => FinDist.pure (D.transition s a)) β hβ :=
  eq_stochasticValueFunction _ _ _ _ β hβ
    ((D.bellman_eq_stochasticBellman_pure β (D.valueFunction β hβ)).symm.trans
      (D.bellman_valueFunction β hβ))

end FiniteDecisionProblem

end MathEconLib.DynamicProgramming
