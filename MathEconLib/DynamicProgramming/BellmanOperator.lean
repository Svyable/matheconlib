/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Finite stochastic Bellman operators

This module is the stochastic companion to
`MathEconLib.DynamicProgramming.Bellman`.  A finite Markov decision problem has
a finite nonempty feasible menu in every state, a real reward, and a
probability distribution over next states for every state-action pair.

The main results are the operator-theoretic core used throughout macroeconomics
and welfare economics:

* Blackwell monotonicity and discounting (constant shifts) for the Bellman and
  fixed-policy operators;
* pointwise and sup-norm Lipschitz bounds with constant equal to the discount
  factor, hence contraction when the discount is below one;
* existence and uniqueness of the optimal value and of every stationary
  policy's value, with residual and geometric value-iteration error bounds;
* policy improvement: the greedy policy at a policy's value is at least as
  good as that policy, every feasible policy is dominated by the optimal
  value, and a greedy policy at the optimal value attains it.

The deterministic module already contains the corresponding contraction theory
for a point-mass transition.  The new mathematical content here is the
expectation step and the policy-evaluation / policy-improvement layer built on
it.  Infinite-horizon verification against an explicitly constructed
probability space over histories is intentionally not claimed: policy values
are characterized as the unique fixed points of their policy operators.

## References

* Richard Bellman (1957), *Dynamic Programming*, Princeton University Press.
* David Blackwell (1965), "Discounted Dynamic Programming", *Annals of
  Mathematical Statistics* 36(1), 226-235. <https://doi.org/10.1214/aoms/1177700285>
* Ronald A. Howard (1960), *Dynamic Programming and Markov Processes*,
  MIT Press (policy improvement).
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open Preferences Function Filter NNReal
open scoped Topology

/-- A finite-state Markov decision problem with a finite nonempty feasible
menu in each state.  Transition probabilities are normalized for every
state-action pair; rewards and probabilities at infeasible actions do not enter
the Bellman operator, and feasible-policy comparisons only evaluate feasible
actions.  Discount restrictions are theorem hypotheses, not part of the data. -/
structure FiniteMarkovDecisionProblem (S A : Type*) [Fintype S] where
  /-- The finite menu of actions available in each state. -/
  feasible : S → Finset A
  feasible_nonempty : ∀ s, (feasible s).Nonempty
  /-- The immediate reward for taking an action in a state. -/
  reward : S → A → ℝ
  /-- The probability of moving to the third state after an action. -/
  transitionProb : S → A → S → ℝ
  transitionProb_nonneg : ∀ s a s', 0 ≤ transitionProb s a s'
  transitionProb_sum : ∀ s a, ∑ s', transitionProb s a s' = 1

namespace FiniteMarkovDecisionProblem

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- Expected continuation value after taking an action in a state. -/
def expectedContinuation (v : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s', D.transitionProb s a s' * v s'

/-- Immediate reward plus discounted expected continuation value. -/
def objective (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  D.reward s a + (β : ℝ) * D.expectedContinuation v s a

/-- The shared choice API supplies an attaining feasible action, including ties. -/
theorem exists_maximizer (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, ∀ b ∈ D.feasible s, D.objective β v s b ≤ D.objective β v s a := by
  classical
  have h := Choice.maximizers_nonempty_of_finite
    (CompletePreference.ofUtility (D.objective β v s))
    (D.feasible s).finite_toSet (show (↑(D.feasible s) : Set A).Nonempty from
      D.feasible_nonempty s)
  obtain ⟨a, ha⟩ := h
  have ha' := (Choice.mem_maximizers_ofUtility (D.objective β v s)).1
    (show a ∈ Choice.maximizers (Preference.ofUtility (D.objective β v s))
      (↑(D.feasible s) : Set A) from ha)
  exact ⟨a, ha'.1, ha'.2⟩

/-- The stochastic Bellman operator: the maximum feasible one-period objective.
Only its value is selected here; `greedyPolicy` below extracts a maximizer. -/
noncomputable def bellman (β : ℝ≥0) (v : S → ℝ) : S → ℝ :=
  fun s => D.objective β v s (D.exists_maximizer β v s).choose

theorem exists_bellman_eq (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, D.bellman β v s = D.objective β v s a :=
  ⟨_, (D.exists_maximizer β v s).choose_spec.1, rfl⟩

theorem objective_le_bellman (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s) : D.objective β v s a ≤ D.bellman β v s :=
  (D.exists_maximizer β v s).choose_spec.2 a ha

/-- A feasible maximizing action characterizes the Bellman value. -/
theorem bellman_eq_of_isMax (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s)
    (hmax : ∀ b ∈ D.feasible s, D.objective β v s b ≤ D.objective β v s a) :
    D.bellman β v s = D.objective β v s a := by
  obtain ⟨b, hb, heq⟩ := D.exists_bellman_eq β v s
  refine le_antisymm ?_ (D.objective_le_bellman β v s ha)
  rw [heq]
  exact hmax b hb

/-- A stationary deterministic policy is feasible when it always selects an
action from the state's menu. -/
def IsFeasiblePolicy (π : S → A) : Prop :=
  ∀ s, π s ∈ D.feasible s

/-- The fixed-policy operator: no maximization, the policy's action is taken. -/
def policyOperator (π : S → A) (β : ℝ≥0) (v : S → ℝ) : S → ℝ :=
  fun s => D.objective β v s (π s)

/-- A greedy policy selects a Bellman-maximizing feasible action in each state.
Ties are broken by choice; every conclusion below is tie-independent. -/
noncomputable def greedyPolicy (β : ℝ≥0) (v : S → ℝ) : S → A :=
  fun s => (D.exists_maximizer β v s).choose

theorem greedyPolicy_feasible (β : ℝ≥0) (v : S → ℝ) :
    D.IsFeasiblePolicy (D.greedyPolicy β v) :=
  fun s => (D.exists_maximizer β v s).choose_spec.1

theorem policyOperator_greedyPolicy (β : ℝ≥0) (v : S → ℝ) :
    D.policyOperator (D.greedyPolicy β v) β v = D.bellman β v :=
  rfl

theorem policyOperator_le_bellman {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (v : S → ℝ) (s : S) :
    D.policyOperator π β v s ≤ D.bellman β v s :=
  D.objective_le_bellman β v s (hπ s)

/-! ### Expectation estimates -/

theorem expectedContinuation_mono {v w : S → ℝ} (h : ∀ s, v s ≤ w s)
    (s : S) (a : A) :
    D.expectedContinuation v s a ≤ D.expectedContinuation w s a :=
  Finset.sum_le_sum fun s' _ =>
    mul_le_mul_of_nonneg_left (h s') (D.transitionProb_nonneg s a s')

theorem expectedContinuation_add_const (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    D.expectedContinuation (fun t => v t + c) s a =
      D.expectedContinuation v s a + c := by
  unfold expectedContinuation
  calc ∑ s', D.transitionProb s a s' * (v s' + c)
      = ∑ s', (D.transitionProb s a s' * v s' + D.transitionProb s a s' * c) :=
        Finset.sum_congr rfl fun s' _ => mul_add _ _ _
    _ = (∑ s', D.transitionProb s a s' * v s') + c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, D.transitionProb_sum s a,
          one_mul]

/-- The expectation step is nonexpansive in the sup norm: averaging two value
functions cannot move the average by more than their largest pointwise gap. -/
theorem abs_expectedContinuation_sub_le_norm (v w : S → ℝ) (s : S) (a : A) :
    |D.expectedContinuation v s a - D.expectedContinuation w s a| ≤ ‖v - w‖ := by
  have hdiff : D.expectedContinuation v s a - D.expectedContinuation w s a =
      ∑ s', D.transitionProb s a s' * (v s' - w s') := by
    unfold expectedContinuation
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s', |D.transitionProb s a s' * (v s' - w s')|
      ≤ ∑ s', D.transitionProb s a s' * ‖v - w‖ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (D.transitionProb_nonneg s a s')]
        refine mul_le_mul_of_nonneg_left ?_ (D.transitionProb_nonneg s a s')
        have h := norm_le_pi_norm (v - w) s'
        change ‖v s' - w s'‖ ≤ ‖v - w‖ at h
        rwa [Real.norm_eq_abs] at h
    _ = ‖v - w‖ := by
        rw [← Finset.sum_mul, D.transitionProb_sum s a, one_mul]

/-! ### Blackwell monotonicity and discounting -/

theorem objective_mono {v w : S → ℝ} (h : ∀ s, v s ≤ w s)
    (β : ℝ≥0) (s : S) (a : A) :
    D.objective β v s a ≤ D.objective β w s a := by
  unfold objective
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (D.expectedContinuation_mono h s a) β.coe_nonneg)

theorem objective_add_const (β : ℝ≥0) (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    D.objective β (fun t => v t + c) s a = D.objective β v s a + (β : ℝ) * c := by
  unfold objective
  rw [D.expectedContinuation_add_const, mul_add]
  ring

/-- Blackwell monotonicity for the stochastic Bellman operator. -/
theorem bellman_mono {v w : S → ℝ} (h : ∀ s, v s ≤ w s) (β : ℝ≥0) (s : S) :
    D.bellman β v s ≤ D.bellman β w s := by
  obtain ⟨a, ha, heq⟩ := D.exists_bellman_eq β v s
  rw [heq]
  exact (D.objective_mono h β s a).trans (D.objective_le_bellman β w s ha)

/-- Blackwell discounting: a constant added to every continuation value adds
exactly the discounted constant to the Bellman value. -/
theorem bellman_add_const (β : ℝ≥0) (v : S → ℝ) (c : ℝ) (s : S) :
    D.bellman β (fun t => v t + c) s = D.bellman β v s + (β : ℝ) * c := by
  obtain ⟨a, ha, heq⟩ := D.exists_bellman_eq β v s
  rw [D.bellman_eq_of_isMax β (fun t => v t + c) s ha ?_,
    D.objective_add_const, ← heq]
  intro b hb
  rw [D.objective_add_const, D.objective_add_const]
  exact add_le_add ((D.objective_le_bellman β v s hb).trans_eq heq) le_rfl

theorem policyOperator_mono {π : S → A} {v w : S → ℝ} (h : ∀ s, v s ≤ w s)
    (β : ℝ≥0) (s : S) :
    D.policyOperator π β v s ≤ D.policyOperator π β w s :=
  D.objective_mono h β s (π s)

theorem policyOperator_add_const (π : S → A) (β : ℝ≥0) (v : S → ℝ) (c : ℝ)
    (s : S) :
    D.policyOperator π β (fun t => v t + c) s =
      D.policyOperator π β v s + (β : ℝ) * c :=
  D.objective_add_const β v c s (π s)

/-! ### Lipschitz bounds and contraction -/

private theorem bellman_sub_le (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    D.bellman β v s - D.bellman β w s ≤ (β : ℝ) * ‖v - w‖ := by
  obtain ⟨a, ha, heq⟩ := D.exists_bellman_eq β v s
  have hw := D.objective_le_bellman β w s ha
  have hexp := D.abs_expectedContinuation_sub_le_norm v w s a
  have hmul := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hexp) β.coe_nonneg
  rw [heq]
  unfold objective at hw ⊢
  linarith

/-- Pointwise Lipschitz bound for the stochastic Bellman operator. -/
theorem abs_bellman_sub_le (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    |D.bellman β v s - D.bellman β w s| ≤ (β : ℝ) * ‖v - w‖ := by
  rw [abs_le]
  have hrev := D.bellman_sub_le β w v s
  rw [norm_sub_rev w v] at hrev
  exact ⟨by linarith, D.bellman_sub_le β v w s⟩

/-- Sup-norm Lipschitz bound for the stochastic Bellman operator. -/
theorem norm_bellman_sub_le (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.bellman β v - D.bellman β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖D.bellman β v s - D.bellman β w s‖ ≤ _
  rw [Real.norm_eq_abs]
  exact D.abs_bellman_sub_le β v w s

/-- Pointwise Lipschitz bound for a fixed-policy operator. -/
theorem abs_policyOperator_sub_le (π : S → A) (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    |D.policyOperator π β v s - D.policyOperator π β w s| ≤
      (β : ℝ) * ‖v - w‖ := by
  have hdiff : D.policyOperator π β v s - D.policyOperator π β w s =
      (β : ℝ) * (D.expectedContinuation v s (π s) -
        D.expectedContinuation w s (π s)) := by
    unfold policyOperator objective
    ring
  rw [hdiff, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    (D.abs_expectedContinuation_sub_le_norm v w s (π s)) β.coe_nonneg

/-- Sup-norm Lipschitz bound for a fixed-policy operator. -/
theorem norm_policyOperator_sub_le (π : S → A) (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.policyOperator π β v - D.policyOperator π β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖D.policyOperator π β v s - D.policyOperator π β w s‖ ≤ _
  rw [Real.norm_eq_abs]
  exact D.abs_policyOperator_sub_le π β v w s

/-- The stochastic Bellman operator contracts for a discount below one. -/
theorem bellman_contractingWith (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (D.bellman β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using D.norm_bellman_sub_le β v w⟩

/-- Every fixed-policy operator contracts for a discount below one. -/
theorem policyOperator_contractingWith (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (D.policyOperator π β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using D.norm_policyOperator_sub_le π β v w⟩

/-! ### Optimal value and value iteration -/

/-- The optimal value: the unique fixed point of the Bellman operator. -/
noncomputable def optimalValue (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (D.bellman β) (D.bellman_contractingWith β hβ)

theorem bellman_optimalValue (β : ℝ≥0) (hβ : β < 1) :
    D.bellman β (D.optimalValue β hβ) = D.optimalValue β hβ :=
  (D.bellman_contractingWith β hβ).fixedPoint_isFixedPt

theorem eq_optimalValue (β : ℝ≥0) (hβ : β < 1) {v : S → ℝ}
    (hv : D.bellman β v = v) : v = D.optimalValue β hβ :=
  (D.bellman_contractingWith β hβ).fixedPoint_unique hv

/-- A Bellman residual certifies the sup-norm distance to the optimal value. -/
theorem norm_sub_optimalValue_le (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - D.optimalValue β hβ‖ ≤ ‖v - D.bellman β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, optimalValue] using
    (D.bellman_contractingWith β hβ).dist_fixedPoint_le v

/-- A priori geometric error bound for value iteration. -/
theorem norm_iterate_sub_optimalValue_le (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.optimalValue β hβ‖ ≤
      ‖v - D.bellman β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, optimalValue] using
    (D.bellman_contractingWith β hβ).apriori_dist_iterate_fixedPoint_le v n

/-- Geometric decay of the initial value-iteration error itself. -/
theorem norm_iterate_sub_optimalValue_le_pow (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.optimalValue β hβ‖ ≤
      (β : ℝ) ^ n * ‖v - D.optimalValue β hβ‖ := by
  have hLip := ((D.bellman_contractingWith β hβ).2.iterate n).dist_le_mul
    v (D.optimalValue β hβ)
  have hfix : (D.bellman β)^[n] (D.optimalValue β hβ) = D.optimalValue β hβ :=
    Function.iterate_fixed (D.bellman_optimalValue β hβ) n
  rw [hfix] at hLip
  simpa only [dist_eq_norm, NNReal.coe_pow] using hLip

/-- Value iteration converges from every initial value function. -/
theorem tendsto_iterate_optimalValue (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (D.bellman β)^[n] v) Filter.atTop
      (nhds (D.optimalValue β hβ)) :=
  (D.bellman_contractingWith β hβ).tendsto_iterate_fixedPoint v

/-! ### Policy evaluation -/

/-- The value of a stationary policy: the unique fixed point of its operator.
Feasibility is not needed for the fixed point, only for optimality comparisons. -/
noncomputable def policyValue (π : S → A) (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (D.policyOperator π β)
    (D.policyOperator_contractingWith π β hβ)

theorem policyOperator_policyValue (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    D.policyOperator π β (D.policyValue π β hβ) = D.policyValue π β hβ :=
  (D.policyOperator_contractingWith π β hβ).fixedPoint_isFixedPt

theorem eq_policyValue (π : S → A) (β : ℝ≥0) (hβ : β < 1) {v : S → ℝ}
    (hv : D.policyOperator π β v = v) : v = D.policyValue π β hβ :=
  (D.policyOperator_contractingWith π β hβ).fixedPoint_unique hv

/-- A policy-operator residual certifies distance to that policy's value. -/
theorem norm_sub_policyValue_le (π : S → A) (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - D.policyValue π β hβ‖ ≤
      ‖v - D.policyOperator π β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, policyValue] using
    (D.policyOperator_contractingWith π β hβ).dist_fixedPoint_le v

/-- A priori geometric error bound for policy evaluation by iteration. -/
theorem norm_iterate_policyOperator_sub_policyValue_le (π : S → A) (β : ℝ≥0)
    (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(D.policyOperator π β)^[n] v - D.policyValue π β hβ‖ ≤
      ‖v - D.policyOperator π β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, policyValue] using
    (D.policyOperator_contractingWith π β hβ).apriori_dist_iterate_fixedPoint_le v n

/-- Policy evaluation by iteration converges from every initial guess. -/
theorem tendsto_iterate_policyValue (π : S → A) (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (D.policyOperator π β)^[n] v) Filter.atTop
      (nhds (D.policyValue π β hβ)) :=
  (D.policyOperator_contractingWith π β hβ).tendsto_iterate_fixedPoint v

/-! ### Policy comparison, improvement, and optimality -/

/-- If one policy step weakly improves a guess everywhere, the policy's value
is at least that guess: iterate the improvement and pass to the limit. -/
theorem le_policyValue_of_le_policyOperator (π : S → A) (β : ℝ≥0) (hβ : β < 1)
    {v : S → ℝ} (h : ∀ s, v s ≤ D.policyOperator π β v s) (s : S) :
    v s ≤ D.policyValue π β hβ s := by
  have hiter : ∀ n : ℕ, ∀ t, v t ≤ (D.policyOperator π β)^[n] v t := by
    intro n
    induction n with
    | zero => intro t; exact le_rfl
    | succ n ih =>
        intro t
        rw [Function.iterate_succ_apply']
        exact (h t).trans (D.policyOperator_mono ih β t)
  have htendsto : Filter.Tendsto
      (fun n : ℕ => (D.policyOperator π β)^[n] v s) Filter.atTop
      (nhds (D.policyValue π β hβ s)) :=
    (tendsto_pi_nhds.mp (D.tendsto_iterate_policyValue π β hβ v)) s
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htendsto
    (Filter.Eventually.of_forall fun n => hiter n s)

/-- If one policy step weakly worsens a guess everywhere, the policy's value
is at most that guess. -/
theorem policyValue_le_of_policyOperator_le (π : S → A) (β : ℝ≥0) (hβ : β < 1)
    {v : S → ℝ} (h : ∀ s, D.policyOperator π β v s ≤ v s) (s : S) :
    D.policyValue π β hβ s ≤ v s := by
  have hiter : ∀ n : ℕ, ∀ t, (D.policyOperator π β)^[n] v t ≤ v t := by
    intro n
    induction n with
    | zero => intro t; exact le_rfl
    | succ n ih =>
        intro t
        rw [Function.iterate_succ_apply']
        exact (D.policyOperator_mono ih β t).trans (h t)
  have htendsto : Filter.Tendsto
      (fun n : ℕ => (D.policyOperator π β)^[n] v s) Filter.atTop
      (nhds (D.policyValue π β hβ s)) :=
    (tendsto_pi_nhds.mp (D.tendsto_iterate_policyValue π β hβ v)) s
  exact le_of_tendsto_of_tendsto htendsto tendsto_const_nhds
    (Filter.Eventually.of_forall fun n => hiter n s)

/-- Policy improvement: acting greedily with respect to a feasible policy's
own value yields a policy at least as good in every state. -/
theorem policyValue_le_policyValue_greedy {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.policyValue π β hβ s ≤
      D.policyValue (D.greedyPolicy β (D.policyValue π β hβ)) β hβ s := by
  refine D.le_policyValue_of_le_policyOperator _ β hβ (v := D.policyValue π β hβ)
    (fun t => ?_) s
  rw [D.policyOperator_greedyPolicy]
  calc D.policyValue π β hβ t
      = D.policyOperator π β (D.policyValue π β hβ) t :=
        (congrFun (D.policyOperator_policyValue π β hβ) t).symm
    _ ≤ D.bellman β (D.policyValue π β hβ) t :=
        D.policyOperator_le_bellman hπ β _ t

/-- No feasible stationary policy beats the optimal value in any state. -/
theorem policyValue_le_optimalValue {π : S → A} (hπ : D.IsFeasiblePolicy π)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.policyValue π β hβ s ≤ D.optimalValue β hβ s := by
  refine D.policyValue_le_of_policyOperator_le π β hβ
    (v := D.optimalValue β hβ) (fun t => ?_) s
  calc D.policyOperator π β (D.optimalValue β hβ) t
      ≤ D.bellman β (D.optimalValue β hβ) t :=
        D.policyOperator_le_bellman hπ β _ t
    _ = D.optimalValue β hβ t := congrFun (D.bellman_optimalValue β hβ) t

/-- A policy greedy with respect to the optimal value attains the optimal
value: its policy operator fixes the optimal value, and fixed points are
unique. -/
theorem policyValue_greedyPolicy_optimalValue (β : ℝ≥0) (hβ : β < 1) :
    D.policyValue (D.greedyPolicy β (D.optimalValue β hβ)) β hβ =
      D.optimalValue β hβ := by
  symm
  apply D.eq_policyValue
  rw [D.policyOperator_greedyPolicy]
  exact D.bellman_optimalValue β hβ

/-- An optimal stationary deterministic policy exists. -/
theorem exists_optimal_policy (β : ℝ≥0) (hβ : β < 1) :
    ∃ π : S → A, D.IsFeasiblePolicy π ∧
      D.policyValue π β hβ = D.optimalValue β hβ :=
  ⟨D.greedyPolicy β (D.optimalValue β hβ), D.greedyPolicy_feasible β _,
    D.policyValue_greedyPolicy_optimalValue β hβ⟩

end FiniteMarkovDecisionProblem

end MathEconLib.DynamicProgramming
