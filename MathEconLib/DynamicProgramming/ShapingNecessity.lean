/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanOperator
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Necessity of potential-based shaping at departure-state discount

The canonical-residual lane (`BellmanResidualControl`) packages classical
potential-based reward shaping at a *constant* discount: recentering at a
trial continuation shifts every policy value by the same table.  This module
completes the characterization at *departure-state* discount `β(s)`, where
the discount charged on a transition depends on the state it leaves.

A shaping function `F s s'` (a payment depending on the departure state `s`
and the arrival state `s'`) is a *potential difference* when
`F s s' = β s * Φ s' - Φ s` for some potential `Φ`.  The headline result is
the exact value-shift characterization, quantified over all rewards and all
transition kernels:

* if `F` is a potential difference, then for every kernel and reward
  vector the shaped value is the original value minus `Φ`
  (`StochasticKernel.valueOf_shaped_eq_sub`);
* conversely, if one fixed `Φ` shifts the value of *every* kernel and
  reward in this way, then `F` is necessarily the potential difference of
  `Φ` (`StochasticKernel.isPotentialDifference_of_forall_valueOf_shaped`).
  The extraction is the Dirac-kernel argument: a kernel whose `s`-row is
  the point mass at `s'` turns the averaged identity back into the
  pointwise one.

Consequently all pairwise value differences between kernels are exactly
invariant under potential-based shaping
(`StochasticKernel.valueOf_shaped_sub_eq`), so the optimal-policy set of
any problem whose policies induce these kernels is preserved.

## The remaining gap, stated exactly (open)

The stronger *optimal-policy-only* necessity — if shaping by `F` preserves
the optimal policy of every finite problem for all rewards and kernels,
then `F` is a potential difference — is **not** proved here.  The Dirac
extraction above consumes a *value* identity; from agreement of argmax
sets alone one must first manufacture value comparisons.  The classical
route (Ng–Harada–Russell 1999, for constant discount) does this by
reward engineering: auxiliary two-action gadgets with tuned rewards and
absorbing states whose optimal action flips exactly when a cycle sum of
`F` disagrees with the potential form.  The named blocking obligation is
that gadget construction and its departure-state bookkeeping:

> `policy_agreement_forces_value_shift`: optimal-policy agreement for all
> rewards and kernels implies the value-shift identity of
> `StochasticKernel.valueOf_shaped_eq_sub_iff`.

Two strengthenings are false and are recorded as controls in the test
module, not as targets: per-problem completeness fails (a two-state
single-policy cycle with `F 0 1 = 1`, `F 1 0 = 0` at `β = 1` is vacuously
policy-invariant but has no potential), and action-dependent discount
`β(s, a)` cannot be represented by a state-only `F s s'` (the two actions
force two different values on the same transition).  In this module `F`
takes exactly the arguments of the discount's departure data: `(s, s')`.

## References

* Andrew Y. Ng, Daishi Harada and Stuart Russell (1999), *Policy invariance
  under reward transformations: theory and application to reward shaping*,
  ICML 1999.  Classical necessity/sufficiency pattern for potential-based
  shaping at constant discount; no novelty or priority claim is made here.
* Scoping and falsifier controls: Svyable wild-source scout notes,
  2026-12-24 and 2026-12-30 (variable-discount sufficiency by telescoping
  under path weights; necessity quantifier scoping; the two dead forms).

## Tags

Bellman equation, reward shaping, potential-based shaping, necessity,
variable discount, policy invariance
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open NNReal
open scoped Topology

variable {S : Type*} [Fintype S]

/-- A bare stochastic kernel on a finite state space: row-stochastic
transition probabilities, with no reward or menu data attached.  Kernels
are the universally quantified data of the necessity theorem: every
stationary policy of every finite Markov decision problem induces one,
and the Dirac kernels used in the extraction are others. -/
structure StochasticKernel (S : Type*) [Fintype S] where
  /-- The probability of moving from the first state to the second. -/
  prob : S → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  prob_nonneg : ∀ s s', 0 ≤ prob s s'
  /-- Each row is a probability distribution. -/
  prob_sum : ∀ s, ∑ s', prob s s' = 1

namespace StochasticKernel

variable (P : StochasticKernel S)

/-- Expected continuation value under the kernel. -/
def expect (v : S → ℝ) (s : S) : ℝ :=
  ∑ s', P.prob s s' * v s'

theorem expect_apply (v : S → ℝ) (s : S) :
    P.expect v s = ∑ s', P.prob s s' * v s' :=
  rfl

theorem expect_sub (v w : S → ℝ) (s : S) :
    P.expect (v - w) s = P.expect v s - P.expect w s := by
  rw [expect_apply, expect_apply, expect_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ => by rw [Pi.sub_apply, mul_sub]

/-- The expectation step is nonexpansive in the sup norm. -/
theorem abs_expect_sub_le_norm (v w : S → ℝ) (s : S) :
    |P.expect v s - P.expect w s| ≤ ‖v - w‖ := by
  have hdiff : P.expect v s - P.expect w s =
      ∑ s', P.prob s s' * (v s' - w s') := by
    rw [expect_apply, expect_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by rw [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s', |P.prob s s' * (v s' - w s')|
      ≤ ∑ s', P.prob s s' * ‖v - w‖ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (P.prob_nonneg s s')]
        refine mul_le_mul_of_nonneg_left ?_ (P.prob_nonneg s s')
        have h := norm_le_pi_norm (v - w) s'
        change ‖v s' - w s'‖ ≤ ‖v - w‖ at h
        rwa [Real.norm_eq_abs] at h
    _ = ‖v - w‖ := by
        rw [← Finset.sum_mul, P.prob_sum s, one_mul]

/-- The affine policy-evaluation map at departure-state discount `β`:
the reward vector `c` plus, in each state, that state's own discounted
expected continuation. -/
def evalMap (β : S → ℝ≥0) (c v : S → ℝ) : S → ℝ :=
  fun s => c s + (β s : ℝ) * P.expect v s

theorem evalMap_apply (β : S → ℝ≥0) (c v : S → ℝ) (s : S) :
    P.evalMap β c v s = c s + (β s : ℝ) * P.expect v s :=
  rfl

theorem evalMap_sub_apply (β : S → ℝ≥0) (c v w : S → ℝ) (s : S) :
    P.evalMap β c v s - P.evalMap β c w s =
      (β s : ℝ) * (P.expect v s - P.expect w s) := by
  rw [evalMap_apply, evalMap_apply]
  ring

theorem norm_evalMap_sub_le (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (c v w : S → ℝ) :
    ‖P.evalMap β c v - P.evalMap β c w‖ ≤ (b : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg b.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖P.evalMap β c v s - P.evalMap β c w s‖ ≤ (b : ℝ) * ‖v - w‖
  rw [evalMap_sub_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (β s).coe_nonneg]
  refine (mul_le_mul_of_nonneg_left (P.abs_expect_sub_le_norm v w s)
    (β s).coe_nonneg).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb s) (norm_nonneg _)

/-- The evaluation map contracts whenever the departure-state discounts
are uniformly bounded by some `b < 1`. -/
theorem evalMap_contractingWith (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) (c : S → ℝ) :
    ContractingWith b (P.evalMap β c) :=
  ⟨hb1, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using P.norm_evalMap_sub_le β hb c v w⟩

/-- The value of a reward vector under the kernel at departure-state
discount: the unique fixed point of the evaluation map.  This is the
fixed-point convention for policy value used throughout this lane
(cf. `FiniteMarkovDecisionProblem.policyValue`). -/
noncomputable def valueOf (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) (c : S → ℝ) : S → ℝ :=
  ContractingWith.fixedPoint (P.evalMap β c)
    (P.evalMap_contractingWith β hb hb1 c)

theorem evalMap_valueOf (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) (c : S → ℝ) :
    P.evalMap β c (P.valueOf β hb hb1 c) = P.valueOf β hb hb1 c :=
  (P.evalMap_contractingWith β hb hb1 c).fixedPoint_isFixedPt

theorem eq_valueOf (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (c : S → ℝ) {v : S → ℝ} (hv : P.evalMap β c v = v) :
    v = P.valueOf β hb hb1 c :=
  (P.evalMap_contractingWith β hb hb1 c).fixedPoint_unique hv

/-- The one-step expected shaping payment of a transition-indexed shaping
function `F` in state `s`: the kernel average of the payments `F s s'`
over the arrival state. -/
def shapingMean (F : S → S → ℝ) (s : S) : ℝ :=
  P.expect (F s) s

end StochasticKernel

/-- A shaping function is a *departure-state potential difference* when
some potential `Φ` reproduces it pointwise as the discounted potential
gain minus the departure potential. -/
def IsPotentialDifference (β : S → ℝ≥0) (Φ : S → ℝ) (F : S → S → ℝ) :
    Prop :=
  ∀ s s', F s s' = (β s : ℝ) * Φ s' - Φ s

namespace StochasticKernel

variable (P : StochasticKernel S)

theorem shapingMean_eq_of_isPotentialDifference (β : S → ℝ≥0)
    {Φ : S → ℝ} {F : S → S → ℝ} (hF : IsPotentialDifference β Φ F) (s : S) :
    P.shapingMean F s = (β s : ℝ) * P.expect Φ s - Φ s := by
  change P.expect (F s) s = (β s : ℝ) * P.expect Φ s - Φ s
  rw [expect_apply, expect_apply]
  calc ∑ s', P.prob s s' * F s s'
      = ∑ s', ((β s : ℝ) * (P.prob s s' * Φ s') - P.prob s s' * Φ s) :=
        Finset.sum_congr rfl fun s' _ => by rw [hF s s']; ring
    _ = (β s : ℝ) * (∑ s', P.prob s s' * Φ s') - Φ s := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          P.prob_sum s, one_mul]

/-- Sufficiency: a potential difference shifts the value of every reward
vector by exactly the potential, under this kernel. -/
theorem valueOf_shaped_eq_sub (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) (c : S → ℝ) :
    P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
      P.valueOf β hb hb1 c - Φ := by
  symm
  apply P.eq_valueOf β hb hb1
  funext s
  have hV := congrFun (P.evalMap_valueOf β hb hb1 c) s
  rw [evalMap_apply] at hV
  rw [evalMap_apply]
  simp only [Pi.sub_apply]
  rw [P.shapingMean_eq_of_isPotentialDifference β hF s, P.expect_sub]
  linarith

/-- The averaged identity extracted from a value shift: if one fixed `Φ`
shifts this kernel's value of every reward vector, then the expected
shaping payment in each state is already the potential difference of the
expected potential. -/
theorem shapingMean_eq_of_forall_valueOf_shaped (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (h : ∀ c : S → ℝ, P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
      P.valueOf β hb hb1 c - Φ) (s : S) :
    P.shapingMean F s = (β s : ℝ) * P.expect Φ s - Φ s := by
  have hfun := h (0 : S → ℝ)
  have hV := congrFun (P.evalMap_valueOf β hb hb1 (0 : S → ℝ)) s
  have hV' := congrFun (P.evalMap_valueOf β hb hb1
    (fun s => (0 : S → ℝ) s + P.shapingMean F s)) s
  have hshift := congrFun hfun s
  have hexp : P.expect (P.valueOf β hb hb1
        (fun s => (0 : S → ℝ) s + P.shapingMean F s)) s =
      P.expect (P.valueOf β hb hb1 (0 : S → ℝ)) s - P.expect Φ s := by
    rw [hfun]
    exact P.expect_sub _ _ s
  rw [evalMap_apply] at hV hV'
  simp only [Pi.zero_apply, Pi.sub_apply, zero_add] at hV hV' hshift hexp
  have hexp' : (β s : ℝ) * P.expect (P.valueOf β hb hb1
        (fun s => P.shapingMean F s)) s =
      (β s : ℝ) * P.expect (P.valueOf β hb hb1 (0 : S → ℝ)) s -
        (β s : ℝ) * P.expect Φ s := by
    rw [hexp]
    ring
  linarith

/-- The test kernel that jumps deterministically to `s'₀` from `s₀` and
self-loops elsewhere: it isolates a single transition. -/
def dirac [DecidableEq S] (s₀ s'₀ : S) : StochasticKernel S where
  prob := fun s s' =>
    if s = s₀ then (if s' = s'₀ then 1 else 0) else (if s' = s then 1 else 0)
  prob_nonneg := by
    intro s s'
    split_ifs <;> norm_num
  prob_sum := by
    intro s
    by_cases hs : s = s₀ <;> simp [hs, Finset.sum_ite_eq', Finset.mem_univ]

theorem expect_dirac_apply [DecidableEq S] (s₀ s'₀ : S) (v : S → ℝ) :
    (dirac s₀ s'₀).expect v s₀ = v s'₀ := by
  rw [expect_apply]
  have hterm : ∀ s' : S, (dirac s₀ s'₀).prob s₀ s' * v s' =
      if s' = s'₀ then v s' else 0 := by
    intro s'
    by_cases hs' : s' = s'₀ <;> simp [dirac, hs']
  rw [Finset.sum_congr rfl (fun s' _ => hterm s'), Finset.sum_ite_eq']
  simp

theorem shapingMean_dirac_apply [DecidableEq S] (s₀ s'₀ : S)
    (F : S → S → ℝ) :
    (dirac s₀ s'₀).shapingMean F s₀ = F s₀ s'₀ :=
  expect_dirac_apply s₀ s'₀ (F s₀)

/-- Necessity: if one fixed `Φ` shifts the value of every reward vector
under *every* kernel, then `F` is the potential difference of `Φ`.  The
Dirac kernel at `(s₀, s'₀)` turns the averaged identity back into the
pointwise one. -/
theorem isPotentialDifference_of_forall_valueOf_shaped (β : S → ℝ≥0)
    {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (h : ∀ (P : StochasticKernel S) (c : S → ℝ),
      P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
        P.valueOf β hb hb1 c - Φ) :
    IsPotentialDifference β Φ F := by
  classical
  intro s₀ s'₀
  have key := (dirac s₀ s'₀).shapingMean_eq_of_forall_valueOf_shaped β hb hb1
    (h (dirac s₀ s'₀)) s₀
  rwa [shapingMean_dirac_apply, expect_dirac_apply] at key

/-- **Value-shift characterization of potential-based shaping.**  At
departure-state discount `β` (uniformly bounded below `1`), a shaping
function is the potential difference of `Φ` if and only if it shifts the
value of every reward vector under every stochastic kernel by exactly
`Φ`. -/
theorem valueOf_shaped_eq_sub_iff (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) (Φ : S → ℝ) (F : S → S → ℝ) :
    (∀ (P : StochasticKernel S) (c : S → ℝ),
        P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) =
          P.valueOf β hb hb1 c - Φ) ↔
      IsPotentialDifference β Φ F :=
  ⟨fun h => isPotentialDifference_of_forall_valueOf_shaped β hb hb1 h,
   fun hF P c => P.valueOf_shaped_eq_sub β hb hb1 hF c⟩

/-- Pairwise value differences between any two kernels are exactly
invariant under potential-based shaping: shaping shifts both values by
the same `Φ`.  In particular the optimal-policy set of any problem whose
policies induce these kernels is preserved. -/
theorem valueOf_shaped_sub_eq (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) (Q : StochasticKernel S) (c : S → ℝ) :
    P.valueOf β hb hb1 (fun s => c s + P.shapingMean F s) -
        Q.valueOf β hb hb1 (fun s => c s + Q.shapingMean F s) =
      P.valueOf β hb hb1 c - Q.valueOf β hb hb1 c := by
  rw [P.valueOf_shaped_eq_sub β hb hb1 hF, Q.valueOf_shaped_eq_sub β hb hb1 hF]
  funext s
  simp only [Pi.sub_apply]
  ring

end StochasticKernel

variable {A : Type*}

/-- The stochastic kernel induced by a stationary policy in a finite
Markov decision problem: row `(s, s')` is the problem's transition
probability under the policy's action. -/
def FiniteMarkovDecisionProblem.stochasticKernel
    (D : FiniteMarkovDecisionProblem S A) (π : S → A) : StochasticKernel S where
  prob := fun s s' => D.transitionProb s (π s) s'
  prob_nonneg := fun s s' => D.transitionProb_nonneg s (π s) s'
  prob_sum := fun s => D.transitionProb_sum s (π s)

theorem FiniteMarkovDecisionProblem.shapingMean_stochasticKernel
    (D : FiniteMarkovDecisionProblem S A) (π : S → A) (F : S → S → ℝ)
    (s : S) :
    (D.stochasticKernel π).shapingMean F s =
      D.expectedContinuation (F s) s (π s) :=
  rfl

/-- Potential-based shaping shifts the departure-state-discount value of
every stationary policy in a finite Markov decision problem by exactly
the potential: the kernel-level characterization, transported to the
problem's native expectation. -/
theorem FiniteMarkovDecisionProblem.valueOf_policy_shaped_eq_sub
    (D : FiniteMarkovDecisionProblem S A) (π : S → A) (β : S → ℝ≥0)
    {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) (r : S → ℝ) :
    (D.stochasticKernel π).valueOf β hb hb1
        (fun s => r s + D.expectedContinuation (F s) s (π s)) =
      (D.stochasticKernel π).valueOf β hb hb1 r - Φ := by
  have h := (D.stochasticKernel π).valueOf_shaped_eq_sub β hb hb1 hF r
  simpa only [D.shapingMean_stochasticKernel] using h

end MathEconLib.DynamicProgramming
