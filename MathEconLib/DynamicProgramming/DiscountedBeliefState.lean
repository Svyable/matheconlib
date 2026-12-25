/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.RobustBeliefState
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discounted infinite-horizon limit of the posterior-state recursion

For a discount factor `β < 1` and bounded rewards, the finite-horizon posterior-state values
`beliefValue β n b` of `BeliefState` converge geometrically to a limit `beliefLimit β b`. This
file proves that the limit is the unique bounded fixed point of the posterior-state Bellman
operator, which is a `β`-contraction in the sup gap on beliefs, and that it is the optimal
infinite-horizon discounted value over **all** feasible history-dependent behavior policies.
A deterministic stationary policy that reads only the current posterior attains it exactly.

## Main statements

* `abs_bellman_sub_le`: the posterior-state Bellman operator contracts every uniform gap
  between value functions by the factor `β`.
* `eq_of_bellman_fixed`: two bounded fixed points of the operator are equal.
* `abs_beliefValue_sub_beliefLimit_le`: the finite-horizon value is within
  `R β^n / (1 - β)` of the limit.
* `bellman_beliefLimit`: the limit is a fixed point of the operator.
* `policyLimit_le_beliefLimit`: no feasible history-dependent behavior policy earns more than
  the limit over the infinite horizon.
* `policyLimit_stationaryPosteriorPolicy`: the stationary posterior-feedback policy greedy
  against the limit earns exactly the limit.
* `isGreatest_beliefLimit`: the limit is the exact optimum over history-dependent policies.
* `beliefLimit_sub_policyValue_posteriorPolicy_le`: the horizon-`N` posterior policy of
  `BeliefState` is `R β^N / (1 - β)`-optimal for the infinite-horizon value over its horizon.

## Method

The contraction is a one-line estimate on maxima over the finite menu. Geometric increments
`R β^n` give the limit and its rate through `cauchySeq_of_le_geometric`. For the stationary
policy, the one-step identity `expect_policyValue_succ_of_pure` writes the policy's value from a
posterior as reward plus discounted continuation from the next posterior, and the fixed-point
identity gives the same split for the limit, so the error shrinks by `β` every period.

## References

* Karl J. Åström (1965), *Optimal control of Markov processes with incomplete state
  information*, J. Math. Anal. Appl. 10, 174–205.
  <https://doi.org/10.1016/0022-247X(65)90154-X>. Belief-state reduction.
* David Blackwell (1965), *Discounted dynamic programming*, Ann. Math. Statist. 36, 226–235.
  <https://doi.org/10.1214/aoms/1177700285>. Contraction and stationary optimal policies.

## Tags

partially observed Markov decision process, belief state, discounting, contraction,
stationary policy
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal Filter Topology

namespace MathEconLib.DynamicProgramming.BeliefState

/-- Two maxima over the same finite menu differ by at most the largest pointwise gap. -/
theorem abs_sup'_sub_sup'_le {A : Type*} (s : Finset A) (H : s.Nonempty) (f g : A → ℝ) {c : ℝ}
    (hc : ∀ a ∈ s, |f a - g a| ≤ c) : |s.sup' H f - s.sup' H g| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have h1 := (abs_sub_le_iff.mp (hc a ha)).1
    have h2 : g a ≤ s.sup' H g := Finset.le_sup' g ha
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have h1 := (abs_sub_le_iff.mp (hc a ha)).2
    have h2 : f a ≤ s.sup' H f := Finset.le_sup' f ha
    linarith

/-- A maximum over a finite menu is bounded by a pointwise bound. -/
theorem abs_sup'_le {A : Type*} (s : Finset A) (H : s.Nonempty) (f : A → ℝ) {c : ℝ}
    (hc : ∀ a ∈ s, |f a| ≤ c) : |s.sup' H f| ≤ c := by
  have h := abs_sup'_sub_sup'_le s H f (fun _ ↦ 0) (c := c) fun a ha ↦ by simpa using hc a ha
  rwa [Finset.sup'_const, sub_zero] at h

private theorem abs_sum_pmf_mul_le' {I : Type*} [Fintype I] (d : FinDist I) {g : I → ℝ}
    {c : ℝ} (hg : ∀ i, |g i| ≤ c) : |∑ i, d.pmf i * g i| ≤ c := by
  calc |∑ i, d.pmf i * g i| ≤ ∑ i, |d.pmf i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d.pmf i * c := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (d.nonneg i)]
        exact mul_le_mul_of_nonneg_left (hg i) (d.nonneg i)
    _ = c := by rw [← Finset.sum_mul, d.sum_one, one_mul]

/-- If a gap is at most `C r^n` for every `n` with `0 ≤ r < 1`, it vanishes. -/
theorem eq_of_abs_sub_le_pow {x y C r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ n : ℕ, |x - y| ≤ C * r ^ n) : x = y := by
  have ht : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C
  have h0 : |x - y| ≤ 0 := ge_of_tendsto' ht h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

variable {X A Y : Type*} [Fintype X] [Fintype Y]

namespace Model

variable (P : Model X A Y) (β : ℝ≥0)

/-! ### The posterior-state Bellman operator -/

/-- Action value of a value function `f` on beliefs. -/
def bellmanQ (f : FinDist X → ℝ) (b : FinDist X) (a : A) : ℝ :=
  b.expect (fun x ↦ P.reward x a) +
    (β : ℝ) * ∑ y, (P.signalLaw b a).pmf y * f (P.posterior b a y)

/-- The posterior-state Bellman operator. -/
def bellman (f : FinDist X → ℝ) (b : FinDist X) : ℝ :=
  P.menu.sup' P.available (P.bellmanQ β f b)

theorem beliefValue_succ_eq_bellman (n : ℕ) :
    P.beliefValue β (n + 1) = P.bellman β (P.beliefValue β n) := by
  funext b
  rfl

/-- **Contraction.** The Bellman operator shrinks every uniform gap by the factor `β`. -/
theorem abs_bellman_sub_le {f g : FinDist X → ℝ} {c : ℝ} (hfg : ∀ b, |f b - g b| ≤ c)
    (b : FinDist X) : |P.bellman β f b - P.bellman β g b| ≤ β * c := by
  unfold bellman
  refine abs_sup'_sub_sup'_le P.menu P.available _ _ fun a _ ↦ ?_
  rw [bellmanQ, bellmanQ, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le' _ fun y ↦ hfg _) β.coe_nonneg

theorem reward_bound_nonneg {R : ℝ} (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (b : FinDist X) : 0 ≤ R := by
  obtain ⟨x, -⟩ := b.exists_pmf_pos
  obtain ⟨a, ha⟩ := P.available
  exact (abs_nonneg _).trans (hR x a ha)

theorem abs_bellman_le {R : ℝ} (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    {f : FinDist X → ℝ} {c : ℝ} (hf : ∀ b, |f b| ≤ c) (b : FinDist X) :
    |P.bellman β f b| ≤ R + β * c := by
  unfold bellman
  refine abs_sup'_le P.menu P.available _ fun a ha ↦ ?_
  have hE : |b.expect fun x ↦ P.reward x a| ≤ R := by
    rw [FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    exact abs_sum_pmf_mul_le' b fun x ↦ hR x a ha
  have hS : |(β : ℝ) * ∑ y, (P.signalLaw b a).pmf y * f (P.posterior b a y)| ≤ β * c := by
    rw [abs_mul, abs_of_nonneg β.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le' _ fun y ↦ hf _) β.coe_nonneg
  have h1 := abs_le.mp hE
  have h2 := abs_le.mp hS
  rw [bellmanQ, abs_le]
  constructor <;> linarith

/-- **Uniqueness.** Two bounded fixed points of the Bellman operator are equal. -/
theorem eq_of_bellman_fixed (hβ : (β : ℝ) < 1) {f g : FinDist X → ℝ}
    (hf : P.bellman β f = f) (hg : P.bellman β g = g) {c : ℝ} (hc : ∀ b, |f b - g b| ≤ c) :
    f = g := by
  have key : ∀ n : ℕ, ∀ b, |f b - g b| ≤ c * (β : ℝ) ^ n := by
    intro n
    induction n with
    | zero => intro b; simpa using hc b
    | succ n ih =>
      intro b
      have h := P.abs_bellman_sub_le β ih b
      rw [hf, hg] at h
      exact h.trans (le_of_eq (by ring))
  funext b
  exact eq_of_abs_sub_le_pow β.coe_nonneg hβ fun n ↦ key n b

/-! ### The limit and its rate -/

variable {R : ℝ}

theorem abs_beliefValue_le (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ)
    (b : FinDist X) : |P.beliefValue β n b| ≤ R * horizonWeight β n := by
  induction n generalizing b with
  | zero => simp [beliefValue, horizonWeight]
  | succ n ih =>
    rw [beliefValue_succ_eq_bellman, horizonWeight_succ]
    exact (P.abs_bellman_le β hR ih b).trans (le_of_eq (by ring))

/-- Consecutive horizons differ by at most `R β^n`. -/
theorem abs_beliefValue_succ_sub_le (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ)
    (b : FinDist X) : |P.beliefValue β (n + 1) b - P.beliefValue β n b| ≤ R * (β : ℝ) ^ n := by
  induction n generalizing b with
  | zero =>
    have h1 := P.abs_beliefValue_le β hR 1 b
    have hw : horizonWeight β 1 = 1 := by simp [horizonWeight]
    have h0 : P.beliefValue β 0 b = 0 := rfl
    rw [hw, mul_one] at h1
    rw [h0, sub_zero, pow_zero, mul_one]
    exact h1
  | succ n ih =>
    have h := P.abs_bellman_sub_le β (f := P.beliefValue β (n + 1)) (g := P.beliefValue β n) ih b
    exact h.trans (le_of_eq (by ring))

theorem dist_beliefValue_succ_le (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b : FinDist X)
    (n : ℕ) : dist (P.beliefValue β n b) (P.beliefValue β (n + 1) b) ≤ R * (β : ℝ) ^ n := by
  rw [Real.dist_eq, abs_sub_comm]
  exact P.abs_beliefValue_succ_sub_le β hR n b

/-- The infinite-horizon discounted value: the limit of the finite-horizon recursion. -/
def beliefLimit (b : FinDist X) : ℝ := limUnder atTop fun n ↦ P.beliefValue β n b

theorem tendsto_beliefValue (hβ : (β : ℝ) < 1) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (b : FinDist X) :
    Tendsto (fun n ↦ P.beliefValue β n b) atTop (𝓝 (P.beliefLimit β b)) :=
  (cauchySeq_of_le_geometric (β : ℝ) R hβ (P.dist_beliefValue_succ_le β hR b)).tendsto_limUnder

/-- **Rate.** The horizon-`n` value is within `R β^n / (1 - β)` of the limit. -/
theorem abs_beliefValue_sub_beliefLimit_le (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ) (b : FinDist X) :
    |P.beliefValue β n b - P.beliefLimit β b| ≤ R * (β : ℝ) ^ n / (1 - β) := by
  rw [← Real.dist_eq]
  exact dist_le_of_le_geometric_of_tendsto (β : ℝ) R hβ (P.dist_beliefValue_succ_le β hR b)
    (P.tendsto_beliefValue β hβ hR b) n

theorem abs_beliefLimit_le (hβ : (β : ℝ) < 1) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (b : FinDist X) : |P.beliefLimit β b| ≤ R * (1 - (β : ℝ))⁻¹ := by
  have ht := (continuous_abs.tendsto (P.beliefLimit β b)).comp (P.tendsto_beliefValue β hβ hR b)
  refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  change |P.beliefValue β n b| ≤ R * (1 - (β : ℝ))⁻¹
  exact (P.abs_beliefValue_le β hR n b).trans
    (mul_le_mul_of_nonneg_left (horizonWeight_le β hβ n) (P.reward_bound_nonneg hR b))

/-- **Fixed point.** The limit solves the posterior-state Bellman equation. -/
theorem bellman_beliefLimit (hβ : (β : ℝ) < 1) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (b : FinDist X) : P.bellman β (P.beliefLimit β) b = P.beliefLimit β b := by
  refine eq_of_abs_sub_le_pow (C := 2 * (R * (1 - (β : ℝ))⁻¹) * β) β.coe_nonneg hβ fun n ↦ ?_
  have h1 := P.abs_bellman_sub_le β (f := P.beliefLimit β) (g := P.beliefValue β n)
    (c := R * (β : ℝ) ^ n / (1 - β)) (fun b' ↦ by
      rw [abs_sub_comm]
      exact P.abs_beliefValue_sub_beliefLimit_le β hβ hR n b') b
  have h2 := P.abs_beliefValue_sub_beliefLimit_le β hβ hR (n + 1) b
  rw [beliefValue_succ_eq_bellman] at h2
  have h3 := abs_sub_le (P.bellman β (P.beliefLimit β) b) (P.bellman β (P.beliefValue β n) b)
    (P.beliefLimit β b)
  refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-! ### Infinite-horizon values of history-dependent policies -/

/-- Consecutive horizons of a feasible policy differ by at most `R β^n`. -/
theorem abs_policyValue_succ_sub_le [Fintype A] (σ : List (A × Y) → FinDist A)
    (hσ : P.Feasible σ) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ) :
    ∀ (h : List (A × Y)) (x : X),
      |P.policyValue β σ (n + 1) h x - P.policyValue β σ n h x| ≤ R * (β : ℝ) ^ n := by
  induction n with
  | zero =>
    intro h x
    have h1 := P.abs_policyValue_le β σ hσ hR 1 h x
    have hw : horizonWeight β 1 = 1 := by simp [horizonWeight]
    have h0 : P.policyValue β σ 0 h x = 0 := rfl
    rw [hw, mul_one] at h1
    rw [h0, sub_zero, pow_zero, mul_one]
    exact h1
  | succ n ih =>
    intro h x
    have e : P.policyValue β σ (n + 1 + 1) h x - P.policyValue β σ (n + 1) h x =
        ∑ a, (σ h).pmf a * ((β : ℝ) * ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y *
          (P.policyValue β σ (n + 1) (h ++ [(a, y)]) x' -
            P.policyValue β σ n (h ++ [(a, y)]) x')) := by
      rw [policyValue, policyValue, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine abs_sum_pmf_mul_le' (σ h) fun a ↦ ?_
    have hS := abs_sum_pmf_mul_le' (P.row x a) fun x' ↦
      abs_sum_pmf_mul_le' (P.signal a x') fun y ↦ ih (h ++ [(a, y)]) x'
    rw [abs_mul, abs_of_nonneg β.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hS β.coe_nonneg).trans (le_of_eq (by ring))

theorem dist_expect_policyValue_succ_le [Fintype A] (σ : List (A × Y) → FinDist A)
    (hσ : P.Feasible σ) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) (n : ℕ) :
    dist (b₀.expect (P.policyValue β σ n [])) (b₀.expect (P.policyValue β σ (n + 1) [])) ≤
      R * (β : ℝ) ^ n := by
  rw [Real.dist_eq, abs_sub_comm, FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  exact abs_sum_pmf_mul_le' b₀ fun x ↦ P.abs_policyValue_succ_sub_le β σ hσ hR n [] x

/-- Infinite-horizon expected discounted value of a policy from the prior `b₀`. -/
def policyLimit [Fintype A] (σ : List (A × Y) → FinDist A) (b₀ : FinDist X) : ℝ :=
  limUnder atTop fun n ↦ b₀.expect (P.policyValue β σ n [])

theorem tendsto_expect_policyValue [Fintype A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (σ : List (A × Y) → FinDist A)
    (hσ : P.Feasible σ) (b₀ : FinDist X) :
    Tendsto (fun n ↦ b₀.expect (P.policyValue β σ n [])) atTop
      (𝓝 (P.policyLimit β σ b₀)) :=
  (cauchySeq_of_le_geometric (β : ℝ) R hβ
    (P.dist_expect_policyValue_succ_le β σ hσ hR b₀)).tendsto_limUnder

/-- **Upper bound.** No feasible history-dependent behavior policy earns more than the limit over
the infinite horizon. -/
theorem policyLimit_le_beliefLimit [Fintype A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (σ : List (A × Y) → FinDist A)
    (hσ : P.Feasible σ) (b₀ : FinDist X) : P.policyLimit β σ b₀ ≤ P.beliefLimit β b₀ :=
  le_of_tendsto_of_tendsto' (P.tendsto_expect_policyValue β hβ hR σ hσ b₀)
    (P.tendsto_beliefValue β hβ hR b₀) fun n ↦ P.policyValue_le_beliefValue β σ hσ n b₀

/-! ### The stationary posterior policy -/

theorem beliefAlong_append (b₀ : FinDist X) (h : List (A × Y)) (a : A) (y : Y) :
    P.beliefAlong b₀ (h ++ [(a, y)]) = P.posterior (P.beliefAlong b₀ h) a y := by
  simp [beliefAlong, List.foldl_append]

/-- One step of a policy that plays `c` after `h`, written from a belief `b`: reward plus
discounted continuation from the Bayes posterior. -/
theorem expect_policyValue_succ_of_pure [Fintype A] [DecidableEq A]
    (σ : List (A × Y) → FinDist A) (n : ℕ) (h : List (A × Y)) (c : A)
    (hc : σ h = FinDist.pure c) (b : FinDist X) :
    b.expect (P.policyValue β σ (n + 1) h) =
      b.expect (fun x ↦ P.reward x c) + (β : ℝ) * ∑ y, (P.signalLaw b c).pmf y *
        (P.posterior b c y).expect (P.policyValue β σ n (h ++ [(c, y)])) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  rw [mass_policyValue_succ, hc]
  simp only [FinDist.pure_pmf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [joint_eq_smul_posterior]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- An action that is greedy against the limit at belief `b`. -/
def limitGreedy (b : FinDist X) : A :=
  Classical.choose
    (Finset.exists_max_image P.menu (P.bellmanQ β (P.beliefLimit β) b) P.available)

theorem limitGreedy_mem (b : FinDist X) : P.limitGreedy β b ∈ P.menu :=
  (Classical.choose_spec
    (Finset.exists_max_image P.menu (P.bellmanQ β (P.beliefLimit β) b) P.available)).1

theorem bellmanQ_limitGreedy (b : FinDist X) :
    P.bellmanQ β (P.beliefLimit β) b (P.limitGreedy β b) = P.bellman β (P.beliefLimit β) b := by
  have hs := Classical.choose_spec
    (Finset.exists_max_image P.menu (P.bellmanQ β (P.beliefLimit β) b) P.available)
  exact le_antisymm (Finset.le_sup' (P.bellmanQ β (P.beliefLimit β) b) hs.1)
    (Finset.sup'_le _ _ hs.2)

/-- The stationary posterior-feedback policy: after every history it plays an action greedy
against the limit at the current posterior. -/
def stationaryPosteriorPolicy [Fintype A] [DecidableEq A] (b₀ : FinDist X)
    (h : List (A × Y)) : FinDist A :=
  FinDist.pure (P.limitGreedy β (P.beliefAlong b₀ h))

theorem stationaryPosteriorPolicy_feasible [Fintype A] [DecidableEq A] (b₀ : FinDist X) :
    P.Feasible (P.stationaryPosteriorPolicy β b₀) := by
  intro h a ha
  refine FinDist.pure_pmf_of_ne fun he ↦ ha ?_
  rw [← he]
  exact P.limitGreedy_mem β _

/-- The stationary posterior policy's value from the current posterior is within
`R β^n / (1 - β)` of the limit after `n` periods, along every history. -/
theorem abs_expect_stationary_sub_le [Fintype A] [DecidableEq A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) (n : ℕ) :
    ∀ h : List (A × Y),
      |(P.beliefAlong b₀ h).expect (P.policyValue β (P.stationaryPosteriorPolicy β b₀) n h) -
        P.beliefLimit β (P.beliefAlong b₀ h)| ≤ R * (1 - (β : ℝ))⁻¹ * (β : ℝ) ^ n := by
  induction n with
  | zero =>
    intro h
    have h0 : (P.beliefAlong b₀ h).expect
        (P.policyValue β (P.stationaryPosteriorPolicy β b₀) 0 h) = 0 := by
      rw [FinDist.expect_eq_sum]
      simp [policyValue]
    rw [h0, zero_sub, abs_neg, pow_zero, mul_one]
    exact P.abs_beliefLimit_le β hβ hR _
  | succ n ih =>
    intro h
    obtain ⟨b, hb⟩ : ∃ b, P.beliefAlong b₀ h = b := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, P.limitGreedy β b = c := ⟨_, rfl⟩
    have hσ : P.stationaryPosteriorPolicy β b₀ h = FinDist.pure c := by
      rw [← hc, ← hb]
      rfl
    have hfix : P.beliefLimit β b = P.bellmanQ β (P.beliefLimit β) b c := by
      rw [← hc, bellmanQ_limitGreedy, P.bellman_beliefLimit β hβ hR b]
    rw [hb, P.expect_policyValue_succ_of_pure β _ n h c hσ b, hfix, bellmanQ,
      add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [abs_mul, abs_of_nonneg β.coe_nonneg]
    have hsum : |∑ y, (P.signalLaw b c).pmf y *
        ((P.posterior b c y).expect
            (P.policyValue β (P.stationaryPosteriorPolicy β b₀) n (h ++ [(c, y)])) -
          P.beliefLimit β (P.posterior b c y))| ≤ R * (1 - (β : ℝ))⁻¹ * (β : ℝ) ^ n := by
      refine abs_sum_pmf_mul_le' _ fun y ↦ ?_
      have := ih (h ++ [(c, y)])
      rwa [beliefAlong_append, hb] at this
    exact (mul_le_mul_of_nonneg_left hsum β.coe_nonneg).trans (le_of_eq (by ring))

theorem tendsto_expect_stationary [Fintype A] [DecidableEq A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) :
    Tendsto (fun n ↦ b₀.expect (P.policyValue β (P.stationaryPosteriorPolicy β b₀) n []))
      atTop (𝓝 (P.beliefLimit β b₀)) := by
  have hb : ∀ n, |b₀.expect (P.policyValue β (P.stationaryPosteriorPolicy β b₀) n []) -
      P.beliefLimit β b₀| ≤ R * (1 - (β : ℝ))⁻¹ * (β : ℝ) ^ n :=
    fun n ↦ P.abs_expect_stationary_sub_le β hβ hR b₀ n []
  have hK : Tendsto (fun n : ℕ ↦ R * (1 - (β : ℝ))⁻¹ * (β : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one β.coe_nonneg hβ).const_mul
      (R * (1 - (β : ℝ))⁻¹)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hK)
  rw [Real.norm_eq_abs]
  exact hb n

/-- **Stationary attainment.** The stationary posterior policy earns exactly the limit. -/
theorem policyLimit_stationaryPosteriorPolicy [Fintype A] [DecidableEq A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) :
    P.policyLimit β (P.stationaryPosteriorPolicy β b₀) b₀ = P.beliefLimit β b₀ :=
  tendsto_nhds_unique
    (P.tendsto_expect_policyValue β hβ hR _ (P.stationaryPosteriorPolicy_feasible β b₀) b₀)
    (P.tendsto_expect_stationary β hβ hR b₀)

/-- **Exact infinite-horizon equivalence.** Over all feasible history-dependent behavior
policies, the optimal infinite-horizon expected discounted value from the prior is the limit of
the posterior-state recursion, and a stationary posterior-feedback policy attains it. -/
theorem isGreatest_beliefLimit [Fintype A] (hβ : (β : ℝ) < 1)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (b₀ : FinDist X) :
    IsGreatest {v | ∃ σ : List (A × Y) → FinDist A, P.Feasible σ ∧ v = P.policyLimit β σ b₀}
      (P.beliefLimit β b₀) := by
  classical
  exact ⟨⟨P.stationaryPosteriorPolicy β b₀, P.stationaryPosteriorPolicy_feasible β b₀,
      (P.policyLimit_stationaryPosteriorPolicy β hβ hR b₀).symm⟩,
    fun v ⟨σ, hσ, hv⟩ ↦ by rw [hv]; exact P.policyLimit_le_beliefLimit β hβ hR σ hσ b₀⟩

/-- **Finite-horizon truncation.** The horizon-`N` posterior policy earns within
`R β^N / (1 - β)` of the infinite-horizon optimum over its own horizon. -/
theorem beliefLimit_sub_policyValue_posteriorPolicy_le [Fintype A] [DecidableEq A]
    (hβ : (β : ℝ) < 1) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (N : ℕ) (b₀ : FinDist X) :
    |P.beliefLimit β b₀ - b₀.expect (P.policyValue β (P.posteriorPolicy β N b₀) N [])| ≤
      R * (β : ℝ) ^ N / (1 - β) := by
  rw [P.policyValue_posteriorPolicy β N b₀, abs_sub_comm]
  exact P.abs_beliefValue_sub_beliefLimit_le β hβ hR N b₀

end Model

end MathEconLib.DynamicProgramming.BeliefState
