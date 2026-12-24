/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.EntropicCertaintyEquivalent
public import MathEconLib.Probability.FinDist.PathDivergence

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Dynamic exponential tilting of a finite-horizon path law

A finite-horizon adaptive reference process `p` draws, at each date `t`, the next outcome from
`p t h`, where `h` is the history so far. A trajectory earns a stage reward `r t h a` when `a` is
drawn after `h`, plus a terminal reward `g n h` at the horizon `n`. Write `R` for the accumulated
trajectory reward and `P = pathLaw p n` for the reference path law.

The **globally tilted path law** is the exponential tilt `Q* ∝ P · exp (-γ R)`. This file proves
that `Q*` is again the path law of an adaptive process: the **dynamic Gibbs kernel**

`q*_t(h, a) = p_t(h, a) · exp (-γ r_t(h, a)) · Z_{t+1}(h a) / Z_t(h)`,

where the positive partition functions are computed backwards from the horizon,

`Z_n(h) = exp (-γ g_n(h))`,  `Z_t(h) = ∑ a, p_t(h, a) · exp (-γ r_t(h, a)) · Z_{t+1}(h a)`.

The partition functions are stored in logarithmic form (`logPartition`), so their positivity is
automatic and each kernel is an exponential tilt of the reference row (`FinDist.tilt`). The
product of the kernels telescopes, and the root partition function is the exponential moment
`Z_0 = E_P[exp (-γ R)]`.

Then the **exact trajectory gap**: for every path law `Q` supported on `P`,

`E_Q R + KL(Q ‖ P) / γ = CE_γ(P, R) + KL(Q ‖ Q*) / γ`,

where `CE_γ(P, R) = -log Z_0 / γ` is the entropic certainty equivalent. When `Q` is itself the
path law of an adaptive process, the adaptive chain rule splits both divergences into expected
one-step divergences, so the gap is the sum over dates of the expected divergence of each row of
`Q` from the dynamic Gibbs kernel.

## Support and initial state

The dynamic Gibbs kernel has exactly the support of the reference row at every date and every
history (`support_gibbsKernel`), so the tilted path law has exactly the support of the reference
path law. The initial state is part of the reference process: the date-zero row `p 0` may depend
on it, and every statement holds for each such process. `markovKernel` specializes to a Markov
chain started at a fixed state `s₀`; there the partition functions depend only on the current
state (`logPartition_markov`) and the dynamic Gibbs kernel is Markov (`gibbsKernel_markov`).

## Discounting

Discounting enters only through the rewards: a discount factor `β` is incorporated by passing
`fun t h a ↦ β ^ t * r t h a` as the stage reward. The divergence terms are never discounted:
`KL(Q ‖ P)` is the undiscounted divergence of path laws.

## Main definitions

* `PathHistory.snoc`, `PathHistory.init`, `PathHistory.last`: Extend or split a history.
* `accReward`, `totalReward`: Accumulated stage reward and total trajectory reward.
* `logPartition`: Backward log-partition `log Z` with a given number of dates to go.
* `gibbsKernel`: The dynamic Gibbs kernel, a tilt of each reference row.
* `markovKernel`, `markovLogPartition`, `markovGibbsKernel`: The Markov specialization.

## Main statements

* `pathLaw_gibbsKernel`: **Dynamic Gibbs factorization.** The path law of the dynamic Gibbs
  kernel is the global exponential tilt of the reference path law.
* `exp_logPartition_root`: The root partition function is `E_P[exp (-γ R)]`.
* `gibbsKernel_pmf_of_lt`: The kernel formula `p · exp (-γ r) · Z_{t+1} / Z_t`.
* `support_gibbsKernel`, `support_pathLaw_gibbsKernel`: Exact support preservation.
* `expect_add_klDivReal_div_eq`: **Exact trajectory gap.**
* `trajectory_gap_stepwise`: The gap as a sum of expected one-step divergences from the dynamic
  Gibbs kernel.
* `logPartition_markov`, `gibbsKernel_markov`: Markov partition functions and kernels.

## Labels

Classical. The finite-horizon backward recursion for exponential tilting of a Markov path law
is the dynamic programming form of entropy duality: Donsker–Varadhan (1975), Fleming–Mitter
(1982) for the stochastic control reading, and the Doob `h`-transform for the kernel form. The
same recursion is the risk-sensitive Bellman equation of Howard–Matheson (1972) and Whittle
(1990), and the multiplier-preference recursion of Hansen–Sargent (2001). Proofs are written
directly on `FinDist` path laws. No novelty is claimed.

## References

* M. D. Donsker and S. R. S. Varadhan, Asymptotic evaluation of certain Markov process
  expectations for large time, I, *Comm. Pure Appl. Math.* 28 (1975).
* W. H. Fleming and S. K. Mitter, Optimal control and nonlinear filtering for nondegenerate
  diffusion processes, *Stochastics* 8 (1982).
* R. A. Howard and J. E. Matheson, Risk-sensitive Markov decision processes, *Management
  Science* 18 (1972).
* P. Whittle, *Risk-Sensitive Optimal Control*, Wiley, 1990.
* L. P. Hansen and T. J. Sargent, Robust control and model uncertainty, *American Economic
  Review* 91 (2001).

## Tags

exponential tilting, Gibbs measure, risk-sensitive control, entropic certainty equivalent,
Kullback–Leibler, path law, backward recursion, multiplier preferences
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.Decision

universe u

namespace MathEconLib.Probability.PathHistory

variable {A : ℕ → Type u}

/-- The empty history. -/
def nil : PathHistory A 0 := PUnit.unit

/-- Extend a history of length `t` by an outcome drawn at date `t`. -/
def snoc {t : ℕ} (h : PathHistory A t) (a : A t) : PathHistory A (t + 1) := (h, a)

/-- The first `t` outcomes of a history of length `t + 1`. -/
def init {t : ℕ} (x : PathHistory A (t + 1)) : PathHistory A t :=
  Prod.fst (α := PathHistory A t) (β := A t) x

/-- The outcome drawn at date `t` in a history of length `t + 1`. -/
def last {t : ℕ} (x : PathHistory A (t + 1)) : A t :=
  Prod.snd (α := PathHistory A t) (β := A t) x

@[simp] lemma init_snoc {t : ℕ} (h : PathHistory A t) (a : A t) : (h.snoc a).init = h := rfl

@[simp] lemma last_snoc {t : ℕ} (h : PathHistory A t) (a : A t) : (h.snoc a).last = a := rfl

@[simp] lemma snoc_init_last {t : ℕ} (x : PathHistory A (t + 1)) : x.init.snoc x.last = x := rfl

/-- Every history of length zero is the empty history. -/
lemma eq_nil (x : PathHistory A 0) : x = nil := rfl

end MathEconLib.Probability.PathHistory

namespace MathEconLib.DynamicProgramming

variable {A : ℕ → Type u} [∀ t, Fintype (A t)]

/-- One date of the path law: the mass of a history of length `t + 1` is the mass of its first
`t` outcomes times the probability of its last outcome. -/
lemma pathLaw_succ_pmf (p : ∀ t, PathHistory A t → FinDist (A t)) (t : ℕ)
    (x : PathHistory A (t + 1)) :
    (pathLaw p (t + 1)).pmf x = (pathLaw p t).pmf x.init * (p t x.init).pmf x.last :=
  rfl

/-! ### Rewards -/

/-- Accumulated stage reward along a history: `accReward r t h = ∑ s < t, r s h|s h_s`. -/
noncomputable def accReward (r : ∀ t, PathHistory A t → A t → ℝ) :
    ∀ t, PathHistory A t → ℝ
  | 0, _ => 0
  | t + 1, x => accReward r t x.init + r t x.init x.last

omit [∀ t, Fintype (A t)] in
@[simp] lemma accReward_zero (r : ∀ t, PathHistory A t → A t → ℝ) (x : PathHistory A 0) :
    accReward r 0 x = 0 :=
  rfl

omit [∀ t, Fintype (A t)] in
lemma accReward_succ (r : ∀ t, PathHistory A t → A t → ℝ) (t : ℕ)
    (x : PathHistory A (t + 1)) :
    accReward r (t + 1) x = accReward r t x.init + r t x.init x.last :=
  rfl

/-- Total reward of a history of length `n`: accumulated stage reward plus terminal reward
`g n`. Only `g n` enters; `g` is indexed by length so that the backward recursion can be stated
without casts. -/
noncomputable def totalReward (r : ∀ t, PathHistory A t → A t → ℝ)
    (g : ∀ t, PathHistory A t → ℝ) (n : ℕ) (x : PathHistory A n) : ℝ :=
  accReward r n x + g n x

/-! ### Backward partition functions -/

variable (γ : ℝ) (p : ∀ t, PathHistory A t → FinDist (A t))
  (r : ∀ t, PathHistory A t → A t → ℝ)
  (g : ∀ t, PathHistory A t → ℝ)

/-- Backward log-partition with `k` dates to go, at a history of length `t`:
`logPartition 0 t h = -γ g t h` and
`logPartition (k + 1) t h = log E_{p t h}[exp (-γ r t h a + logPartition k (t + 1) (h a))]`.
With horizon `n`, the partition function at date `t ≤ n` is
`Z_t = exp (logPartition (n - t) t)`. -/
noncomputable def logPartition : ℕ → ∀ t, PathHistory A t → ℝ
  | 0, t, h => -γ * g t h
  | k + 1, t, h => Real.log ((p t h).expect fun a ↦
      Real.exp (-γ * r t h a + logPartition k (t + 1) (h.snoc a)))

lemma logPartition_zero (t : ℕ) (h : PathHistory A t) :
    logPartition γ p r g 0 t h = -γ * g t h :=
  rfl

/-- The partition function satisfies the backward recursion
`Z = ∑ a, p a · exp (-γ r a) · Z_next(h a)`, in exponential form. -/
lemma exp_logPartition_succ (k t : ℕ) (h : PathHistory A t) :
    Real.exp (logPartition γ p r g (k + 1) t h) =
      (p t h).expect fun a ↦
        Real.exp (-γ * r t h a + logPartition γ p r g k (t + 1) (h.snoc a)) :=
  Real.exp_log (expect_exp_pos _ _)

/-- The dynamic Gibbs kernel with horizon `n`: at date `t`, the exponential tilt of the reference
row by `-γ r t h a + log Z_{t+1}(h a)`. After the horizon it is an irrelevant tilt of the
reference row. -/
noncomputable def gibbsKernel (n : ℕ) : ∀ t, PathHistory A t → FinDist (A t) :=
  fun t h ↦ (p t h).tilt fun a ↦
    -γ * r t h a + logPartition γ p r g (n - (t + 1)) (t + 1) (h.snoc a)

/-- **Dynamic Gibbs kernel formula.** Before the horizon,
`q*_t(h, a) = p_t(h, a) · exp (-γ r_t(h, a) + log Z_{t+1}(h a)) / Z_t(h)`. -/
lemma gibbsKernel_pmf_of_lt {n t : ℕ} (ht : t < n) (h : PathHistory A t) (a : A t) :
    (gibbsKernel γ p r g n t h).pmf a =
      (p t h).pmf a *
          Real.exp (-γ * r t h a + logPartition γ p r g (n - (t + 1)) (t + 1) (h.snoc a)) /
        Real.exp (logPartition γ p r g (n - t) t h) := by
  have hk : n - t = n - (t + 1) + 1 := by omega
  rw [hk, exp_logPartition_succ]
  rfl

/-- **Exact support preservation.** The dynamic Gibbs kernel charges exactly the outcomes that
the reference row charges, at every date and every history. -/
lemma support_gibbsKernel (n t : ℕ) (h : PathHistory A t) :
    (gibbsKernel γ p r g n t h).support = (p t h).support :=
  support_tilt _ _

/-- **Telescoping.** Up to the horizon, the path law of the dynamic Gibbs kernel times the root
partition function is the reference path law times `exp (-γ accReward) · Z_m`. -/
theorem pathLaw_gibbsKernel_mul {n m : ℕ} (hm : m ≤ n) (x : PathHistory A m) :
    (pathLaw (gibbsKernel γ p r g n) m).pmf x *
        Real.exp (logPartition γ p r g n 0 PathHistory.nil) =
      (pathLaw p m).pmf x *
        Real.exp (-γ * accReward r m x + logPartition γ p r g (n - m) m x) := by
  induction m with
  | zero =>
    rw [PathHistory.eq_nil x, accReward_zero, mul_zero, zero_add, Nat.sub_zero]
    rfl
  | succ m ih =>
    have hm' : m < n := by omega
    have key := ih (by omega) x.init
    rw [pathLaw_succ_pmf, pathLaw_succ_pmf, gibbsKernel_pmf_of_lt γ p r g hm',
      PathHistory.snoc_init_last, accReward_succ]
    set E1 := Real.exp (-γ * accReward r m x.init)
    set E2 := Real.exp (logPartition γ p r g (n - m) m x.init)
    set E3 := Real.exp (-γ * r m x.init x.last + logPartition γ p r g (n - (m + 1)) (m + 1) x)
    have e1 : Real.exp (-γ * accReward r m x.init + logPartition γ p r g (n - m) m x.init) =
        E1 * E2 := Real.exp_add _ _
    have e2 : Real.exp (-γ * (accReward r m x.init + r m x.init x.last) +
        logPartition γ p r g (n - (m + 1)) (m + 1) x) = E1 * E3 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1] at key
    have hE2 : E2 ≠ 0 := (Real.exp_pos _).ne'
    rw [e2]
    calc (pathLaw (gibbsKernel γ p r g n) m).pmf x.init *
            ((p m x.init).pmf x.last * E3 / E2) *
            Real.exp (logPartition γ p r g n 0 PathHistory.nil)
        = ((pathLaw (gibbsKernel γ p r g n) m).pmf x.init *
            Real.exp (logPartition γ p r g n 0 PathHistory.nil)) *
            ((p m x.init).pmf x.last * E3 / E2) := by ring
      _ = (pathLaw p m).pmf x.init * (E1 * E2) * ((p m x.init).pmf x.last * E3 / E2) := by
          rw [key]
      _ = (pathLaw p m).pmf x.init * (p m x.init).pmf x.last * (E1 * E3) * (E2 / E2) := by ring
      _ = (pathLaw p m).pmf x.init * (p m x.init).pmf x.last * (E1 * E3) := by
          rw [div_self hE2, mul_one]

/-- At the horizon, the telescoped product is the reference mass times `exp (-γ R)`. -/
lemma pathLaw_gibbsKernel_mul_exp (n : ℕ) (x : PathHistory A n) :
    (pathLaw (gibbsKernel γ p r g n) n).pmf x *
        Real.exp (logPartition γ p r g n 0 PathHistory.nil) =
      (pathLaw p n).pmf x * Real.exp (-γ * totalReward r g n x) := by
  rw [pathLaw_gibbsKernel_mul γ p r g (le_refl n) x, Nat.sub_self, logPartition_zero]
  congr 2
  rw [totalReward]
  ring

/-- **Root partition function.** `Z_0 = E_P[exp (-γ R)]`. -/
theorem exp_logPartition_root (n : ℕ) :
    Real.exp (logPartition γ p r g n 0 PathHistory.nil) =
      (pathLaw p n).expect fun x ↦ Real.exp (-γ * totalReward r g n x) := by
  rw [expect_eq_sum]
  calc Real.exp (logPartition γ p r g n 0 PathHistory.nil)
      = (∑ x, (pathLaw (gibbsKernel γ p r g n) n).pmf x) *
          Real.exp (logPartition γ p r g n 0 PathHistory.nil) := by
        rw [(pathLaw (gibbsKernel γ p r g n) n).sum_one, one_mul]
    _ = ∑ x, (pathLaw (gibbsKernel γ p r g n) n).pmf x *
          Real.exp (logPartition γ p r g n 0 PathHistory.nil) := by
        rw [Finset.sum_mul]
    _ = ∑ x, (pathLaw p n).pmf x • Real.exp (-γ * totalReward r g n x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [smul_eq_mul]
          exact pathLaw_gibbsKernel_mul_exp γ p r g n x

/-- **Dynamic Gibbs factorization.** The globally tilted path law `Q* ∝ P · exp (-γ R)` is the
path law of the dynamic Gibbs kernel. -/
theorem pathLaw_gibbsKernel (n : ℕ) :
    pathLaw (gibbsKernel γ p r g n) n =
      (pathLaw p n).tilt fun x ↦ -γ * totalReward r g n x := by
  refine FinDist.ext _ _ fun x ↦ ?_
  rw [tilt_pmf, ← exp_logPartition_root, eq_div_iff (Real.exp_pos _).ne']
  exact pathLaw_gibbsKernel_mul_exp γ p r g n x

/-- The tilted path law has exactly the support of the reference path law. -/
lemma support_pathLaw_gibbsKernel (n : ℕ) :
    (pathLaw (gibbsKernel γ p r g n) n).support = (pathLaw p n).support := by
  rw [pathLaw_gibbsKernel]
  exact support_tilt _ _

/-- The root log-partition is `-γ` times the entropic certainty equivalent of the trajectory
reward under the reference path law. -/
lemma logPartition_root_eq_entropicCE {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    logPartition γ p r g n 0 PathHistory.nil =
      -γ * entropicCE γ (pathLaw p n) (totalReward r g n) := by
  rw [entropicCE, ← exp_logPartition_root, Real.log_exp, neg_div, neg_mul_neg,
    mul_div_cancel₀ _ hγ]

/-! ### Exact trajectory gap -/

/-- Divergence from the dynamic Gibbs path law, as a change of measure:
`KL(Q ‖ Q*) = KL(Q ‖ P) + γ E_Q R + log Z_0`. -/
theorem klDivReal_pathLaw_gibbsKernel (n : ℕ) {Q : FinDist (PathHistory A n)}
    (hQ : Q.support ⊆ (pathLaw p n).support) :
    klDivReal Q (pathLaw (gibbsKernel γ p r g n) n)
        (hQ.trans_eq (support_pathLaw_gibbsKernel γ p r g n).symm) =
      klDivReal Q (pathLaw p n) hQ + γ * Q.expect (totalReward r g n) +
        logPartition γ p r g n 0 PathHistory.nil := by
  have hKL : klDivReal Q ((pathLaw p n).tilt fun x ↦ -γ * totalReward r g n x)
        (support_subset_tilt hQ _) =
      klDivReal Q (pathLaw p n) hQ - Q.expect (fun x ↦ -γ * totalReward r g n x) +
        Real.log ((pathLaw p n).expect fun x ↦ Real.exp (-γ * totalReward r g n x)) :=
    klDivReal_tilt hQ _
  have hexp : Q.expect (fun x ↦ -γ * totalReward r g n x) =
      -γ * Q.expect (totalReward r g n) :=
    Q.expect_smul (-γ) (totalReward r g n)
  have hcongr : ∀ (d : FinDist (PathHistory A n))
      (hd : d = (pathLaw p n).tilt fun x ↦ -γ * totalReward r g n x)
      (h : Q.support ⊆ d.support),
      klDivReal Q d h = klDivReal Q ((pathLaw p n).tilt fun x ↦ -γ * totalReward r g n x)
        (support_subset_tilt hQ _) := by
    rintro d rfl h
    rfl
  rw [hcongr _ (pathLaw_gibbsKernel γ p r g n), hKL, hexp, ← exp_logPartition_root,
    Real.log_exp]
  ring

/-- **Exact trajectory gap.** For every path law `Q` supported on the reference path law and
every `γ > 0`, `E_Q R + KL(Q ‖ P) / γ = CE_γ(P, R) + KL(Q ‖ Q*) / γ`, where `Q*` is the
dynamic
Gibbs path law. -/
theorem expect_add_klDivReal_div_eq {γ : ℝ} (hγ : 0 < γ) (n : ℕ)
    {Q : FinDist (PathHistory A n)}
    (hQ : Q.support ⊆ (pathLaw p n).support) :
    Q.expect (totalReward r g n) + klDivReal Q (pathLaw p n) hQ / γ =
      entropicCE γ (pathLaw p n) (totalReward r g n) +
        klDivReal Q (pathLaw (gibbsKernel γ p r g n) n)
          (hQ.trans_eq (support_pathLaw_gibbsKernel γ p r g n).symm) / γ := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ0
  rw [klDivReal_pathLaw_gibbsKernel γ p r g n hQ, logPartition_root_eq_entropicCE p r g hγ0 n]
  linear_combination (-Q.expect (totalReward r g n) +
    entropicCE γ (pathLaw p n) (totalReward r g n)) * hinv

/-- **Stepwise trajectory gap.** If `Q` is the path law of an adaptive process `q` supported on
the reference path law, then
`E_Q R + (1/γ) ∑ t < n, E_Q[KL(q_t ‖ p_t)]` equals
`CE_γ(P, R) + (1/γ) ∑ t < n, E_Q[KL(q_t ‖ q*_t)]`:
the gap is the expected divergence of each row of `q` from the dynamic Gibbs kernel. -/
theorem trajectory_gap_stepwise {γ : ℝ} (hγ : 0 < γ) (n : ℕ)
    (q : ∀ t, PathHistory A t → FinDist (A t))
    (hq : (pathLaw q n).support ⊆ (pathLaw p n).support) :
    (pathLaw q n).expect (totalReward r g n) +
        (∑ t ∈ Finset.range n,
          (pathLaw q t).expect fun x ↦ (klDiv (q t x) (p t x)).toReal) / γ =
      entropicCE γ (pathLaw p n) (totalReward r g n) +
        (∑ t ∈ Finset.range n,
          (pathLaw q t).expect fun x ↦
            (klDiv (q t x) (gibbsKernel γ p r g n t x)).toReal) / γ := by
  have hq' : (pathLaw q n).support ⊆ (pathLaw (gibbsKernel γ p r g n) n).support :=
    hq.trans_eq (support_pathLaw_gibbsKernel γ p r g n).symm
  rw [← klDivReal_pathLaw q p n hq, ← klDivReal_pathLaw q (gibbsKernel γ p r g n) n hq']
  exact expect_add_klDivReal_div_eq p r g hγ n hq

/-! ### Markov specialization -/

section Markov

variable {S : Type u} [Fintype S]

/-- The current state after a history of a chain started at `s₀`. -/
def lastState (s₀ : S) : ∀ t, PathHistory (fun _ ↦ S) t → S
  | 0, _ => s₀
  | _ + 1, x => x.last

omit [Fintype S] in
@[simp] lemma lastState_snoc (s₀ : S) (t : ℕ) (h : PathHistory (fun _ ↦ S) t) (j : S) :
    lastState s₀ (t + 1) (h.snoc j) = j :=
  rfl

/-- The reference process of a time-inhomogeneous Markov chain with kernels `P t` started at
`s₀`: the next state is drawn from the row of the current state. -/
noncomputable def markovKernel (P : ℕ → S → FinDist S) (s₀ : S) :
    ∀ t, PathHistory (fun _ ↦ S) t → FinDist S :=
  fun t h ↦ P t (lastState s₀ t h)

variable (P : ℕ → S → FinDist S) (ρ : ℕ → S → S → ℝ) (G : S → ℝ)

/-- Markov backward log-partition `log Z` with `k` dates to go, as a function of the current
state: `log Z = -γ G` at the horizon and
`Z_t(s) = ∑ j, P_t(s, j) · exp (-γ ρ_t(s, j)) · Z_{t+1}(j)` before it. -/
noncomputable def markovLogPartition : ℕ → ℕ → S → ℝ
  | 0, _, s => -γ * G s
  | k + 1, t, s => Real.log ((P t s).expect fun j ↦
      Real.exp (-γ * ρ t s j + markovLogPartition k (t + 1) j))

/-- The Markov partition function satisfies the backward recursion in exponential form. -/
lemma exp_markovLogPartition_succ (k t : ℕ) (s : S) :
    Real.exp (markovLogPartition γ P ρ G (k + 1) t s) =
      (P t s).expect fun j ↦
        Real.exp (-γ * ρ t s j + markovLogPartition γ P ρ G k (t + 1) j) :=
  Real.exp_log (expect_exp_pos _ _)

/-- The Markov dynamic Gibbs kernel with horizon `n`. -/
noncomputable def markovGibbsKernel (n t : ℕ) (s : S) : FinDist S :=
  (P t s).tilt fun j ↦ -γ * ρ t s j + markovLogPartition γ P ρ G (n - (t + 1)) (t + 1) j

/-- **Markov kernel formula.** Before the horizon,
`q*_t(s, j) = P_t(s, j) · exp (-γ ρ_t(s, j)) · Z_{t+1}(j) / Z_t(s)`. -/
lemma markovGibbsKernel_pmf_of_lt {n t : ℕ} (ht : t < n) (s j : S) :
    (markovGibbsKernel γ P ρ G n t s).pmf j =
      (P t s).pmf j * Real.exp (-γ * ρ t s j) *
          Real.exp (markovLogPartition γ P ρ G (n - (t + 1)) (t + 1) j) /
        Real.exp (markovLogPartition γ P ρ G (n - t) t s) := by
  have hk : n - t = n - (t + 1) + 1 := by omega
  rw [hk, exp_markovLogPartition_succ, mul_assoc, ← Real.exp_add]
  rfl

/-- On a Markov reference chain with state rewards, the path log-partition is the Markov
log-partition of the current state. -/
theorem logPartition_markov (s₀ : S) (k t : ℕ) (h : PathHistory (fun _ ↦ S) t) :
    logPartition γ (markovKernel P s₀) (fun t h ↦ ρ t (lastState s₀ t h))
        (fun t h ↦ G (lastState s₀ t h)) k t h =
      markovLogPartition γ P ρ G k t (lastState s₀ t h) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [logPartition, markovLogPartition, ih, lastState_snoc]
    rfl

/-- **The dynamic Gibbs kernel of a Markov chain is Markov.** At every history, it is the Markov
dynamic Gibbs kernel of the current state. -/
theorem gibbsKernel_markov (s₀ : S) (n t : ℕ) (h : PathHistory (fun _ ↦ S) t) :
    gibbsKernel γ (markovKernel P s₀) (fun t h ↦ ρ t (lastState s₀ t h))
        (fun t h ↦ G (lastState s₀ t h)) n t h =
      markovGibbsKernel γ P ρ G n t (lastState s₀ t h) := by
  simp only [gibbsKernel, markovGibbsKernel, logPartition_markov, lastState_snoc]
  rfl

end Markov

end MathEconLib.DynamicProgramming
