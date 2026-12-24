/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeiblerChainRule
public import MathEconLib.Probability.FinDist.Pinsker

import Mathlib.Tactic.Linarith

/-!
# Adaptive path divergence: chain rule and trajectory payoff certificates

A finite-horizon adaptive process draws, at each date `t`, an outcome in a finite alphabet `A t`
from a law `p t h` that may depend on the whole history `h` of earlier outcomes. Two such
processes `p` and `q` induce path laws `pathLaw p n` and `pathLaw q n` on histories of length `n`.
This file proves that the divergence between the two path laws is the sum over dates of the
expected one-step divergence along histories drawn from `p`,

`KL(P_path ‖ Q_path) = ∑ t < n, E_P[KL(p t h ‖ q t h)]`,

and turns it into a certificate for trajectory payoffs through Pinsker's inequality and the span
bound for total variation.

## Exact support conditions

Divergence is the support-safe `FinDist.klDiv`, valued in `ℝ≥0∞` and equal to `⊤` when the first
law charges an outcome the second does not. The chain rule `klDiv_pathLaw` holds with **no
hypotheses** in `ℝ≥0∞`, with the convention `0 * ⊤ = 0`: a history that `p` never reaches
contributes nothing, even if `q` assigns zero mass there to an outcome `p` would draw.
Accordingly, `pathLaw_support_subset_iff` shows that the path divergence is finite exactly when,
at every date `t < n` and every history `h` that `p` reaches with positive probability, `q t h`
charges every outcome that `p t h` charges. If at some reachable history `q t h` puts zero mass
where `p t h` does not, the path divergence is `⊤` (`klDiv_pathLaw_ne_top_iff`), and no finite
certificate follows. Under the support condition the real-valued chain rule `klDivReal_pathLaw`
holds as stated.

## Main definitions

* `PathHistory A t`: Histories of length `t`, one outcome from each alphabet `A s`, `s < t`.
* `FinDist.pathLaw`: The path law of an adaptive process, built one date at a time.
* `FinDist.expectedStepKL`: The `p`-expected one-step divergence at date `t`.

## Main statements

* `FinDist.pathLaw_support_subset_iff`, `FinDist.klDiv_pathLaw_ne_top_iff`: Path support
  condition, exact: only histories reachable under `p` matter.
* `FinDist.klDiv_pathLaw`: Adaptive path chain rule in `ℝ≥0∞`, unconditional.
* `FinDist.klDivReal_pathLaw`: Adaptive path chain rule in `ℝ` under the support condition.
* `FinDist.abs_expect_pathLaw_sub_le`: **Trajectory payoff certificate.** A trajectory payoff
  whose span is at most `d` changes by at most `d * √((∑ t < n, E_P[KL_t]) / 2)`.
* `FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le`: If every reachable one-step divergence
  is at most `ε`, the trajectory payoff changes by at most `d * √(n * ε / 2)`.

## Labels

Classical. The chain rule for relative entropy is Cover–Thomas (2006, Theorem 2.5.3), iterated
here over adaptive kernels; Pinsker's inequality is `FinDist.two_mul_tv_sq_le_klDivReal` and the
span bound is `FinDist.expect_sub_le_tv_mul_of_span_le`. The iteration with the exact
reachable-history support condition and its composition into a trajectory payoff certificate
are assembled here. Statement shapes follow note 000017 in
[`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) (dual MIT/CC0), files
`Shared/Probability/Divergence/ChainRule.lean` and `Shared/Probability/Divergence/Pinsker.lean`.
Proofs are written directly on `FinDist`; there is no crypto dependency. No novelty is claimed.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.5.

## Tags

Kullback–Leibler, chain rule, adaptive process, path law, Pinsker, total variation,
robust policy evaluation, stochastic games
-/

@[expose] public section

open BigOperators
open scoped ENNReal

namespace MathEconLib.Probability

/-! ### Adaptive paths -/

universe u

/-- Histories of length `t`: the outcomes of dates `0, …, t - 1`, one from each alphabet. A
history of length `t + 1` is a history of length `t` followed by an outcome in `A t`. -/
def PathHistory (A : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | t + 1 => PathHistory A t × A t

/-- Histories over finite alphabets form a finite type. -/
instance PathHistory.instFintype (A : ℕ → Type u) [∀ t, Fintype (A t)] :
    ∀ t, Fintype (PathHistory A t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t + 1 =>
    letI := PathHistory.instFintype A t
    inferInstanceAs (Fintype (PathHistory A t × A t))

namespace FinDist

section Path

variable {A : ℕ → Type u} [∀ t, Fintype (A t)]

/-- The path law of an adaptive process `p`: at date `t`, given the history `h`, the next outcome
is drawn from `p t h`. -/
noncomputable def pathLaw (p : ∀ t, PathHistory A t → FinDist (A t)) :
    ∀ t, FinDist (PathHistory A t)
  | 0 => (FinDist.pure PUnit.unit : FinDist PUnit)
  | t + 1 => compProd (pathLaw p t) (p t)

/-- The `p`-expected one-step divergence at date `t`, `E_P[KL(p t h ‖ q t h)]`, in `ℝ≥0∞` with
`0 * ⊤ = 0`: histories that `p` does not reach contribute nothing. -/
noncomputable def expectedStepKL (p q : ∀ t, PathHistory A t → FinDist (A t)) (t : ℕ) :
    ℝ≥0∞ :=
  ∑ h, ENNReal.ofReal ((pathLaw p t).pmf h) * klDiv (p t h) (q t h)

/-- **Path support condition, exact.** The path law of `p` is supported on that of `q` exactly
when, at every date `t < n` and every history that `p` reaches, `q t h` charges every outcome
that `p t h` charges. Histories outside the support of `p` impose no condition. -/
theorem pathLaw_support_subset_iff (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    (pathLaw p n).support ⊆ (pathLaw q n).support ↔
      ∀ t < n, ∀ h ∈ (pathLaw p t).support, (p t h).support ⊆ (q t h).support := by
  induction n with
  | zero => exact ⟨fun _ t ht ↦ absurd ht (Nat.not_lt_zero t), fun _ ↦ Finset.Subset.refl _⟩
  | succ n ih =>
    refine (compProd_support_subset_iff (pathLaw p n) (p n) (pathLaw q n) (q n)).trans ?_
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases (by omega : t < n ∨ t = n) with ht' | rfl
      · exact h1 t ht'
      · exact h2
    · intro h
      exact ⟨fun t ht ↦ h t (by omega), h n (by omega)⟩

/-- **Adaptive path chain rule, unconditional.** In `ℝ≥0∞`,
`KL(P_path ‖ Q_path) = ∑ t < n, E_P[KL(p t h ‖ q t h)]`. -/
theorem klDiv_pathLaw (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    klDiv (pathLaw p n) (pathLaw q n) = ∑ t ∈ Finset.range n, expectedStepKL p q t := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact klDiv_self (pathLaw p 0)
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact klDiv_compProd (pathLaw p n) (p n) (pathLaw q n) (q n)

/-- The path divergence is finite exactly under the reachable-history support condition. If
at some history that `p` reaches `q t h` puts zero mass on an outcome that `p t h` charges, the
path divergence is `⊤`. -/
theorem klDiv_pathLaw_ne_top_iff (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) :
    klDiv (pathLaw p n) (pathLaw q n) ≠ ⊤ ↔
      ∀ t < n, ∀ h ∈ (pathLaw p t).support, (p t h).support ⊆ (q t h).support :=
  (klDiv_ne_top_iff _ _).trans (pathLaw_support_subset_iff p q n)

/-- **Adaptive path chain rule, real form.** Under the path support condition,
`KL(P_path ‖ Q_path) = ∑ t < n, E_P[KL(p t h ‖ q t h)]` in `ℝ`. -/
theorem klDivReal_pathLaw (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (pathLaw p n).support ⊆ (pathLaw q n).support) :
    klDivReal (pathLaw p n) (pathLaw q n) h =
      ∑ t ∈ Finset.range n, (pathLaw p t).expect fun x ↦ (klDiv (p t x) (q t x)).toReal := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact klDivReal_self (pathLaw p 0)
  | succ n ih =>
    have hn : (pathLaw p n).support ⊆ (pathLaw q n).support :=
      (pathLaw_support_subset_iff p q n).2 fun t ht x hx ↦
        (pathLaw_support_subset_iff p q (n + 1)).1 h t (by omega) x hx
    rw [Finset.sum_range_succ, ← ih hn]
    exact klDivReal_compProd (pathLaw p n) (p n) (pathLaw q n) (q n) h

/-- **Trajectory payoff certificate.** Under the path support condition, a trajectory payoff
`U` whose span is at most `d` has expectations under the two path laws differing by at most
`d * √((∑ t < n, E_P[KL(p t h ‖ q t h)]) / 2)`. -/
theorem abs_expect_pathLaw_sub_le (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (pathLaw p n).support ⊆ (pathLaw q n).support) {U : PathHistory A n → ℝ} {d : ℝ}
    (hU : ∀ x y, U x - U y ≤ d) :
    |(pathLaw p n).expect U - (pathLaw q n).expect U| ≤
      d * Real.sqrt ((∑ t ∈ Finset.range n,
        (pathLaw p t).expect fun x ↦ (klDiv (p t x) (q t x)).toReal) / 2) := by
  rw [← klDivReal_pathLaw p q n h]
  exact abs_expect_sub_le_mul_sqrt_klDivReal _ _ h hU

/-- **Stepwise trajectory certificate.** If at every date `t < n` and every history that `p`
reaches the one-step divergence is at most `ε`, then a trajectory payoff whose span is at most
`d` changes by at most `d * √(n * ε / 2)`. The support condition follows from the finite stepwise
bounds. -/
theorem abs_expect_pathLaw_sub_le_of_forall_klDiv_le
    (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ t < n, ∀ x ∈ (pathLaw p t).support, klDiv (p t x) (q t x) ≤ ENNReal.ofReal ε)
    {U : PathHistory A n → ℝ} {d : ℝ} (hU : ∀ x y, U x - U y ≤ d) :
    |(pathLaw p n).expect U - (pathLaw q n).expect U| ≤ d * Real.sqrt (n * ε / 2) := by
  have h : (pathLaw p n).support ⊆ (pathLaw q n).support :=
    (pathLaw_support_subset_iff p q n).2 fun t ht x hx ↦
      (klDiv_ne_top_iff _ _).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hstep t ht x hx))
  have hstepE : ∀ t ∈ Finset.range n,
      ((pathLaw p t).expect fun x ↦ (klDiv (p t x) (q t x)).toReal) ≤ ε := by
    intro t ht
    have ht' : t < n := Finset.mem_range.1 ht
    rw [expect_eq_sum]
    calc ∑ x, (pathLaw p t).pmf x • (klDiv (p t x) (q t x)).toReal
        ≤ ∑ x, (pathLaw p t).pmf x * ε := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [smul_eq_mul]
          rcases eq_or_lt_of_le ((pathLaw p t).nonneg x) with h0 | h0
          · rw [← h0]
            simp
          · exact mul_le_mul_of_nonneg_left
              (ENNReal.toReal_le_of_le_ofReal hε (hstep t ht' x ((mem_support _).2 h0))) h0.le
      _ = ε := by rw [← Finset.sum_mul, (pathLaw p t).sum_one, one_mul]
  have hsum : (∑ t ∈ Finset.range n,
      (pathLaw p t).expect fun x ↦ (klDiv (p t x) (q t x)).toReal) ≤ n * ε := by
    calc _ ≤ ∑ _t ∈ Finset.range n, ε := Finset.sum_le_sum hstepE
      _ = n * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (abs_expect_pathLaw_sub_le p q n h hU).trans ?_
  obtain ⟨x, -⟩ := (pathLaw p n).exists_pmf_pos
  have hd : 0 ≤ d := by simpa only [sub_self] using hU x x
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hd

end Path

end FinDist

end MathEconLib.Probability
