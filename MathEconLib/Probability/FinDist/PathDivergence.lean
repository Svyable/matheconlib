/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeibler
public import MathEconLib.Probability.ScoreRegretTotalVariation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive path divergence: chain rule and trajectory payoff certificates

A finite-horizon adaptive process draws, at each date `t`, an outcome in a finite alphabet `A t`
from a law `p t h` that may depend on the whole history `h` of earlier outcomes. Two such
processes `p` and `q` induce path laws `pathLaw p n` and `pathLaw q n` on histories of length `n`.
This file proves that the divergence between the two path laws is the sum over dates of the
expected one-step divergence along histories drawn from `p`,

`KL(P_path ‖ Q_path) = ∑ t < n, E_P[KL(p t h ‖ q t h)]`,

and turns it into a certificate for bounded trajectory payoffs through Pinsker's inequality.

## Exact support conditions

Divergence is the support-safe `FinDist.klDiv` of `MathEconLib.Probability.FinDist.KullbackLeibler`,
valued in `ℝ≥0∞` and equal to `⊤` when the first law charges an outcome the second does not. The
chain rule `klDiv_pathLaw` holds with **no hypotheses** in `ℝ≥0∞`, with the convention
`0 * ⊤ = 0`: a history that `p` never reaches contributes nothing, even if `q` assigns zero mass
there to an outcome `p` would draw. Accordingly, `pathLaw_support_subset_iff` shows that the path
divergence is finite exactly when, at every date `t < n` and every history `h` that `p` reaches
with positive probability, `q t h` charges every outcome that `p t h` charges. If at some
reachable history `q t h` puts zero mass where `p t h` does not, the path divergence is `⊤`
(`klDiv_pathLaw_ne_top_iff`), and no finite certificate follows. Under the support condition
the real-valued chain rule `klDivReal_pathLaw` holds as stated.

## Main definitions

* `FinDist.compProd`: A first-stage law together with a second-stage kernel, as a joint law.
* `PathHistory A t`: Histories of length `t`, one outcome from each alphabet `A s`, `s < t`.
* `FinDist.pathLaw`: The path law of an adaptive process, built one date at a time.
* `FinDist.expectedStepKL`: The `p`-expected one-step divergence at date `t`.
* `FinDist.restrictSupport`: A law restricted to the support of a dominating law.

## Main statements

* `FinDist.compProd_support_subset_iff`: Two-stage support condition, exact.
* `FinDist.klDivReal_compProd`, `FinDist.klDiv_compProd`: Two-stage chain rule.
* `FinDist.pathLaw_support_subset_iff`, `FinDist.klDiv_pathLaw_ne_top_iff`: Path support
  condition, exact: only histories reachable under `p` matter.
* `FinDist.klDiv_pathLaw`: Adaptive path chain rule in `ℝ≥0∞`, unconditional.
* `FinDist.klDivReal_pathLaw`: Adaptive path chain rule in `ℝ` under the support condition.
* `FinDist.two_mul_tvDist_sq_le_klDivReal`: Pinsker's inequality under support inclusion only,
  extending `two_mul_tvDist_sq_le_logRegret`, which needs an everywhere-positive reference law.
* `FinDist.abs_expect_sub_le_mul_tvDist`: Payoffs in `[m, M]` move by at most
  `(M - m) * TV`.
* `FinDist.abs_expect_pathLaw_sub_le`: **Trajectory payoff certificate.** A trajectory payoff in
  `[m, M]` changes by at most `(M - m) * √((∑ t < n, E_P[KL_t]) / 2)`.
* `FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le`: If every reachable one-step divergence
  is at most `ε`, the trajectory payoff changes by at most `(M - m) * √(n * ε / 2)`.

## Labels

Classical. The chain rule for relative entropy is Cover–Thomas (2006, Theorem 2.5.3) and
Pinsker's inequality is Pinsker (1964) with the sharp constant of Csiszár (1967) and Kemperman
(1969). Mathlib's `InformationTheory.klDiv_compProd_eq_add` states the measure-level chain rule
as `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`, without the averaged
conditional form; Mathlib has no Pinsker inequality. The finite averaged form, its iteration over
adaptive kernels with the exact reachable-history support condition, and the composition with
Pinsker into a trajectory payoff certificate are assembled here. No novelty is claimed for the
mathematics.

Statement shapes follow the finite-probability divergence notes of note 000017 in
[`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) (dual MIT/CC0), files
`Shared/Probability/Divergence/ChainRule.lean` and `Shared/Probability/Divergence/Pinsker.lean`.
Proofs are written directly on `FinDist`; there is no crypto dependency.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.5
  and §11.6.
* M. S. Pinsker, *Information and Information Stability of Random Variables and Processes*,
  Holden-Day, 1964.
* I. Csiszár, "Information-type measures of difference of probability distributions and
  indirect observations", *Studia Sci. Math. Hungar.* **2** (1967), 299–318.

## Tags

Kullback–Leibler, chain rule, adaptive process, path law, Pinsker, total variation,
robust policy evaluation, stochastic games
-/

@[expose] public section

open BigOperators
open scoped ENNReal

namespace MathEconLib.Probability

namespace FinDist

/-! ### Two-stage laws -/

section TwoStage

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The joint law of a first-stage draw `a ∼ μ` followed by a second-stage draw `b ∼ κ a`. -/
noncomputable def compProd (μ : FinDist α) (κ : α → FinDist β) : FinDist (α × β) :=
  ⟨fun x ↦ μ.pmf x.1 * (κ x.1).pmf x.2,
    fun x ↦ mul_nonneg (μ.nonneg x.1) ((κ x.1).nonneg x.2),
    by
      calc ∑ x : α × β, μ.pmf x.1 * (κ x.1).pmf x.2
          = ∑ a, ∑ b, μ.pmf a * (κ a).pmf b := Fintype.sum_prod_type _
        _ = ∑ a, μ.pmf a * ∑ b, (κ a).pmf b :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ a, μ.pmf a := Finset.sum_congr rfl fun a _ ↦ by rw [(κ a).sum_one, mul_one]
        _ = 1 := μ.sum_one⟩

/-- The joint mass of `(a, b)` is the first-stage mass times the second-stage mass. -/
lemma compProd_pmf (μ : FinDist α) (κ : α → FinDist β) (a : α) (b : β) :
    (compProd μ κ).pmf (a, b) = μ.pmf a * (κ a).pmf b :=
  rfl

/-- **Two-stage support condition, exact.** The joint law of `μ` and `κ` is supported on that
of `ν` and `ρ` exactly when `μ` is supported on `ν` and, at every first-stage outcome that `μ`
charges, `κ a` is supported on `ρ a`. First-stage outcomes outside the support of `μ` impose
no condition. -/
lemma compProd_support_subset_iff (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α)
    (ρ : α → FinDist β) :
    (compProd μ κ).support ⊆ (compProd ν ρ).support ↔
      μ.support ⊆ ν.support ∧ ∀ a ∈ μ.support, (κ a).support ⊆ (ρ a).support := by
  constructor
  · intro h
    rw [support_subset_iff] at h
    refine ⟨(support_subset_iff μ ν).2 fun a hν ↦ ?_,
      fun a ha ↦ (support_subset_iff _ _).2 fun b hρ ↦ ?_⟩
    · obtain ⟨b, hb⟩ := (κ a).exists_pmf_pos
      have h0 : μ.pmf a * (κ a).pmf b = 0 := h (a, b) (by rw [compProd_pmf, hν, zero_mul])
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact h0
      · exact absurd h0 hb.ne'
    · have h0 : μ.pmf a * (κ a).pmf b = 0 := h (a, b) (by rw [compProd_pmf, hρ, mul_zero])
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 ((mem_support μ).1 ha).ne'
      · exact h0
  · rintro ⟨h1, h2⟩
    rw [support_subset_iff]
    rintro ⟨a, b⟩ h0
    rw [compProd_pmf] at h0 ⊢
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rw [(support_subset_iff μ ν).1 h1 a h0, zero_mul]
    · by_cases ha : a ∈ μ.support
      · rw [(support_subset_iff _ _).1 (h2 a ha) b h0, mul_zero]
      · rw [(not_mem_support μ).1 ha, zero_mul]

/-- **Two-stage chain rule, real form.** Under the joint support condition, the divergence of
the joint laws is the first-stage divergence plus the `μ`-expected second-stage divergence. -/
theorem klDivReal_compProd (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α)
    (ρ : α → FinDist β) (h : (compProd μ κ).support ⊆ (compProd ν ρ).support) :
    klDivReal (compProd μ κ) (compProd ν ρ) h =
      klDivReal μ ν ((compProd_support_subset_iff μ κ ν ρ).1 h).1 +
        μ.expect fun a ↦ (klDiv (κ a) (ρ a)).toReal := by
  obtain ⟨h1, h2⟩ := (compProd_support_subset_iff μ κ ν ρ).1 h
  rw [klDivReal_eq_sum, klDivReal_eq_sum, expect_eq_sum, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [compProd_pmf, smul_eq_mul]
  rcases eq_or_lt_of_le (μ.nonneg a) with hμ | hμ
  · rw [← hμ]
    simp
  · have hν : 0 < ν.pmf a := (mem_support ν).1 (h1 ((mem_support μ).2 hμ))
    have hκρ : (κ a).support ⊆ (ρ a).support := h2 a ((mem_support μ).2 hμ)
    rw [klDiv_eq_ofReal hκρ, ENNReal.toReal_ofReal (klDivReal_nonneg _ _ hκρ),
      klDivReal_eq_sum]
    have hterm : ∀ b, μ.pmf a * (κ a).pmf b *
          Real.log (μ.pmf a * (κ a).pmf b / (ν.pmf a * (ρ a).pmf b)) =
        (κ a).pmf b * (μ.pmf a * Real.log (μ.pmf a / ν.pmf a)) +
          μ.pmf a * ((κ a).pmf b * Real.log ((κ a).pmf b / (ρ a).pmf b)) := by
      intro b
      rcases eq_or_lt_of_le ((κ a).nonneg b) with hκ | hκ
      · rw [← hκ]
        simp
      · have hρ : 0 < (ρ a).pmf b :=
          (mem_support (ρ a)).1 (hκρ ((mem_support (κ a)).2 hκ))
        rw [mul_div_mul_comm, Real.log_mul (div_pos hμ hν).ne' (div_pos hκ hρ).ne']
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (κ a).sum_one, one_mul, ← Finset.mul_sum]

/-- **Two-stage chain rule, unconditional.** In `ℝ≥0∞`, with `0 * ⊤ = 0`,
`KL(μ ⊗ κ ‖ ν ⊗ ρ) = KL(μ ‖ ν) + ∑ a, μ a * KL(κ a ‖ ρ a)`. Both sides are `⊤` exactly when the
joint support condition `compProd_support_subset_iff` fails. -/
theorem klDiv_compProd (μ : FinDist α) (κ : α → FinDist β) (ν : FinDist α)
    (ρ : α → FinDist β) :
    klDiv (compProd μ κ) (compProd ν ρ) =
      klDiv μ ν + ∑ a, ENNReal.ofReal (μ.pmf a) * klDiv (κ a) (ρ a) := by
  by_cases h : (compProd μ κ).support ⊆ (compProd ν ρ).support
  · obtain ⟨h1, h2⟩ := (compProd_support_subset_iff μ κ ν ρ).1 h
    have hterm : ∀ a, ENNReal.ofReal (μ.pmf a) * klDiv (κ a) (ρ a) =
        ENNReal.ofReal (μ.pmf a * (klDiv (κ a) (ρ a)).toReal) := by
      intro a
      rcases eq_or_lt_of_le (μ.nonneg a) with hμ | hμ
      · rw [← hμ]
        simp
      · have hne : klDiv (κ a) (ρ a) ≠ ⊤ :=
          (klDiv_ne_top_iff _ _).2 (h2 a ((mem_support μ).2 hμ))
        rw [ENNReal.ofReal_mul (μ.nonneg a), ENNReal.ofReal_toReal hne]
    have hnn : ∀ a ∈ Finset.univ, 0 ≤ μ.pmf a * (klDiv (κ a) (ρ a)).toReal :=
      fun a _ ↦ mul_nonneg (μ.nonneg a) ENNReal.toReal_nonneg
    simp_rw [hterm]
    rw [klDiv_eq_ofReal h, klDivReal_compProd μ κ ν ρ h, klDiv_eq_ofReal h1,
      ← ENNReal.ofReal_sum_of_nonneg hnn,
      ← ENNReal.ofReal_add (klDivReal_nonneg μ ν h1) (Finset.sum_nonneg hnn)]
    simp only [expect_eq_sum, smul_eq_mul]
  · rw [klDiv_of_not_support_subset h]
    rw [compProd_support_subset_iff, not_and_or] at h
    rcases h with h | h
    · rw [klDiv_of_not_support_subset h, top_add]
    · obtain ⟨a, ha, hκρ⟩ : ∃ a ∈ μ.support, ¬ (κ a).support ⊆ (ρ a).support := by
        by_contra hc
        exact h fun a ha ↦ by_contra fun hn ↦ hc ⟨a, ha, hn⟩
      have htop : ENNReal.ofReal (μ.pmf a) * klDiv (κ a) (ρ a) = ⊤ := by
        rw [klDiv_of_not_support_subset hκρ]
        exact ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 ((mem_support μ).1 ha))
      have hsum : ∑ b, ENNReal.ofReal (μ.pmf b) * klDiv (κ b) (ρ b) = ⊤ :=
        ENNReal.sum_eq_top.2 ⟨a, Finset.mem_univ a, htop⟩
      rw [hsum, add_top]

end TwoStage

/-! ### Pinsker's inequality under support inclusion -/

section Pinsker

variable {α : Type*} [Fintype α]

/-- The restriction of `p` to the support of a law `q` that dominates it. -/
noncomputable def restrictSupport (p q : FinDist α) (h : p.support ⊆ q.support) :
    FinDist q.support :=
  ⟨fun x ↦ p.pmf x.1, fun x ↦ p.nonneg x.1, by
    calc ∑ x : q.support, p.pmf x.1 = ∑ a ∈ q.support, p.pmf a :=
          Finset.sum_coe_sort q.support p.pmf
      _ = ∑ a, p.pmf a := Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
          (not_mem_support p).1 fun hp ↦ ha (h hp)
      _ = 1 := p.sum_one⟩

/-- **Pinsker's inequality, support form.** If `p` is supported on `q`, then
`2 * TV(p, q)^2 ≤ KL(p ‖ q)`. The reference law `q` may have zero-mass outcomes; the proof
restricts both laws to the support of `q` and applies `two_mul_tvDist_sq_le_logRegret`. -/
theorem two_mul_tvDist_sq_le_klDivReal (p q : FinDist α) (h : p.support ⊆ q.support) :
    2 * tvDist p q ^ 2 ≤ klDivReal p q h := by
  have hpos : ∀ x, 0 < (restrictSupport q q (Finset.Subset.refl _)).pmf x :=
    fun x ↦ (mem_support q).1 x.2
  have key := two_mul_tvDist_sq_le_logRegret (restrictSupport p q h)
    (restrictSupport q q (Finset.Subset.refl _)) hpos
  have htv : tvDist (restrictSupport p q h) (restrictSupport q q (Finset.Subset.refl _)) =
      tvDist p q := by
    unfold tvDist
    congr 1
    calc ∑ x : q.support, |(restrictSupport p q h).pmf x -
          (restrictSupport q q (Finset.Subset.refl _)).pmf x|
        = ∑ a ∈ q.support, |p.pmf a - q.pmf a| :=
          Finset.sum_coe_sort q.support fun a ↦ |p.pmf a - q.pmf a|
      _ = ∑ a, |p.pmf a - q.pmf a| := Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
          rw [(not_mem_support p).1 fun hp ↦ ha (h hp), (not_mem_support q).1 ha, sub_self,
            abs_zero]
  have hkl : logRegret (restrictSupport p q h) (restrictSupport q q (Finset.Subset.refl _)) =
      klDivReal p q h := by
    unfold logRegret
    rw [klDivReal_eq_sum]
    calc ∑ x : q.support, (restrictSupport p q h).pmf x *
          Real.log ((restrictSupport p q h).pmf x /
            (restrictSupport q q (Finset.Subset.refl _)).pmf x)
        = ∑ a ∈ q.support, p.pmf a * Real.log (p.pmf a / q.pmf a) :=
          Finset.sum_coe_sort q.support fun a ↦ p.pmf a * Real.log (p.pmf a / q.pmf a)
      _ = ∑ a, p.pmf a * Real.log (p.pmf a / q.pmf a) :=
          Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
            rw [(not_mem_support p).1 fun hp ↦ ha (h hp), zero_mul]
  rw [htv, hkl] at key
  exact key

/-- Total variation is at most `√(KL / 2)` under support inclusion. -/
theorem tvDist_le_sqrt_klDivReal_div_two (p q : FinDist α) (h : p.support ⊆ q.support) :
    tvDist p q ≤ Real.sqrt (klDivReal p q h / 2) :=
  tvDist_le_sqrt_of_regret_bound two_pos (two_mul_tvDist_sq_le_klDivReal p q h)

/-- A payoff with values in `[m, M]` has expectations under `p` and `q` differing by at most
`(M - m) * TV(p, q)`. -/
theorem abs_expect_sub_le_mul_tvDist (p q : FinDist α) {u : α → ℝ} {m M : ℝ}
    (hu : ∀ a, u a ∈ Set.Icc m M) :
    |p.expect u - q.expect u| ≤ (M - m) * tvDist p q := by
  have hsum : ∑ a, (p.pmf a - q.pmf a) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hcenter : p.expect u - q.expect u =
      ∑ a, (p.pmf a - q.pmf a) * (u a - (m + M) / 2) := by
    rw [expect_eq_sum, expect_eq_sum]
    simp only [smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    calc ∑ a, (p.pmf a * u a - q.pmf a * u a)
        = ∑ a, ((p.pmf a - q.pmf a) * (u a - (m + M) / 2) +
            (p.pmf a - q.pmf a) * ((m + M) / 2)) :=
          Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, (p.pmf a - q.pmf a) * (u a - (m + M) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]
  rw [hcenter]
  calc |∑ a, (p.pmf a - q.pmf a) * (u a - (m + M) / 2)|
      ≤ ∑ a, |(p.pmf a - q.pmf a) * (u a - (m + M) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (M - m) / 2 * |p.pmf a - q.pmf a| := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul]
        have h1 : |u a - (m + M) / 2| ≤ (M - m) / 2 := by
          rw [abs_le]
          constructor <;> linarith [(hu a).1, (hu a).2]
        calc |p.pmf a - q.pmf a| * |u a - (m + M) / 2|
            ≤ |p.pmf a - q.pmf a| * ((M - m) / 2) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = (M - m) / 2 * |p.pmf a - q.pmf a| := by ring
    _ = (M - m) * tvDist p q := by
        rw [← Finset.mul_sum]
        unfold tvDist
        ring

end Pinsker

end FinDist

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
`U` with values in `[m, M]` has expectations under the two path laws differing by at most
`(M - m) * √((∑ t < n, E_P[KL(p t h ‖ q t h)]) / 2)`. -/
theorem abs_expect_pathLaw_sub_le (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ)
    (h : (pathLaw p n).support ⊆ (pathLaw q n).support) {U : PathHistory A n → ℝ}
    {m M : ℝ} (hU : ∀ x, U x ∈ Set.Icc m M) :
    |(pathLaw p n).expect U - (pathLaw q n).expect U| ≤
      (M - m) * Real.sqrt ((∑ t ∈ Finset.range n,
        (pathLaw p t).expect fun x ↦ (klDiv (p t x) (q t x)).toReal) / 2) := by
  obtain ⟨x, -⟩ := (pathLaw p n).exists_pmf_pos
  have hmM : 0 ≤ M - m := by linarith [(hU x).1, (hU x).2]
  rw [← klDivReal_pathLaw p q n h]
  exact (abs_expect_sub_le_mul_tvDist _ _ hU).trans
    (mul_le_mul_of_nonneg_left (tvDist_le_sqrt_klDivReal_div_two _ _ h) hmM)

/-- **Stepwise trajectory certificate.** If at every date `t < n` and every history that `p`
reaches the one-step divergence is at most `ε`, then a trajectory payoff with values in `[m, M]`
changes by at most `(M - m) * √(n * ε / 2)`. The support condition follows from the finite
stepwise bounds. -/
theorem abs_expect_pathLaw_sub_le_of_forall_klDiv_le
    (p q : ∀ t, PathHistory A t → FinDist (A t)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ t < n, ∀ x ∈ (pathLaw p t).support, klDiv (p t x) (q t x) ≤ ENNReal.ofReal ε)
    {U : PathHistory A n → ℝ} {m M : ℝ} (hU : ∀ x, U x ∈ Set.Icc m M) :
    |(pathLaw p n).expect U - (pathLaw q n).expect U| ≤ (M - m) * Real.sqrt (n * ε / 2) := by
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
  have hmM : 0 ≤ M - m := by linarith [(hU x).1, (hU x).2]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hmM

end Path

end FinDist

end MathEconLib.Probability
