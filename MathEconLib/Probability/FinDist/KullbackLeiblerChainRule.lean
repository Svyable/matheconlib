/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeibler

import Mathlib.Tactic.Ring

/-!
# Chain rule for finite divergence: two-stage laws

A first-stage law `μ` on a finite type together with a second-stage kernel `κ` gives the joint law
`FinDist.compProd μ κ` of a draw `a ∼ μ` followed by `b ∼ κ a`. For the support-safe divergence of
`MathEconLib.Probability.FinDist.KullbackLeibler`, this file proves the chain rule

`KL(μ ⊗ κ ‖ ν ⊗ ρ) = KL(μ ‖ ν) + E_μ[KL(κ a ‖ ρ a)]`

with exact support conditions.

## Exact support conditions

`compProd_support_subset_iff` shows that the joint law of `μ` and `κ` is supported on that of `ν`
and `ρ` exactly when `μ` is supported on `ν` and, at every first-stage outcome `a` that `μ`
charges, `κ a` is supported on `ρ a`. First-stage outcomes outside the support of `μ` impose no
condition, even if `ρ a` misses outcomes that `κ a` charges. In `ℝ≥0∞`, with `0 * ⊤ = 0`, the
chain rule `klDiv_compProd` holds with no hypotheses, and both sides are `⊤` exactly when the
support condition fails. Under the support condition the real-valued chain rule
`klDivReal_compProd` holds as stated.

## Main definitions

* `FinDist.compProd`: A first-stage law together with a second-stage kernel, as a joint law.

## Main statements

* `FinDist.compProd_support_subset_iff`: Two-stage support condition, exact.
* `FinDist.klDivReal_compProd`: Two-stage chain rule in `ℝ` under the support condition.
* `FinDist.klDiv_compProd`: Two-stage chain rule in `ℝ≥0∞`, unconditional.

## Labels

Classical. The chain rule for relative entropy is Cover–Thomas (2006, Theorem 2.5.3). Mathlib's
`InformationTheory.klDiv_compProd_eq_add` states the measure-level chain rule as
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`, without the averaged
conditional form; the finite averaged form with its exact support condition is assembled here.
Statement shapes follow the finite-probability divergence notes of note 000017 in
[`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) (dual MIT/CC0), file
`Shared/Probability/Divergence/ChainRule.lean`. Proofs are written directly on `FinDist`; there is
no crypto dependency. No novelty is claimed.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.5.

## Tags

Kullback–Leibler, chain rule, joint law, kernel, support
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

end FinDist

end MathEconLib.Probability
