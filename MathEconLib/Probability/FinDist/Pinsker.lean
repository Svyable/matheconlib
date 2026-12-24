/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeibler
public import MathEconLib.Probability.FinDist.TotalVariation

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Pinsker's inequality under support inclusion

For finite distributions with `p` supported on `q`, the total variation `FinDist.tv` of
`MathEconLib.Probability.FinDist.TotalVariation` is controlled by the support-safe divergence of
`MathEconLib.Probability.FinDist.KullbackLeibler`:

`2 * tv p q ^ 2 ≤ KL(p ‖ q)`.

The reference law `q` may have outcomes of zero mass. The proof is the variational route: the
Donsker–Varadhan bound `FinDist.expect_le_klDivReal_add_log_expect_exp` applied to a scaled
indicator, together with Hoeffding's lemma for a payoff in `[m, M]`, gives
`2 * (E_p g - E_q g) ^ 2 ≤ KL(p ‖ q)` for every `g` with values in `[0, 1]`; the indicator of the
outcomes where `p` exceeds `q` attains total variation. Composing with the span bound
`FinDist.expect_sub_le_tv_mul_of_span_le` gives a payoff certificate: a payoff whose span is at
most `d` changes by at most `d * √(KL(p ‖ q) / 2)`.

## Main statements

* `FinDist.log_expect_exp_le`: Hoeffding's lemma on a finite distribution.
* `FinDist.two_mul_sq_expect_sub_le_klDivReal`: The variational Pinsker bound for payoffs in
  `[0, 1]`.
* `FinDist.tv_eq_expect_sub`: Total variation is attained by the indicator of the outcomes where
  `p` charges at least as much as `q`.
* `FinDist.two_mul_tv_sq_le_klDivReal`: Pinsker's inequality under support inclusion only.
* `FinDist.tv_le_sqrt_klDivReal_div_two`: Total variation is at most `√(KL / 2)`.
* `FinDist.abs_expect_sub_le_mul_sqrt_klDivReal`: **Pinsker payoff certificate.** A payoff whose
  span is at most `d` changes by at most `d * √(KL(p ‖ q) / 2)`.

## Labels

Classical. Pinsker's inequality is Pinsker (1964) with the sharp constant of Csiszár (1967) and
Kemperman (1969). The route through Donsker–Varadhan and Hoeffding's lemma is the transportation
argument of Boucheron, Lugosi and Massart (2013, Chapter 4). Hoeffding's lemma is Mathlib's
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`; Mathlib has no Pinsker inequality. No novelty is
claimed.

## References

* M. S. Pinsker, *Information and Information Stability of Random Variables and Processes*,
  Holden-Day, 1964.
* I. Csiszár, "Information-type measures of difference of probability distributions and
  indirect observations", *Studia Sci. Math. Hungar.* **2** (1967), 299–318.
* W. Hoeffding, "Probability inequalities for sums of bounded random variables", *J. Amer.
  Statist. Assoc.* **58** (1963), 13–30.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, Chapter 4.

## Tags

Pinsker, total variation, Kullback–Leibler, Hoeffding, Donsker–Varadhan, payoff certificate
-/

@[expose] public section

open BigOperators MeasureTheory

namespace MathEconLib.Probability

namespace FinDist

variable {α : Type*} [Fintype α]

/-- **Hoeffding's lemma on a finite distribution.** For a payoff `g` with values in `[m, M]`,
`log E_d[exp (t g)] ≤ t E_d[g] + (M - m)^2 t^2 / 8`. -/
theorem log_expect_exp_le (d : FinDist α) {g : α → ℝ} {m M : ℝ}
    (hg : ∀ a, g a ∈ Set.Icc m M) (t : ℝ) :
    Real.log (d.expect fun a ↦ Real.exp (t * g a)) ≤
      t * d.expect g + (M - m) ^ 2 * t ^ 2 / 8 := by
  letI : MeasurableSpace α := ⊤
  haveI : DiscreteMeasurableSpace α := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := d.toMeasure) (X := g)
    (a := m) (b := M) (Measurable.of_discrete).aemeasurable (ae_of_all _ hg)
  have hc : (((‖M - m‖₊ / 2) ^ 2 : NNReal) : ℝ) * t ^ 2 / 2 = (M - m) ^ 2 * t ^ 2 / 8 := by
    push_cast
    simp only [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have h1 : ∫ x, g x ∂d.toMeasure = d.expect g := (expect_eq_integral d g).symm
  have hY_le : d.expect (fun a ↦ Real.exp (t * (g a - d.expect g))) ≤
      Real.exp ((M - m) ^ 2 * t ^ 2 / 8) := by
    rw [expect_eq_integral d (fun a ↦ Real.exp (t * (g a - d.expect g)))]
    refine le_trans (le_of_eq ?_) ((hsg.mgf_le t).trans_eq (congrArg Real.exp hc))
    first
      | simp only [ProbabilityTheory.mgf, h1]
      | rw [ProbabilityTheory.mgf, h1]
  have hY : 0 < d.expect (fun a ↦ Real.exp (t * (g a - d.expect g))) := expect_exp_pos d _
  have hfac : ∀ S : ℝ, d.expect (fun a ↦ Real.exp (t * g a)) =
      Real.exp (t * S) * d.expect (fun a ↦ Real.exp (t * (g a - S))) := by
    intro S
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add, show t * S + t * (g a - S) = t * g a by ring]
  rw [hfac (d.expect g), Real.log_mul (Real.exp_pos _).ne' hY.ne', Real.log_exp]
  have hlog := Real.log_le_log hY hY_le
  rw [Real.log_exp] at hlog
  linarith

/-- **Variational Pinsker bound.** If `p` is supported on `q` and `g` takes values in `[0, 1]`,
then `2 * (E_p g - E_q g)^2 ≤ KL(p ‖ q)`. -/
theorem two_mul_sq_expect_sub_le_klDivReal {p q : FinDist α} (h : p.support ⊆ q.support)
    {g : α → ℝ} (hg : ∀ a, g a ∈ Set.Icc 0 1) :
    2 * (p.expect g - q.expect g) ^ 2 ≤ klDivReal p q h := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = p.expect g - q.expect g := ⟨_, rfl⟩
  rw [← hΔ]
  have hdv := expect_le_klDivReal_add_log_expect_exp h (fun a ↦ 4 * Δ * g a)
  have hh := log_expect_exp_le q hg (4 * Δ)
  have hlin : p.expect (fun a ↦ 4 * Δ * g a) = 4 * Δ * p.expect g := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have key : 4 * Δ * p.expect g - 4 * Δ * q.expect g = 4 * Δ ^ 2 := by
    rw [hΔ]
    ring
  have hsq : (1 - 0) ^ 2 * (4 * Δ) ^ 2 / 8 = 2 * Δ ^ 2 := by ring
  rw [hlin] at hdv
  linarith

/-- **Total variation is attained by an indicator.** With `g` the indicator of the outcomes
where `p` charges at least as much as `q`, `tv p q = E_p g - E_q g`. -/
theorem tv_eq_expect_sub (p q : FinDist α) :
    p.tv q = p.expect (fun a ↦ if q.pmf a ≤ p.pmf a then (1 : ℝ) else 0) -
      q.expect (fun a ↦ if q.pmf a ≤ p.pmf a then (1 : ℝ) else 0) := by
  set I : α → ℝ := fun a ↦ if q.pmf a ≤ p.pmf a then 1 else 0 with hI
  have hsum : ∑ a, (p.pmf a - q.pmf a) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hpt : ∀ a, |p.pmf a - q.pmf a| =
      2 * (p.pmf a * I a - q.pmf a * I a) - (p.pmf a - q.pmf a) := by
    intro a
    simp only [hI]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      ring
    · rw [abs_of_neg (sub_neg.2 (not_le.1 hle))]
      ring
  have hE : p.expect I - q.expect I = ∑ a, p.pmf a * I a - ∑ a, q.pmf a * I a := by
    simp only [expect_eq_sum, smul_eq_mul]
  have hkey : ∑ a, |p.pmf a - q.pmf a| = 2 * (p.expect I - q.expect I) := by
    rw [hE, Finset.sum_congr rfl fun a _ ↦ hpt a,
      Finset.sum_sub_distrib (f := fun a ↦ 2 * (p.pmf a * I a - q.pmf a * I a))
        (g := fun a ↦ p.pmf a - q.pmf a),
      hsum, sub_zero, ← Finset.mul_sum,
      Finset.sum_sub_distrib (f := fun a ↦ p.pmf a * I a) (g := fun a ↦ q.pmf a * I a)]
  unfold tv
  rw [hkey]
  ring

/-- **Pinsker's inequality, support form.** If `p` is supported on `q`, then
`2 * tv p q ^ 2 ≤ KL(p ‖ q)`. The reference law `q` may have outcomes of zero mass. -/
theorem two_mul_tv_sq_le_klDivReal (p q : FinDist α) (h : p.support ⊆ q.support) :
    2 * p.tv q ^ 2 ≤ klDivReal p q h := by
  rw [tv_eq_expect_sub]
  refine two_mul_sq_expect_sub_le_klDivReal h fun a ↦ ?_
  show (if q.pmf a ≤ p.pmf a then (1 : ℝ) else 0) ∈ Set.Icc 0 1
  split_ifs <;> simp

/-- Total variation is at most `√(KL / 2)` under support inclusion. -/
theorem tv_le_sqrt_klDivReal_div_two (p q : FinDist α) (h : p.support ⊆ q.support) :
    p.tv q ≤ Real.sqrt (klDivReal p q h / 2) := by
  have hp := two_mul_tv_sq_le_klDivReal p q h
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- **Pinsker payoff certificate.** If `p` is supported on `q` and the payoff `f` has span at
most `d`, then `|E_p f - E_q f| ≤ d * √(KL(p ‖ q) / 2)`. The one-sided span bound is
`FinDist.expect_sub_le_tv_mul_of_span_le`. -/
theorem abs_expect_sub_le_mul_sqrt_klDivReal (p q : FinDist α) (h : p.support ⊆ q.support)
    {f : α → ℝ} {d : ℝ} (hf : ∀ x y, f x - f y ≤ d) :
    |p.expect f - q.expect f| ≤ d * Real.sqrt (klDivReal p q h / 2) := by
  obtain ⟨x, -⟩ := p.exists_pmf_pos
  have hd : 0 ≤ d := by simpa only [sub_self] using hf x x
  have htv := mul_le_mul_of_nonneg_right (tv_le_sqrt_klDivReal_div_two p q h) hd
  have hpq := p.expect_sub_le_tv_mul_of_span_le q f hf
  have hqp := q.expect_sub_le_tv_mul_of_span_le p f hf
  rw [tv_comm q p] at hqp
  rw [abs_sub_le_iff]
  constructor <;> linarith

end FinDist

end MathEconLib.Probability
