/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Concentration
public import MathEconLib.Probability.FinDist.Simplex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# When does the better policy lose?

Let `X` be the realized payoff advantage of one policy over another: a single
random variable on the state space, so the two policies' payoffs may be
arbitrarily correlated. If `E X ≥ 0`, how likely is it that the better policy
still loses, `X ≤ 0`?

`FinDist.Concentration` answers with the one-draw Hoeffding bound
`exp (-2 (E X)^2 / (u - l)^2)`. This file makes two points about it.

* **One draw: Markov is never worse.** If `X ≤ u` on the support with `u > 0`,
  then `P(X ≤ 0) ≤ (u - E X) / u`, and when `l ≤ 0` this is always at most the
  one-draw Hoeffding bound (`markov_reversal_le_hoeffding`). The comparison
  reduces to the scalar inequality `1 - r ≤ exp (-2 r^2)` for `r ≥ 0`, proved
  by showing `(1 - r) exp (2 r^2)` has derivative `-exp (2 r^2) (2 r - 1)^2`.
  At `E X = u` Markov gives `0` while Hoeffding stays at `exp (-2 u^2/(u-l)^2)`.
* **Many periods: Hoeffding pays.** Over independent periods or units
  (`FinDist.productD`), with per-period advantages in `[l, u]`, the chance
  that the total advantage is not positive is at most
  `exp (-2 M^2 / (n (u - l)^2))`, where `M` is the total expected advantage and
  `n` the number of periods (`probEvent_sum_reversal_le`). In the i.i.d. case
  this is `exp (-2 n (E X)^2 / (u - l)^2)`, which decays in `n`
  (`probEvent_iid_reversal_le`). Independence is across periods only; within a
  period the two policies' payoffs may still be correlated.

The exponential-moment product step follows the structure of
`Law.ex_pi_exp_sum_le` in Anthropic's crypto-notes, note 000017,
`Shared/Probability/Concentration/SubGaussian.lean` (dual MIT/CC0,
https://github.com/anthropics/crypto-notes). The proofs here are written for
MathEconLib's `FinDist` and `productD`; no code is copied.

## Main statements

* `FinDist.probEvent_payoff_reversal_le_markov`: one-draw Markov reversal bound.
* `FinDist.one_sub_le_exp_neg_two_mul_sq`: `1 - r ≤ exp (-2 r^2)` for `r ≥ 0`.
* `FinDist.markov_reversal_le_hoeffding`: Markov is never weaker than
  one-draw Hoeffding.
* `FinDist.expect_productD_prod`: expectations of coordinate products factor.
* `FinDist.probEvent_sum_reversal_le`: many-period reversal bound.
* `FinDist.probEvent_iid_reversal_le`: i.i.d. reversal bound.

## Tags

policy evaluation, A/B test, Hoeffding, Markov, concentration, reversal
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

section OneDraw

variable {α : Type*} [Fintype α]

/-- An event has probability at most one. -/
lemma probEvent_le_one (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] :
    d.probEvent e ≤ 1 := by
  rw [probEvent_eq_sum_ite, ← d.sum_one]
  refine Finset.sum_le_sum fun a _ => ?_
  have hna : 0 ≤ d a := d.nonneg a
  split_ifs
  · exact le_rfl
  · exact hna

/-- Markov's inequality through a test function that is nonnegative on the support and at
least one on the event there. -/
theorem probEvent_le_expect_of_le (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (g : α → ℝ) (hg : ∀ a ∈ d.support, 0 ≤ g a)
    (he : ∀ a ∈ d.support, a ∈ e → 1 ≤ g a) :
    d.probEvent e ≤ d.expect g := by
  rw [probEvent_eq_sum_ite, expect_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hna : 0 ≤ d a := d.nonneg a
  rw [smul_eq_mul, pmf_eq_coe]
  rcases hna.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have haS : a ∈ d.support := by simpa [FinDist.support] using hpos
    by_cases ha : a ∈ e
    · rw [if_pos ha]
      nlinarith [he a haS ha]
    · rw [if_neg ha]
      exact mul_nonneg hna (hg a haS)

/-- One-draw Markov reversal bound: if the payoff advantage is at most `u > 0` on the support,
the better policy loses with probability at most `(u - E X) / u`. At `E X = u` the bound is
zero. -/
theorem probEvent_payoff_reversal_le_markov (d : FinDist α) (X : α → ℝ) {u : ℝ}
    (hX : ∀ a ∈ d.support, X a ≤ u) (hu : 0 < u) :
    d.probEvent {a | X a ≤ 0} ≤ (u - d.expect X) / u := by
  have h := probEvent_le_expect_of_le d {a | X a ≤ 0} (fun a => (u - X a) / u)
    (fun a ha => div_nonneg (sub_nonneg.mpr (hX a ha)) hu.le)
    (fun a _ ha => by
      rw [Set.mem_ofPred_eq] at ha
      rw [le_div_iff₀ hu]
      linarith)
  have hE : d.expect (fun a => (u - X a) / u) = (u - d.expect X) / u := by
    have hs : ∑ a, d.pmf a = 1 := d.sum_one
    have hterm : ∀ a, d.pmf a * ((u - X a) / u) * u = d.pmf a * u - d.pmf a * X a := by
      intro a
      rw [mul_assoc, div_mul_cancel₀ _ hu.ne']
      ring
    rw [expect_eq_sum, expect_eq_sum, eq_div_iff hu.ne']
    simp only [smul_eq_mul]
    rw [Finset.sum_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  exact h.trans_eq hE

/-- The scalar inequality behind the comparison: `1 - r ≤ exp (-2 r^2)` for `r ≥ 0`. The map
`r ↦ (1 - r) exp (2 r^2)` has derivative `-exp (2 r^2) (2 r - 1)^2 ≤ 0`, so it is antitone and
stays below its value `1` at zero. -/
theorem one_sub_le_exp_neg_two_mul_sq {r : ℝ} (hr : 0 ≤ r) :
    1 - r ≤ Real.exp (-2 * r ^ 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (1 - y) * Real.exp (2 * y ^ 2))
      (-(Real.exp (2 * x ^ 2) * (2 * x - 1) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (2 * y ^ 2))
        (Real.exp (2 * x ^ 2) * (4 * x)) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).exp
      convert h using 1
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      first
        | (push_cast; ring)
        | ring
        | norm_num
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn (fun y : ℝ => (1 - y) * Real.exp (2 * y ^ 2)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hm := mul_nonneg (Real.exp_pos (2 * x ^ 2)).le (sq_nonneg (2 * x - 1))
      linarith
  have h0 : (1 - r) * Real.exp (2 * r ^ 2) ≤ (1 - 0) * Real.exp (2 * 0 ^ 2) :=
    hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  have h00 : (1 - 0 : ℝ) * Real.exp (2 * 0 ^ 2) = 1 := by norm_num
  have hprod : Real.exp (-2 * r ^ 2) * Real.exp (2 * r ^ 2) = 1 := by
    rw [← Real.exp_add, show -2 * r ^ 2 + 2 * r ^ 2 = 0 by ring, Real.exp_zero]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (2 * r ^ 2))
  rw [hprod]
  linarith

/-- For one draw, the Markov reversal bound is never weaker than the Hoeffding reversal bound
`exp (-2 μ^2 / (u - l)^2)` whenever the lower end of the payoff range is not positive. -/
theorem markov_reversal_le_hoeffding {l u μ : ℝ} (hl : l ≤ 0) (hu : 0 < u) (hμ : 0 ≤ μ) :
    (u - μ) / u ≤ Real.exp (-2 * μ ^ 2 / (u - l) ^ 2) := by
  have hr : 0 ≤ μ / u := div_nonneg hμ hu.le
  have h1 : (u - μ) / u = 1 - μ / u := by
    rw [sub_div, div_self hu.ne']
  have hul : u ≤ u - l := by linarith
  have hsq : μ ^ 2 / (u - l) ^ 2 ≤ μ ^ 2 / u ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg μ) (pow_pos hu 2) (pow_le_pow_left₀ hu.le hul 2)
  have h2 : -2 * (μ / u) ^ 2 ≤ -2 * μ ^ 2 / (u - l) ^ 2 := by
    rw [div_pow, mul_div_assoc]
    linarith
  rw [h1]
  exact (one_sub_le_exp_neg_two_mul_sq hr).trans (Real.exp_le_exp.mpr h2)

/-- The two one-draw reversal bounds in order: the realized-loss probability is at most the
Markov bound, which is at most the Hoeffding bound of `probEvent_payoff_reversal_le`. -/
theorem probEvent_payoff_reversal_le_markov_le_hoeffding (d : FinDist α) (X : α → ℝ)
    {l u : ℝ} (hX : ∀ a ∈ d.support, l ≤ X a ∧ X a ≤ u) (hl : l ≤ 0) (hu : 0 < u)
    (hmean : 0 ≤ d.expect X) :
    d.probEvent {a | X a ≤ 0} ≤ (u - d.expect X) / u ∧
      (u - d.expect X) / u ≤ Real.exp (-2 * (d.expect X) ^ 2 / (u - l) ^ 2) :=
  ⟨probEvent_payoff_reversal_le_markov d X (fun a ha => (hX a ha).2) hu,
    markov_reversal_le_hoeffding hl hu hmean⟩

end OneDraw

section ManyPeriods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Under an independent product law, the expectation of a product of coordinate functions
is the product of the coordinate expectations. -/
theorem expect_productD_prod (d : ∀ i, FinDist (β i)) (f : ∀ i, β i → ℝ) :
    (productD d).expect (fun x => ∏ i, f i (x i)) = ∏ i, (d i).expect (f i) := by
  simp only [expect_eq_sum, smul_eq_mul]
  have hx : ∀ x : (∀ i, β i),
      (productD d).pmf x * ∏ i, f i (x i) = ∏ i, (d i).pmf (x i) * f i (x i) := by
    intro x
    rw [Finset.prod_mul_distrib]
    rfl
  simp_rw [hx]
  rw [← Fintype.piFinset_univ]
  exact (Finset.prod_univ_sum (fun _ => Finset.univ) (fun i b => (d i).pmf b * f i b)).symm

/-- The exponential-moment bound behind `probEvent_sum_reversal_le`, for an arbitrary
nonnegative tilt `t`. -/
theorem probEvent_sum_nonpos_le_exp (d : ∀ i, FinDist (β i)) (X : ∀ i, β i → ℝ) {l u : ℝ}
    (hX : ∀ i, ∀ b ∈ (d i).support, l ≤ X i b ∧ X i b ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    (productD d).probEvent {x | ∑ i, X i (x i) ≤ 0} ≤
      Real.exp (-t * ∑ i, (d i).expect (X i) +
        (Fintype.card ι : ℝ) * (((u - l) / 2) ^ 2 * t ^ 2 / 2)) := by
  have h1 : (productD d).probEvent {x | ∑ i, X i (x i) ≤ 0} ≤
      (productD d).expect (fun x => ∏ i, Real.exp (-t * X i (x i))) := by
    apply probEvent_le_expect_of_le
    · exact fun x _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    · intro x _ hx
      rw [Set.mem_ofPred_eq] at hx
      rw [← Real.exp_sum]
      apply Real.one_le_exp
      rw [← Finset.mul_sum]
      nlinarith
  have h2 : ∀ i, (d i).expect (fun b => Real.exp (-t * X i b)) ≤
      Real.exp (-t * (d i).expect (X i) + ((u - l) / 2) ^ 2 * t ^ 2 / 2) := by
    intro i
    have hh := expect_exp_centered_le (d i) (X i) (hX i) (-t)
    rw [neg_sq] at hh
    have hfac : ∀ E : ℝ, (d i).expect (fun b => Real.exp (-t * X i b)) =
        Real.exp (-t * E) * (d i).expect (fun b => Real.exp (-t * (X i b - E))) := by
      intro E
      simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show -t * X i b = -t * E + -t * (X i b - E) by ring, Real.exp_add]
      ring
    rw [hfac ((d i).expect (X i)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
  calc (productD d).probEvent {x | ∑ i, X i (x i) ≤ 0}
      ≤ ∏ i, (d i).expect (fun b => Real.exp (-t * X i b)) :=
        h1.trans_eq (expect_productD_prod d fun i b => Real.exp (-t * X i b))
    _ ≤ ∏ i, Real.exp (-t * (d i).expect (X i) + ((u - l) / 2) ^ 2 * t ^ 2 / 2) :=
        Finset.prod_le_prod (fun i _ => expect_nonneg _ _ fun b => (Real.exp_pos _).le)
          fun i _ => h2 i
    _ = Real.exp (∑ i, (-t * (d i).expect (X i) + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-t * ∑ i, (d i).expect (X i) +
          (Fintype.card ι : ℝ) * (((u - l) / 2) ^ 2 * t ^ 2 / 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]

/-- Many-period reversal bound. Over `n` independent periods with per-period payoff
advantages in `[l, u]` and total expected advantage `M ≥ 0`, the total realized advantage is
nonpositive with probability at most `exp (-2 M^2 / (n (u - l)^2))`. Independence is across
periods; within a period the competing policies' payoffs may be correlated. -/
theorem probEvent_sum_reversal_le (d : ∀ i, FinDist (β i)) (X : ∀ i, β i → ℝ) {l u : ℝ}
    (hX : ∀ i, ∀ b ∈ (d i).support, l ≤ X i b ∧ X i b ≤ u) (hlu : l < u)
    (hmean : 0 ≤ ∑ i, (d i).expect (X i)) :
    (productD d).probEvent {x | ∑ i, X i (x i) ≤ 0} ≤
      Real.exp (-2 * (∑ i, (d i).expect (X i)) ^ 2 /
        ((Fintype.card ι : ℝ) * (u - l) ^ 2)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · rw [hn, Nat.cast_zero, zero_mul, div_zero, Real.exp_zero]
    exact probEvent_le_one _ _
  · have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
    have hw : 0 < u - l := sub_pos.mpr hlu
    set M := ∑ i, (d i).expect (X i) with hM
    have hn0 : (Fintype.card ι : ℝ) ≠ 0 := hn'.ne'
    have hw0 : u - l ≠ 0 := hw.ne'
    have ht : 0 ≤ 4 * M / ((Fintype.card ι : ℝ) * (u - l) ^ 2) :=
      div_nonneg (mul_nonneg (by norm_num) hmean) (mul_pos hn' (pow_pos hw 2)).le
    refine (probEvent_sum_nonpos_le_exp d X hX ht).trans_eq (congrArg Real.exp ?_)
    first
      | (field_simp; ring)
      | field_simp

/-- i.i.d. reversal bound. Over `n` independent draws from the same law, with payoff advantage
in `[l, u]` and mean advantage `E X ≥ 0`, the total realized advantage is nonpositive with
probability at most `exp (-2 n (E X)^2 / (u - l)^2)`. -/
theorem probEvent_iid_reversal_le {α : Type*} [Fintype α] [DecidableEq α] (d : FinDist α)
    (X : α → ℝ) {l u : ℝ} (hX : ∀ a ∈ d.support, l ≤ X a ∧ X a ≤ u) (hlu : l < u)
    (hmean : 0 ≤ d.expect X) :
    (productD (fun _ : ι => d)).probEvent {x | ∑ i, X (x i) ≤ 0} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * (d.expect X) ^ 2 / (u - l) ^ 2) := by
  have h := probEvent_sum_reversal_le (fun _ : ι => d) (fun _ => X) (fun _ => hX) hlu
    (Finset.sum_nonneg fun _ _ => hmean)
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hw : (u - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hlu).ne'
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
  · rw [h0]
    simp
  · rw [div_eq_div_iff (mul_ne_zero h0 hw) hw]
    ring

end ManyPeriods

end MathEconLib.Probability.FinDist
