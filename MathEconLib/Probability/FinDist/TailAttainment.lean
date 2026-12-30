/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.BayesianTailRestart
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attained finite tail thresholds and mean–variance envelopes

For a tail mass in `(0,1]`, a capped law attains the Rockafellar–Uryasev
threshold bound at an observed loss. Fractional mass on the threshold atom
handles ties and null states. No new distribution or CVaR carrier is introduced:
the result identifies a greatest capped expectation and a least threshold
expression. The previously supplied common-threshold bound is reused.

The distribution-free mean–variance comparison is a squared form of the
Cauchy–Schwarz tail bound. It controls signed losses as well as nonnegative
ones. Equality at two-point losses shows the moment envelope is sharp.

Reference: R. T. Rockafellar and S. Uryasev, *Conditional value-at-risk for
general loss distributions* (2002), DOI 10.1016/S0378-4266(02)00271-6.
-/

@[expose] public noncomputable section

open BigOperators Finset

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S]

/-- Prior mass strictly above a threshold. -/
private def above (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t < x i then p.pmf i else 0

/-- Prior mass exactly at the threshold. -/
private def atom (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if x i = t then p.pmf i else 0

/-- Prior mass weakly above a threshold. -/
private def weakAbove (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t ≤ x i then p.pmf i else 0

private theorem weakAbove_eq (p : FinDist S) (x : S → ℝ) (t : ℝ) :
    weakAbove p x t = above p x t + atom p x t := by
  unfold weakAbove above atom
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) t with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h.le, h, h.ne']

/-- An observed threshold whose strict upper mass is below the requested tail
mass and whose weak upper mass is at least that mass. The threshold carries
positive mass, even when some listed losses are null states. -/
private theorem exists_cut (p : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ i : S, above p x (x i) < τ ∧ τ ≤ weakAbove p x (x i) := by
  classical
  obtain ⟨a, _⟩ := p.exists_pmf_pos
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image univ x ⟨a, mem_univ a⟩
  have hmin : weakAbove p x (x m) = 1 := by
    unfold weakAbove
    rw [← p.sum_one]
    apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (hm j hj)
  let candidates := univ.filter (fun i ↦ τ ≤ weakAbove p x (x i))
  have hn : candidates.Nonempty :=
    ⟨m, mem_filter.mpr ⟨mem_univ _, by rw [hmin]; exact hu⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image candidates x hn
  have hge := (mem_filter.mp hi).2
  refine ⟨i, ?_, hge⟩
  by_contra! ha
  let larger := univ.filter (fun j ↦ x i < x j)
  have hlarge : larger.Nonempty := by
    by_contra hn'
    have hz : above p x (x i) = 0 := by
      unfold above
      apply Finset.sum_eq_zero
      intro j _
      apply if_neg
      intro h
      exact hn' ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    linarith
  obtain ⟨j, hj, hleast⟩ := Finset.exists_min_image larger x hlarge
  have hij := (mem_filter.mp hj).2
  have he : weakAbove p x (x j) = above p x (x i) := by
    unfold weakAbove above
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x i < x k
    · rw [if_pos hk, if_pos (hleast k (mem_filter.mpr ⟨mem_univ _, hk⟩))]
    · rw [if_neg hk, if_neg (not_le.mpr (lt_of_le_of_lt (le_of_not_gt hk) hij))]
  have hj' : j ∈ candidates := mem_filter.mpr ⟨mem_univ _, by rw [he]; exact ha⟩
  exact (not_lt_of_ge (hmax j hj')) hij

private def density (x : S → ℝ) (t a : ℝ) (i : S) : ℝ :=
  if t < x i then 1 else if x i = t then a else 0

private theorem density_bounds (x : S → ℝ) (t a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (i : S) : 0 ≤ density x t a i ∧ density x t a i ≤ 1 := by
  unfold density
  split_ifs <;> constructor <;> linarith

private theorem density_sum (p : FinDist S) (x : S → ℝ) (t a : ℝ) :
    (∑ i, p.pmf i * density x t a i) = above p x t + a * atom p x t := by
  unfold above atom
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) t with h | h | h
  · simp [density, h.not_gt, h.ne]
  · simp [density, h, mul_comm]
  · simp [density, h, h.ne']

/-- The exact upper-tail capped-law maximum equals the exact minimum threshold
envelope. Both are attained, including at ties, with no full-support premise.
The quantile atom may be split fractionally. -/
theorem tail_threshold_attained (p : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ (i : S) (q : FinDist S),
      0 < p.expect (fun j ↦ if x j = x i then 1 else 0) ∧
      (∀ j, τ * q.pmf j ≤ p.pmf j) ∧
      q.expect x = x i + p.expect (fun j ↦ max 0 (x j - x i)) / τ ∧
      (∀ r : FinDist S, (∀ j, τ * r.pmf j ≤ p.pmf j) → r.expect x ≤ q.expect x) ∧
      ∀ t : ℝ, q.expect x ≤ t + p.expect (fun j ↦ max 0 (x j - t)) / τ := by
  classical
  obtain ⟨i, hlt, hge⟩ := exists_cut p x τ hτ hu
  let t := x i
  change above p x t < τ at hlt
  change τ ≤ weakAbove p x t at hge
  rw [weakAbove_eq] at hge
  have hatom : 0 < atom p x t := by linarith
  let a := (τ - above p x t) / atom p x t
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlt.le) hatom.le
  have hau : a ≤ 1 := by
    unfold a
    apply (div_le_iff₀ hatom).2
    linarith
  have hs : (∑ j, p.pmf j * density x t a j) = τ := by
    rw [density_sum]
    unfold a
    rw [div_mul_cancel₀ _ hatom.ne']
    ring
  let q : FinDist S := ⟨fun j ↦ p.pmf j * density x t a j / τ, by
    constructor
    · intro j
      exact div_nonneg (mul_nonneg (p.nonneg j) (density_bounds x t a ha hau j).1) hτ.le
    · rw [← Finset.sum_div, hs, div_self hτ.ne']⟩
  have hq (j : S) : τ * q.pmf j = p.pmf j * density x t a j := by
    change τ * (p.pmf j * density x t a j / τ) = _
    field_simp
  have hc (j : S) : τ * q.pmf j ≤ p.pmf j := by
    rw [hq]
    exact mul_le_of_le_one_right (p.nonneg j) (density_bounds x t a ha hau j).2
  have he : τ * q.expect (fun j ↦ x j - t) = p.expect (fun j ↦ max 0 (x j - t)) := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, hq]
    rcases lt_trichotomy (x j) t with h | h | h
    · simp [density, h.not_gt, h.ne, max_eq_left (sub_nonpos.mpr h.le)]
    · simp [density, h]
    · simp [density, h, max_eq_right (sub_nonneg.mpr h.le)]
  rw [expect_sub, expect_const] at he
  have he' : q.expect x - t = p.expect (fun j ↦ max 0 (x j - t)) / τ :=
    (eq_div_iff hτ.ne').2 (by rw [mul_comm]; exact he)
  have eq : q.expect x = t + p.expect (fun j ↦ max 0 (x j - t)) / τ := by linarith
  have hmass : p.expect (fun j ↦ if x j = x i then 1 else 0) = atom p x t := by
    simp only [expect_eq_sum, smul_eq_mul, atom, t]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hpos : 0 < p.expect (fun j ↦ if x j = x i then 1 else 0) := by
    rw [hmass]
    exact hatom
  refine ⟨i, q, hpos, hc, eq, ?_, ?_⟩
  · intro r hr
    rw [eq]
    exact tail_law_le_threshold p r τ x t hτ hr
  · intro z
    exact tail_law_le_threshold p q τ x z hτ hc

private def likelihood (p q : FinDist S) (τ : ℝ) (i : S) : ℝ :=
  τ * q.pmf i / p.pmf i

private theorem mul_likelihood (p q : FinDist S) (τ : ℝ) (hτ : 0 < τ)
    (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) (i : S) :
    p.pmf i * likelihood p q τ i = τ * q.pmf i := by
  by_cases hp : p.pmf i = 0
  · have h := hc i
    rw [hp] at h
    have hz : q.pmf i = 0 := by
      rcases (q.nonneg i).eq_or_lt with hz | hz
      · exact hz.symm
      · exact False.elim ((not_lt_of_ge h) (mul_pos hτ hz))
    simp [likelihood, hp, hz]
  · unfold likelihood
    field_simp

private theorem likelihood_bounds (p q : FinDist S) (τ : ℝ) (hτ : 0 < τ)
    (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) (i : S) :
    0 ≤ likelihood p q τ i ∧ likelihood p q τ i ≤ 1 := by
  unfold likelihood
  constructor
  · exact div_nonneg (mul_nonneg hτ.le (q.nonneg i)) (p.nonneg i)
  · rcases (p.nonneg i).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (div_le_iff₀ hp).2 (by simpa using hc i)

/-- A capped upper-tail law can differ from the prior mean by at most the sharp
mean–variance envelope, in squared form. This form includes the full-tail and
zero-variance cases without dividing by either. -/
theorem tail_mean_variance (p q : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) :
    (τ * (q.expect x - p.expect x)) ^ 2 ≤
      τ * (1 - τ) * p.expect (fun i ↦ (x i - p.expect x) ^ 2) := by
  let d := likelihood p q τ
  let z := fun i ↦ x i - p.expect x
  have hprod (i : S) : p.pmf i * d i = τ * q.pmf i :=
    mul_likelihood p q τ hτ hc i
  have hd (i : S) : 0 ≤ d i ∧ d i ≤ 1 := likelihood_bounds p q τ hτ hc i
  have hsumd : (∑ i, p.pmf i * d i) = τ := by
    simp_rw [hprod, ← Finset.mul_sum, q.sum_one, mul_one]
  have hz : p.expect z = 0 := by
    unfold z
    rw [expect_sub, expect_const, sub_self]
  have hqz : q.expect z = q.expect x - p.expect x := by
    unfold z
    rw [expect_sub, expect_const]
  have hcross : (∑ i, p.pmf i * (d i - τ) * z i) =
      τ * (q.expect x - p.expect x) := by
    calc
      _ = ∑ i, (τ * (q.pmf i * z i) - τ * (p.pmf i * z i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show τ * (q.pmf i * z i) = (τ * q.pmf i) * z i by ring, ← hprod]
        ring
      _ = τ * q.expect z - τ * p.expect z := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum, expect_eq_sum, smul_eq_mul]
      _ = _ := by rw [hz, hqz]; ring
  have hcenter : (∑ i, p.pmf i * (d i - τ)^2) ≤ τ * (1-τ) := by
    calc
      _ ≤ ∑ i, ((1 - 2 * τ) * (p.pmf i * d i) + τ^2 * p.pmf i) := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (hd i).2 (mul_nonneg (p.nonneg i) (hd i).1)
        nlinarith only [h]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumd, p.sum_one]
        ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i ↦ p.pmf i * (d i - τ) * z i)
    (f := fun i ↦ p.pmf i * (d i - τ)^2)
    (g := fun i ↦ p.pmf i * (z i)^2)
    (fun i _ ↦ mul_nonneg (p.nonneg i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (p.nonneg i) (sq_nonneg _))
    (fun i _ ↦ le_of_eq (by ring))
  rw [hcross] at hcs
  have hm := mul_le_mul_of_nonneg_right hcenter
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.nonneg i) (sq_nonneg (z i)))
  exact hcs.trans (by simpa only [expect_eq_sum, smul_eq_mul, z] using hm)

/-- At full tail mass the upper-tail law has the same expectation as the prior. -/
theorem tail_mean_full (p q : FinDist S) (x : S → ℝ)
    (hc : ∀ i, q.pmf i ≤ p.pmf i) : q.expect x = p.expect x := by
  have h := tail_mean_variance p q x 1 (by norm_num) (by simpa using hc)
  simp at h
  nlinarith

private def bern (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : FinDist Bool :=
  ⟨fun b ↦ if b then t else 1-t, by
    constructor
    · intro b
      cases b
      · exact sub_nonneg.mpr h₁
      · exact h₀
    · rw [Fintype.sum_bool] <;> simp <;> ring⟩

private theorem expect_bern (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (f : Bool → ℝ) :
    (bern t h₀ h₁).expect f = t * f true + (1 - t) * f false := by
  rw [expect_eq_sum, Fintype.sum_bool] <;> rfl

/-- For every positive admissible tail mass, a Bernoulli loss and its
high-loss point mass attain the squared mean–variance envelope. -/
theorem tail_mean_variance_sharp (τ : ℝ) (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ (p q : FinDist Bool) (x : Bool → ℝ),
      (∀ i, τ * q.pmf i ≤ p.pmf i) ∧
      (∀ r : FinDist Bool, (∀ i, τ * r.pmf i ≤ p.pmf i) → r.expect x ≤ q.expect x) ∧
      (τ * (q.expect x - p.expect x))^2 =
        τ * (1-τ) * p.expect (fun i ↦ (x i - p.expect x)^2) := by
  let p := bern τ hτ.le hu
  let q := bern 1 (by norm_num) (by norm_num)
  let x := fun b : Bool ↦ if b then (1 : ℝ) else 0
  refine ⟨p, q, x, ?_, ?_, ?_⟩
  · intro b
    change τ * (if b then 1 else 1-1) ≤ (if b then τ else 1-τ)
    cases b <;> norm_num <;> linarith
  · intro r _
    have h := r.expect_mono x (fun _ ↦ 1) (fun b ↦ by cases b <;> simp [x])
    rw [expect_const] at h
    have hq : q.expect x = 1 := by norm_num [q, x, expect_bern]
    rwa [hq]
  · norm_num [p, q, x, expect_bern] <;> ring

/-- Equal mean and variance need not imply equal upper-tail optimal values.
At mass one half, the symmetric risk has value one, the asymmetric risk
value one half. Every stated tail value is attained by a capped law. -/
theorem equal_moments_distinct_tail :
    ∃ (p₁ p₂ q₁ q₂ : FinDist Bool) (x₁ x₂ : Bool → ℝ),
      p₁.expect x₁ = 0 ∧ p₂.expect x₂ = 0 ∧
      p₁.expect (fun i ↦ (x₁ i - p₁.expect x₁)^2) = 1 ∧
      p₂.expect (fun i ↦ (x₂ i - p₂.expect x₂)^2) = 1 ∧
      (∀ i, (1/2 : ℝ) * q₁.pmf i ≤ p₁.pmf i) ∧
      (∀ i, (1/2 : ℝ) * q₂.pmf i ≤ p₂.pmf i) ∧
      q₁.expect x₁ = 1 ∧ q₂.expect x₂ = 1/2 ∧
      (∀ r : FinDist Bool, (∀ i, (1/2 : ℝ) * r.pmf i ≤ p₁.pmf i) →
        r.expect x₁ ≤ 1) ∧
      (∀ r : FinDist Bool, (∀ i, (1/2 : ℝ) * r.pmf i ≤ p₂.pmf i) →
        r.expect x₂ ≤ 1/2) := by
  let p₁ := bern (1/2) (by norm_num) (by norm_num)
  let p₂ := bern (1/5) (by norm_num) (by norm_num)
  let q₁ := bern 1 (by norm_num) (by norm_num)
  let q₂ := bern (2/5) (by norm_num) (by norm_num)
  let x₁ := fun b : Bool ↦ if b then (1 : ℝ) else -1
  let x₂ := fun b : Bool ↦ if b then (2 : ℝ) else -1/2
  refine ⟨p₁, p₂, q₁, q₂, x₁, x₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [p₁, x₁, expect_bern]
  · norm_num [p₂, x₂, expect_bern]
  · norm_num [p₁, x₁, expect_bern]
  · norm_num [p₂, x₂, expect_bern]
  · intro b
    change (1/2 : ℝ) * (if b then 1 else 1-1) ≤ (if b then 1/2 else 1-1/2)
    cases b <;> norm_num
  · intro b
    change (1/2 : ℝ) * (if b then 2/5 else 1-2/5) ≤ (if b then 1/5 else 1-1/5)
    cases b <;> norm_num
  · norm_num [q₁, x₁, expect_bern]
  · norm_num [q₂, x₂, expect_bern]
  · intro r hr
    have h := tail_law_le_threshold p₁ r (1/2) x₁ 1 (by norm_num) hr
    norm_num [p₁, x₁, expect_bern] at h
    exact h
  · intro r hr
    have h := tail_law_le_threshold p₂ r (1/2) x₂ (-1/2) (by norm_num) hr
    norm_num [p₂, x₂, expect_bern] at h
    exact h

end MathEconLib.Probability.FinDist
