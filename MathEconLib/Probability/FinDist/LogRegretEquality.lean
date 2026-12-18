/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.GarblingKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Ring

/-!
# Equality in log-regret data processing

`GarblingKernel.logRegret_garble_le` shows that garbling both laws through one
state-independent kernel cannot increase log regret (the finite KL divergence).
This file characterizes **exactly when nothing is lost**.

## Main statements

* `logSum_eq_iff` (equality in the log-sum inequality): for nonnegative `a b`
  with `b i = 0 → a i = 0`,
  `A * log (A / B) = ∑ i, a i * log (a i / b i)` iff `a i * B = A * b i` for every
  `i`, where `A = ∑ a`, `B = ∑ b`: the two vectors are proportional.
* `logRegret_garble_eq_of_ratio` (sufficiency ⇒ equality, **no hypotheses**): if
  for every fine signal `y` and every coarse signal `z` that `y` can reach
  (`K y z ≠ 0`), `μ y * (garble K ν) z = (garble K μ) z * ν y`, then garbling
  preserves log regret. In words: the likelihood ratio `μ y / ν y` is a function
  of the coarse signal alone, so `z` is a sufficient statistic for the pair
  `{μ, ν}`.
* `logRegret_garble_eq_iff` (exact characterization): under the support
  condition `ν y = 0 → μ y = 0`, garbling preserves log regret **iff** that ratio
  condition holds. `logRegret_garble_lt_iff` is the strict form: garbling strictly
  loses log regret iff some fine signal's ratio differs from its coarse signal's.
* `logRegret_garble_const_eq_iff`: a constant kernel preserves log regret iff
  `μ = ν` (under support), so it is strict for every distinct pair.

## Sharpness of the hypotheses

* The ratio condition needs no support hypothesis to imply equality
  (`logRegret_garble_eq_of_ratio`), so the backward direction is unconditional.
* The forward direction needs the support condition:
  `logRegret_garble_eq_iff_support_necessary` gives laws on `Fin 4` violating
  support where a constant kernel preserves log regret (both sides `0`, by
  cancellation `⅓ log ½ + ⅓ log 2 = 0` under Lean's `log 0 = 0` convention) yet
  the ratio condition fails. `logSum_eq_iff_support_necessary` is the same
  example for the bare log-sum inequality.
* Zero mass: where `(garble K ν) z = 0` the condition is vacuous and both sides
  of the per-signal log-sum identity vanish, so no positivity of `ν` on the
  coarse alphabet is assumed.

## Labels

Classical. The equality case of the log-sum inequality is standard
(Cover–Thomas, Theorem 2.7.1), and equality in data processing for relative
entropy iff the garbling is sufficient is Kullback–Leibler (1951, Theorem 4.1)
for this finite setting. No novelty is claimed; the contribution is the exact
finite Lean statement with each hypothesis shown necessary.

## References

* Solomon Kullback, Richard A. Leibler (1951), *On Information and
  Sufficiency*, *Annals of Mathematical Statistics* **22**(1), 79–86.
  [DOI](https://doi.org/10.1214/aoms/1177729694).
* Thomas M. Cover, Joy A. Thomas (2006), *Elements of Information Theory*,
  2nd ed., Wiley, Theorem 2.7.1 (log-sum inequality) and Section 2.9
  (sufficient statistics).
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.GarblingKernel

open MathEconLib.Probability.ScoreRegret

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

section LogSumEquality

/-- Strict form of `log x ≥ 1 - x⁻¹` away from `x = 1`. -/
private theorem one_sub_inv_lt_log {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    1 - x⁻¹ < Real.log x := by
  have hinv1 : x⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) hinv1
  rw [Real.log_inv] at h
  linarith

/-- **Equality in the log-sum inequality.** For nonnegative `a b` with the
support condition `b i = 0 → a i = 0`, equality in `logSum_le` holds iff `a` is
proportional to `b`: `a i * B = A * b i` for every `i`. When `A = 0` both sides
are `0` and the condition holds trivially. -/
theorem logSum_eq_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsupp : ∀ i, b i = 0 → a i = 0) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i))
        = ∑ i, a i * Real.log (a i / b i)
      ↔ ∀ i, a i * (∑ j, b j) = (∑ j, a j) * b i := by
  set A := ∑ i, a i with hA
  set B := ∑ i, b i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hai : ∀ i, a i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (fun i _ => ha i)).mp hAeq.symm
      exact fun i => h i (Finset.mem_univ i)
    refine iff_of_true ?_ fun i => ?_
    · simp [hai, ← hAeq]
    · rw [hai i, ← hAeq]
      ring
  have hBpos : 0 < B := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => hb i : (0 : ℝ) ≤ B)
      with hBeq | hBpos
    · exfalso
      have hbi : ∀ i, b i = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ) (fun i _ => hb i)).mp hBeq.symm
        exact fun i => h i (Finset.mem_univ i)
      have : A = 0 := Finset.sum_eq_zero fun i _ => hsupp i (hbi i)
      linarith
    · exact hBpos
  -- Per-term slack in `log x ≥ 1 - x⁻¹`; the corrections telescope.
  let s : ι → ℝ := fun i =>
    a i * Real.log (a i / b i) - a i + A * b i / B - a i * Real.log (A / B)
  have hs_apply : ∀ i, s i
      = a i * Real.log (a i / b i) - a i + A * b i / B - a i * Real.log (A / B) :=
    fun i => rfl
  -- Each slack vanishes exactly at proportionality (and is nonnegative).
  have hs : ∀ i, 0 ≤ s i ∧ (s i = 0 ↔ a i * B = A * b i) := by
    intro i
    rcases eq_or_lt_of_le (ha i) with hai | haipos
    · have hsi : s i = A * b i / B := by
        rw [hs_apply, ← hai]
        ring
      rw [hsi, ← hai, zero_mul, div_eq_zero_iff, or_iff_left hBpos.ne']
      exact ⟨div_nonneg (mul_nonneg hA0 (hb i)) hBpos.le, eq_comm⟩
    · have hbipos : 0 < b i := by
        rcases eq_or_lt_of_le (hb i) with hbi | hbipos
        · rw [hsupp i hbi.symm] at haipos
          exact absurd haipos (lt_irrefl 0)
        · exact hbipos
      have hx : (0 : ℝ) < (a i / b i) / (A / B) :=
        div_pos (div_pos haipos hbipos) (div_pos hApos hBpos)
      have hinv : a i * ((a i / b i) / (A / B))⁻¹ = A * b i / B := by
        field_simp
      have hsx : s i = a i * (Real.log ((a i / b i) / (A / B))
          - (1 - ((a i / b i) / (A / B))⁻¹)) := by
        rw [hs_apply, Real.log_div (div_ne_zero haipos.ne' hbipos.ne')
          (div_ne_zero hApos.ne' hBpos.ne')]
        linear_combination (-1 : ℝ) * hinv
      have hprop : (a i / b i) / (A / B) = 1 ↔ a i * B = A * b i := by
        rw [div_eq_one_iff_eq (div_ne_zero hApos.ne' hBpos.ne'),
          div_eq_div_iff hbipos.ne' hBpos.ne']
      refine ⟨?_, ?_⟩
      · rw [hsx]
        exact mul_nonneg haipos.le
          (by linarith [Real.one_sub_inv_le_log_of_pos hx])
      · rw [← hprop]
        constructor
        · intro h0
          rw [hsx] at h0
          have hlog : Real.log ((a i / b i) / (A / B))
              = 1 - ((a i / b i) / (A / B))⁻¹ := by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h haipos.ne'
            · linarith
          by_contra hne
          have := one_sub_inv_lt_log hx hne
          linarith
        · intro h1
          rw [hsx, h1, Real.log_one, inv_one]
          ring
  have hsum : ∑ i, s i
      = (∑ i, a i * Real.log (a i / b i)) - A * Real.log (A / B) := by
    have hcorr : ∑ i, A * b i / B = A := by
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hB]
      field_simp
    simp only [hs_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcorr,
      ← Finset.sum_mul, ← hA]
    ring
  constructor
  · intro heq i
    have hzero : ∑ i, s i = 0 := by
      rw [hsum]
      linarith
    exact ((hs i).2).mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => (hs j).1)).mp hzero i (Finset.mem_univ i))
  · intro h
    have hzero : ∑ i, s i = 0 :=
      Finset.sum_eq_zero fun i _ => ((hs i).2).mpr (h i)
    rw [hsum] at hzero
    linarith

/-- **Falsifier: equality in log-sum needs the support condition.** With
`a = (⅓, ⅓, ⅓, 0)` and `b = (⅔, 0, ⅙, ⅙)`, the support condition fails at
index `1`, both sides of the log-sum inequality are `0` (by cancellation
`⅓ log ½ + ⅓ log 2 = 0` under `log 0 = 0`), yet `a` is not proportional to `b`. -/
theorem logSum_eq_iff_support_necessary :
    ∃ a b : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i)
      ∧ (¬ ∀ i, b i = 0 → a i = 0)
      ∧ (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i))
          = ∑ i, a i * Real.log (a i / b i)
      ∧ ¬ ∀ i, a i * (∑ j, b j) = (∑ j, a j) * b i := by
  refine ⟨![1 / 3, 1 / 3, 1 / 3, 0], ![2 / 3, 0, 1 / 6, 1 / 6], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have := h 1 (by simp)
    norm_num at this
  · have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
    norm_num [hlog, Real.log_inv]
  · intro h
    have := h 3
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons] at this
    norm_num at this

end LogSumEquality

section GarblingEquality

/-- Each fine signal's log-regret term splits over the coarse signals it can
reach. Unlike the per-term bound in `logRegret_garble_le`, this needs no support
condition: `(μ y * K y z) / (ν y * K y z) = μ y / ν y` whenever `K y z ≠ 0`, also
when `ν y = 0` (both sides are then `0`). -/
theorem logRegret_eq_sum_fiber (K : Y → FinDist Z) (μ ν : FinDist Y) :
    ∑ z, ∑ y, (μ y * K y z) * Real.log ((μ y * K y z) / (ν y * K y z))
      = logRegret μ ν := by
  have hterm : ∀ y z, (μ y * K y z) * Real.log ((μ y * K y z) / (ν y * K y z))
      = K y z * (μ y * Real.log (μ y / ν y)) := by
    intro y z
    by_cases hK : K y z = 0
    · simp [hK]
    · rw [mul_div_mul_right _ _ hK]
      ring
  rw [Finset.sum_comm]
  unfold logRegret
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hterm]
  have hK1 : (∑ z, K y z) = 1 := (K y).sum_one
  rw [← Finset.sum_mul, hK1, one_mul]

/-- The ratio condition: every fine signal `y` has the same likelihood ratio as
each coarse signal `z` it can reach, written without division as
`μ y * (garble K ν) z = (garble K μ) z * ν y`. It says the coarse signal is a
sufficient statistic for the pair `{μ, ν}`. -/
def RatioPreserved (K : Y → FinDist Z) (μ ν : FinDist Y) : Prop :=
  ∀ y z, K y z ≠ 0 → μ y * garble K ν z = garble K μ z * ν y

/-- **Sufficiency ⇒ no loss, unconditionally.** If the ratio condition holds,
garbling preserves log regret. No support condition is needed: at a coarse
signal with `(garble K ν) z = 0` both sides of the per-signal log-sum identity
vanish under `log 0 = 0`, and at a coarse signal with positive `ν`-mass the
ratio condition itself forces `μ y = 0` wherever `ν y = 0` on the fiber. -/
theorem logRegret_garble_eq_of_ratio (K : Y → FinDist Z) (μ ν : FinDist Y)
    (h : RatioPreserved K μ ν) :
    logRegret (garble K μ) (garble K ν) = logRegret μ ν := by
  rw [← logRegret_eq_sum_fiber K μ ν]
  show ∑ z, garble K μ z * Real.log (garble K μ z / garble K ν z) = _
  refine Finset.sum_congr rfl fun z _ => ?_
  have hμK : ∀ y, 0 ≤ μ y * K y z := fun y =>
    mul_nonneg (show (0 : ℝ) ≤ μ y from μ.nonneg y)
      (show (0 : ℝ) ≤ K y z from (K y).nonneg z)
  have hνK : ∀ y, 0 ≤ ν y * K y z := fun y =>
    mul_nonneg (show (0 : ℝ) ≤ ν y from ν.nonneg y)
      (show (0 : ℝ) ≤ K y z from (K y).nonneg z)
  by_cases hB : garble K ν z = 0
  · have hfib : ∀ y, ν y * K y z = 0 := by
      rw [garble_apply] at hB
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (fun y _ => hνK y)).mp hB
      exact fun y => h0 y (Finset.mem_univ y)
    rw [hB]
    simp [hfib]
  · have hsuppz : ∀ y, ν y * K y z = 0 → μ y * K y z = 0 := by
      intro y hy
      by_cases hK : K y z = 0
      · rw [hK, mul_zero]
      · have hν : ν y = 0 := by
          rcases mul_eq_zero.mp hy with hν | hK'
          · exact hν
          · exact absurd hK' hK
        have hy' := h y z hK
        rw [hν, mul_zero] at hy'
        rcases mul_eq_zero.mp hy' with hμ | hB'
        · rw [hμ, zero_mul]
        · exact absurd hB' hB
    rw [garble_apply, garble_apply]
    refine (logSum_eq_iff _ _ hμK hνK hsuppz).mpr fun y => ?_
    by_cases hK : K y z = 0
    · simp [hK]
    · have hy := h y z hK
      rw [garble_apply, garble_apply] at hy
      linear_combination (K y z) * hy

/-- **Equality in log-regret data processing.** Under the support condition,
garbling preserves log regret **iff** the coarse signal is sufficient for the
pair: every fine signal `y` and coarse signal `z` with `K y z ≠ 0` satisfy
`μ y * (garble K ν) z = (garble K μ) z * ν y`. The backward direction holds
without support (`logRegret_garble_eq_of_ratio`); the forward direction does
not (`logRegret_garble_eq_iff_support_necessary`). -/
theorem logRegret_garble_eq_iff (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) = logRegret μ ν
      ↔ RatioPreserved K μ ν := by
  refine ⟨fun heq => ?_, logRegret_garble_eq_of_ratio K μ ν⟩
  have hμK : ∀ z y, 0 ≤ μ y * K y z := fun z y =>
    mul_nonneg (show (0 : ℝ) ≤ μ y from μ.nonneg y)
      (show (0 : ℝ) ≤ K y z from (K y).nonneg z)
  have hνK : ∀ z y, 0 ≤ ν y * K y z := fun z y =>
    mul_nonneg (show (0 : ℝ) ≤ ν y from ν.nonneg y)
      (show (0 : ℝ) ≤ K y z from (K y).nonneg z)
  have hsuppz : ∀ z y, ν y * K y z = 0 → μ y * K y z = 0 := by
    intro z y hy
    rcases mul_eq_zero.mp hy with hν | hK
    · rw [hsupp y hν, zero_mul]
    · rw [hK, mul_zero]
  have hle : ∀ z ∈ Finset.univ,
      (∑ y, μ y * K y z) * Real.log ((∑ y, μ y * K y z) / (∑ y, ν y * K y z))
        ≤ ∑ y, (μ y * K y z) * Real.log ((μ y * K y z) / (ν y * K y z)) :=
    fun z _ => logSum_le _ _ (hμK z) (hνK z) (hsuppz z)
  have heq' : ∑ z, (∑ y, μ y * K y z)
        * Real.log ((∑ y, μ y * K y z) / (∑ y, ν y * K y z))
      = ∑ z, ∑ y, (μ y * K y z) * Real.log ((μ y * K y z) / (ν y * K y z)) := by
    rw [logRegret_eq_sum_fiber K μ ν]
    exact heq
  have hz := (Finset.sum_eq_sum_iff_of_le hle).mp heq'
  intro y z hK
  have hyz := (logSum_eq_iff _ _ (hμK z) (hνK z) (hsuppz z)).mp
    (hz z (Finset.mem_univ z)) y
  rw [garble_apply, garble_apply]
  apply mul_right_cancel₀ hK
  linear_combination hyz

/-- **Strict loss.** Under the support condition, garbling strictly decreases
log regret iff the ratio condition fails somewhere. -/
theorem logRegret_garble_lt_iff (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) < logRegret μ ν
      ↔ ¬ RatioPreserved K μ ν := by
  rw [← logRegret_garble_eq_iff K μ ν hsupp,
    lt_iff_le_and_ne]
  exact and_iff_right (logRegret_garble_le K μ ν hsupp)

/-- Boundary: the identity kernel always satisfies the ratio condition (each
fine signal is its own coarse signal), recovering `logRegret_garble_pure`
from the characterization. -/
theorem ratioPreserved_pure [DecidableEq Y] (μ ν : FinDist Y) :
    RatioPreserved FinDist.pure μ ν := by
  intro y z hK
  rw [garble_pure, garble_pure]
  have hyz : y = z := by
    by_contra hne
    exact hK (by simp [hne])
  rw [hyz]
  ring

/-- Boundary: a constant kernel preserves log regret iff the two laws agree
(under support). So every distinct pair loses strictly under a constant kernel,
the opposite extreme to the identity kernel. -/
theorem logRegret_garble_const_eq_iff (ν₀ : FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble (fun _ => ν₀) μ) (garble (fun _ => ν₀) ν) = logRegret μ ν
      ↔ μ = ν := by
  rw [logRegret_garble_eq_iff _ μ ν hsupp]
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z, ν₀ z ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h1 : ∑ z, ν₀ z = 1 := ν₀.sum_one
      simp [hall] at h1
    apply FinDist.ext
    intro y
    have hy := h y z hz
    rw [garble_const, garble_const] at hy
    simp only [FinDist.pmf_eq_coe]
    exact mul_right_cancel₀ hz (by linear_combination hy)
  · rintro rfl
    intro y z _
    ring

/-- **Falsifier: the forward direction of `logRegret_garble_eq_iff` needs the
support condition.** On `Fin 4`, with `μ = (⅓, ⅓, ⅓, 0)` and
`ν = (⅔, 0, ⅙, ⅙)` (support fails at `1`), a constant kernel collapses both
laws, so coarse log regret is `0`; the fine log regret is also `0` because
`log 0 = 0` charges nothing at `1` and `⅓ log ½ + ⅓ log 2 = 0`. Equality holds,
yet the ratio condition fails at `y = 3`. -/
theorem logRegret_garble_eq_iff_support_necessary :
    ∃ (K : Fin 4 → FinDist Unit) (μ ν : FinDist (Fin 4)),
      (¬ ∀ y, ν y = 0 → μ y = 0)
        ∧ logRegret (garble K μ) (garble K ν) = logRegret μ ν
        ∧ ¬ RatioPreserved K μ ν := by
  let μ : FinDist (Fin 4) := ⟨![1 / 3, 1 / 3, 1 / 3, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
      norm_num⟩
  let ν : FinDist (Fin 4) := ⟨![2 / 3, 0, 1 / 6, 1 / 6], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
      norm_num⟩
  have hμ : ∀ i, μ i = (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) i := fun _ => rfl
  have hν : ∀ i, ν i = (![2 / 3, 0, 1 / 6, 1 / 6] : Fin 4 → ℝ) i := fun _ => rfl
  refine ⟨fun _ => FinDist.pure (), μ, ν, ?_, ?_, ?_⟩
  · intro h
    have := h 1 (by simp [hν])
    norm_num [hμ] at this
  · rw [logRegret_garble_const]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    unfold logRegret
    simp only [Fin.sum_univ_four, hμ, hν, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
    norm_num [hlog, Real.log_inv]
  · intro h
    have h3 := h 3 () (by simp)
    rw [garble_const, garble_const] at h3
    simp [hμ, hν] at h3

end GarblingEquality

end MathEconLib.Probability.GarblingKernel
