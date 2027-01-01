/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.CallMomentBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Minimum second moment given a European call payoff

Inverse of the sharp classical Lo upper envelope, using the finite native attaining laws
from CallMomentBound. The call observation is an expected undiscounted payoff under the
same law as the given first moment. No market or diffusion model is inferred.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.CallMomentBound

variable {Ω : Type*} [Fintype Ω]

/-- The minimum raw second moment for a prescribed call payoff. -/
def minSecondMoment (m K c : ℝ) : ℝ :=
  if c ≤ m / 2 then m ^ 2 + 4 * c * (c + K - m) else K * m ^ 2 / (m - c)

private theorem low_candidate (m K c : ℝ) (hK : 0 < K)
    (hc : 0 ≤ c) (hi : m - K ≤ c) (hl : c ≤ m / 2) :
    m ^ 2 ≤ m ^ 2 + 4 * c * (c + K - m) ∧
      m ^ 2 + 4 * c * (c + K - m) ≤ 2 * K * m ∧ 0 ≤ 2 * c - m + K := by
  have ha : 0 ≤ c + K - m := by linarith
  have hb : 0 ≤ 2 * c - m + K := by linarith
  have hd : 0 ≤ 2 * c - m + 2 * K := by linarith
  refine ⟨?_, ?_, hb⟩
  · nlinarith only [mul_nonneg hc ha]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 2 * c - m ≤ 0 by linarith) hd]

/-- Every law with positive mean and feasible call moment must have at least this second
moment. Both branches are necessary. -/
theorem minSecondMoment_le (μ : FinDist Ω) (X : Ω → ℝ) (m q K c : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hcall : μ.expect (fun ω ↦ payoff K (X ω)) = c)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (hK : 0 < K)
    (hc : 0 ≤ c) (hi : m - K ≤ c) (hcm : c < m)
    (hX : ∀ ω, 0 ≤ X ω) :
    minSecondMoment m K c ≤ q := by
  let r := Real.sqrt (q - 2 * K * m + K ^ 2)
  have hrad : 0 ≤ q - 2 * K * m + K ^ 2 := by nlinarith only [hq0, sq_nonneg (m - K)]
  have hr2 : r ^ 2 = q - 2 * K * m + K ^ 2 := Real.sq_sqrt hrad
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsym : c ≤ (m - K + r) / 2 := by
    rcases hr.eq_or_lt with hz | hp
    · have hzero : q - 2 * K * m + K ^ 2 = 0 := by rw [← hr2, ← hz]; ring
      have h := zero_radius μ X m q K hm hq hzero
      rw [hcall] at h
      have hs : (m - K) ^ 2 ≤ 0 := by nlinarith only [hq0, hzero]
      have ha := abs_le_of_sq_le_sq' (show (m - K) ^ 2 ≤ (0 : ℝ) ^ 2 by simpa using hs) le_rfl
      linarith only [h, ha.1, ha.2, hz]
    · simpa only [hcall] using symmetric_upper μ X m q K r hm hq hp hr2
  by_cases hl : c ≤ m / 2
  · simp only [minSecondMoment, hl, ite_true]
    have ht : 0 ≤ 2 * c - m + K := by linarith
    have ht' : 2 * c - m + K ≤ r := by linarith only [hsym]
    have hs := (sq_le_sq₀ ht hr).2 ht'
    nlinarith only [hs, hr2]
  · simp only [minSecondMoment, hl, ite_false]
    have hbranch : 2 * K * m ≤ q := by
      by_contra! hlt
      have hRK : r ≤ K := le_of_sq_le_sq (by linarith only [hr2, hlt]) hK.le
      linarith only [hsym, hRK, lt_of_not_ge hl]
    have hqpos : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hm0) hq0
    have hu := support_upper μ X m q K hm hq hm0 hqpos hK.le hbranch hX
    rw [hcall] at hu
    have hprod : K * m ^ 2 ≤ (m - c) * q := (div_le_iff₀ hqpos).1 (by linarith only [hu])
    exact (div_le_iff₀ (sub_pos.mpr hcm)).2 (by simpa [mul_comm] using hprod)

/-- The inverse bound is attained by a native nonnegative two-outcome law for every
feasible call level below the mean, including the intrinsic-value and deterministic cases. -/
theorem minSecondMoment_attains (m K c : ℝ) (hm : 0 < m) (hK : 0 < K)
    (hc : 0 ≤ c) (hi : m - K ≤ c) (hcm : c < m) :
    ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
      μ.expect X = m ∧
      μ.expect (fun ω ↦ X ω ^ 2) = minSecondMoment m K c ∧
      μ.expect (fun ω ↦ payoff K (X ω)) = c := by
  by_cases hl : c ≤ m / 2
  · simp only [minSecondMoment, hl, ite_true]
    let q := m ^ 2 + 4 * c * (c + K - m)
    let r := 2 * c - m + K
    have hp := low_candidate m K c hK hc hi hl
    have hq : m ^ 2 ≤ q := hp.1
    have hr : 0 ≤ r := hp.2.2
    have hrK : r ≤ K := by dsimp [r]; linarith only [hl]
    have hr2 : r ^ 2 = q - 2 * K * m + K ^ 2 := by dsimp [r, q]; ring
    rcases hr.eq_or_lt with hz | hp'
    · have hzero : q - 2 * K * m + K ^ 2 = 0 := by rw [← hr2, ← hz]; ring
      have hcz : c = 0 := by
        have hh : 0 = 2 * c - m + K := hz
        linarith only [hh, hc, hi]
      change ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
        μ.expect X = m ∧ μ.expect (fun ω ↦ X ω ^ 2) = q ∧
        μ.expect (fun ω ↦ payoff K (X ω)) = c
      rw [hcz]
      exact zero_radius_attains m q K hm.le hq hzero
    · have hval : (m - K + r) / 2 = c := by dsimp [r]; ring
      simpa only [hval] using symmetric_attains m q K r hq hp' hrK hr2
  · simp only [minSecondMoment, hl, ite_false]
    let q := K * m ^ 2 / (m - c)
    have hd : 0 < m - c := sub_pos.mpr hcm
    have hq : m ^ 2 ≤ q := by
      apply (le_div_iff₀ hd).2
      have ha : 0 ≤ K - (m - c) := by linarith only [hi]
      nlinarith only [mul_nonneg (sq_nonneg m) ha]
    have hb : 2 * K * m ≤ q := by
      apply (le_div_iff₀ hd).2
      have hpos : 0 ≤ K * m := mul_nonneg hK.le hm.le
      nlinarith only [mul_nonneg hpos (show 0 ≤ 2 * c - m by linarith only [lt_of_not_ge hl])]
    have he : m - K * m ^ 2 / q = c := by
      dsimp [q]
      field_simp [hm.ne', hK.ne', hd.ne']
      <;> ring
    simpa only [he] using support_attains m q K hm hq hK.le hb

/-- Exact low, high, boundary, and deterministic examples of the inverse function. -/
theorem inverse_controls :
    minSecondMoment 2 2 (1 / 2) = 5 ∧
    minSecondMoment 2 1 (3 / 2) = 8 ∧
    minSecondMoment 2 2 1 = 8 ∧
    minSecondMoment 2 2 0 = 4 := by
  norm_num [minSecondMoment]

end MathEconLibExamples.CallMomentBound
