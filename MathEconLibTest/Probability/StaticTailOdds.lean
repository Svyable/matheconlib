/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.StaticTailOdds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Exact binary witness for static tail-risk sensitivity -/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLibTest.StaticTailOdds

noncomputable def bernoulli (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : FinDist Bool :=
  ⟨fun b ↦ if b then a else 1 - a, by
    intro b
    cases b
    · exact sub_nonneg.mpr ha1
    · exact ha,
    by rw [Fintype.sum_bool]; change a + (1 - a) = 1; ring⟩

def binaryLoss (b : Bool) : ℝ := if b then 1 else 0

private theorem bernoulli_expect (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (f : Bool → ℝ) :
    (bernoulli a ha ha1).expect f = a * f true + (1 - a) * f false := by
  rw [expect_eq_sum, Fintype.sum_bool]
  rfl

/-- The binary upper-tail envelope has attained minimum min(a,τ) / τ. -/
theorem binary_tail_minimum (a τ : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    IsLeast (Set.range (fun t : ℝ ↦ t +
      (bernoulli a ha ha1).expect (fun b ↦ max 0 (binaryLoss b - t)) / τ)) (min a τ / τ) := by
  constructor
  · by_cases h : a ≤ τ
    · refine ⟨0, ?_⟩
      change 0 + (bernoulli a ha ha1).expect (fun b ↦ max 0 (binaryLoss b - 0)) / τ = min a τ / τ
      rw [bernoulli_expect, min_eq_left h]
      norm_num [binaryLoss]
    · refine ⟨1, ?_⟩
      change 1 + (bernoulli a ha ha1).expect (fun b ↦ max 0 (binaryLoss b - 1)) / τ = min a τ / τ
      rw [bernoulli_expect, min_eq_right (le_of_not_ge h), div_self hτ.ne']
      norm_num [binaryLoss]
  · rintro _ ⟨t,rfl⟩
    change min a τ / τ ≤ t + (bernoulli a ha ha1).expect (fun b ↦ max 0 (binaryLoss b - t)) / τ
    rw [bernoulli_expect]
    change min a τ / τ ≤ t + (a * max 0 (1 - t) + (1 - a) * max 0 (0 - t)) / τ
    apply (div_le_iff₀ hτ).2
    rw [add_mul, div_mul_cancel₀ _ hτ.ne']
    by_cases ht : t ≤ 0
    · rw [max_eq_right (by linarith : 0 ≤ 1 - t), max_eq_right (by linarith : 0 ≤ 0 - t)]
      apply (min_le_left a τ).trans
      nlinarith only [mul_nonneg (sub_nonneg.mpr hτ1) (neg_nonneg.mpr ht)]
    · by_cases ht1 : 1 ≤ t
      · rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_left (by linarith : 0 - t ≤ 0)]
        apply (min_le_right a τ).trans
        nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr ht1)]
      · rw [max_eq_right (by linarith : 0 ≤ 1 - t), max_eq_left (by linarith : 0 - t ≤ 0)]
        by_cases h : a ≤ τ
        · rw [min_eq_left h]
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (le_of_lt (lt_of_not_ge ht))]
        · rw [min_eq_right (le_of_not_ge h)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (by linarith : 0 ≤ 1 - t)]

/-- The sharp static odds formula is attained by actual two-state probability
laws linked by a positive multiplicative tilt with weights exactly 1 and k².
Both normalized upper-tail envelope minima are attained. -/
theorem binary_static_tail_odds_sharp (k τ : ℝ) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ p q : FinDist Bool, ∃ w : Bool → ℝ, ∃ A B : ℝ,
      (∀ b, 1 ≤ w b ∧ w b ≤ k ^ 2) ∧
      (∀ b, q.pmf b = p.pmf b * w b / p.expect w) ∧
      IsLeast (Set.range (fun t : ℝ ↦ t +
        p.expect (fun b ↦ max 0 (binaryLoss b - t)) / τ)) A ∧
      IsLeast (Set.range (fun t : ℝ ↦ t +
        q.expect (fun b ↦ max 0 (binaryLoss b - t)) / τ)) B ∧
      A - B = staticTailOddsGap k τ := by
  let a := min τ (k / (k + 1))
  have ha0 : 0 ≤ a :=
    le_min hτ.le (div_nonneg (zero_le_one.trans hk) (by linarith))
  have ha1 : a ≤ 1 := (min_le_left τ _).trans hτ1
  let b := oddsFloor k a
  have hb0 : 0 ≤ b := oddsFloor_nonneg k a hk ha0 ha1
  have hb1 : b ≤ 1 := (oddsFloor_le_self k a hk ha0 ha1).trans ha1
  let p := bernoulli a ha0 ha1
  let q := bernoulli b hb0 hb1
  let w : Bool → ℝ := fun z ↦ if z then 1 else k ^ 2
  have hk2 : 1 ≤ k ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k + 1 by linarith)]
  have hw (z : Bool) : 1 ≤ w z ∧ w z ≤ k ^ 2 := by
    cases z
    · exact ⟨hk2,le_rfl⟩
    · exact ⟨le_rfl,hk2⟩
  have hen : p.expect w = oddsDen k a := by
    change (bernoulli a ha0 ha1).expect w = _
    rw [bernoulli_expect]
    change a * 1 + (1 - a) * k ^ 2 = oddsDen k a
    unfold oddsDen
    ring
  have htilt (z : Bool) : q.pmf z = p.pmf z * w z / p.expect w := by
    rw [hen]
    cases z
    · change 1 - b = (1 - a) * k ^ 2 / oddsDen k a
      rw [mul_comm (1 - a), show b = oddsFloor k a from rfl]
      exact one_sub_oddsFloor k a hk ha1
    · change b = a * 1 / oddsDen k a
      exact (show b = a / oddsDen k a from rfl).trans (by rw [mul_one])
  refine ⟨p,q,w,min a τ / τ,min b τ / τ,hw,htilt,
    binary_tail_minimum a τ ha0 ha1 hτ hτ1,
    binary_tail_minimum b τ hb0 hb1 hτ hτ1, ?_⟩
  have h := clipped_oddsGap_attained k τ hk hτ hτ1
  change min a τ - min b τ = τ * staticTailOddsGap k τ at h
  calc
    _ = (min a τ - min b τ) / τ := by ring
    _ = _ := (div_eq_iff hτ.ne').2 (h.trans (mul_comm _ _))

/-- A concrete control: k=2, tail mass 1 / 4 gives 9 / 13, not the naive unit bound. -/
theorem static_tail_odds_regression : staticTailOddsGap 2 (1 / 4) = 9 / 13 := by
  norm_num [staticTailOddsGap, oddsDen]

end MathEconLibTest.StaticTailOdds
