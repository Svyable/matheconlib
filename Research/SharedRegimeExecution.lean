/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Exact shared-regime certification for a two-window execution model -/

namespace SharedRegimeExecution

/-- Quadratic in the degree-two Bernstein basis. -/
def bernstein2 (a b c x : ℝ) : ℝ :=
  a * (1-x)^2 + 2*b*x*(1-x) + c*x^2

private theorem bernstein_odds (a b c t : ℝ) (ht : 0 ≤ t) :
    bernstein2 a b c (t / (1+t)) * (1+t)^2 = a + 2*b*t + c*t^2 := by
  have hn : 1 + t ≠ 0 := by linarith
  unfold bernstein2
  field_simp
  ring

/-- Explicit interior counterexample when both endpoints are nonnegative
but the middle coefficient fails the exact test. -/
theorem bad_middle_witness (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b < 0) (hbad : a*c < b^2) :
    let t := if c = 0 then (a+1)/(-(2*b)) else -b/c
    let x := t/(1+t)
    0 < x ∧ x < 1 ∧ bernstein2 a b c x < 0 := by
  dsimp only
  let t := if c = 0 then (a+1)/(-(2*b)) else -b/c
  change 0 < t/(1+t) ∧ t/(1+t) < 1 ∧ bernstein2 a b c (t/(1+t)) < 0
  have ht : 0 < t := by
    by_cases hc0 : c = 0
    · rw [show t = (a+1)/(-(2*b)) by simp [t, hc0]]
      exact div_pos (by linarith) (by linarith)
    · rw [show t = -b/c by simp [t, hc0]]
      exact div_pos (by linarith) (lt_of_le_of_ne hc (Ne.symm hc0))
  have hd : 0 < 1+t := by linarith
  refine ⟨div_pos ht hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  have hq : a + 2*b*t + c*t^2 < 0 := by
    by_cases hc0 : c = 0
    · have hh : 0 < -(2*b) := by linarith
      have hp : t * (-(2*b)) = a+1 := by
        dsimp [t]
        rw [if_pos hc0, div_mul_cancel₀ _ hh.ne']
      rw [hc0, zero_mul, add_zero]
      nlinarith
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have htc : t*c = -b := by
        dsimp [t]
        rw [if_neg hc0, div_mul_cancel₀ _ hc0]
      have he : (a + 2*b*t + c*t^2)*c = a*c - b^2 := by
        calc
          _ = a*c + 2*b*(t*c) + (t*c)^2 := by ring
          _ = _ := by rw [htc]; ring
      exact neg_of_mul_neg_left (he.trans_lt (sub_neg.mpr hbad)) hcpos.le
  rw [← bernstein_odds a b c t ht.le] at hq
  exact neg_of_mul_neg_left hq (sq_nonneg _)

/-- Exact nonnegativity test, including zero endpoints and negative middle coefficient. -/
theorem bernstein_nonneg_iff (a b c : ℝ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ bernstein2 a b c x) ↔
      0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b^2 ≤ a*c) := by
  constructor
  · intro H
    have ha : 0 ≤ a := by simpa [bernstein2] using H 0 (by norm_num) (by norm_num)
    have hc : 0 ≤ c := by simpa [bernstein2] using H 1 (by norm_num) (by norm_num)
    refine ⟨ha, hc, ?_⟩
    by_cases hb : 0 ≤ b
    · exact Or.inl hb
    right
    by_contra! hh
    obtain ⟨hx, hx', hneg⟩ := bad_middle_witness a b c ha hc (lt_of_not_ge hb) hh
    exact (not_lt_of_ge (H _ hx.le hx'.le)) hneg
  · rintro ⟨ha, hc, hb | hb⟩ x hx hx'
    · have hy : 0 ≤ 1-x := by linarith
      unfold bernstein2
      positivity
    · by_cases hc0 : c = 0
      · have hb0 : b = 0 := by rw [hc0, mul_zero] at hb; nlinarith [sq_nonneg b]
        simp only [bernstein2, hc0, hb0, mul_zero, zero_mul, add_zero]
        exact mul_nonneg ha (sq_nonneg _)
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have he : bernstein2 a b c x * c =
          (c*x + b*(1-x))^2 + (a*c-b^2)*(1-x)^2 := by unfold bernstein2; ring
      have h : 0 ≤ bernstein2 a b c x * c := by
        rw [he]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_left h hcpos

/-- Two fill windows, followed by a terminal no-fill fallback. -/
def postValue (p q early late fallback : ℝ) : ℝ :=
  p*early + (1-p)*(q*late + (1-q)*fallback)

/-- The middle Bernstein coefficient is the mean of the two cross corners. -/
theorem post_gap_bernstein (p0 p1 q0 q1 early late fallback cross x : ℝ) :
    postValue ((1-x)*p0+x*p1) ((1-x)*q0+x*q1) early late fallback - cross =
      bernstein2
        (postValue p0 q0 early late fallback - cross)
        ((postValue p0 q1 early late fallback + postValue p1 q0 early late fallback)/2 - cross)
        (postValue p1 q1 early late fallback - cross) x := by
  unfold postValue bernstein2
  ring

/-- Necessary and sufficient for posting to weakly dominate crossing. -/
theorem post_beats_cross_iff (p0 p1 q0 q1 early late fallback cross : ℝ) :
    let a := postValue p0 q0 early late fallback - cross
    let b := (postValue p0 q1 early late fallback +
      postValue p1 q0 early late fallback)/2 - cross
    let c := postValue p1 q1 early late fallback - cross
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      cross ≤ postValue ((1-x)*p0+x*p1) ((1-x)*q0+x*q1) early late fallback) ↔
    0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b^2 ≤ a*c) := by
  dsimp only
  simp_rw [← sub_nonneg (a := postValue _ _ _ _ _) (b := cross), post_gap_bernstein]
  exact bernstein_nonneg_iff _ _ _

/-- Normalize crossing to zero. Early fill or no fill earns 1/8; a late fill
costs an additional L, e.g. adverse selection or slippage. -/
noncomputable def executionGap (L x : ℝ) : ℝ := postValue x x (1/8) (1/8-L) (1/8)

/-- Exact maximum robustness budget for the synthetic post-versus-cross client. -/
theorem execRobust_iff (L : ℝ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ executionGap L x) ↔ L ≤ 1/2 := by
  constructor
  · intro h
    have hm := h (1/2) (by norm_num) (by norm_num)
    unfold executionGap postValue at hm
    linarith
  · intro h x hx hx'
    unfold executionGap postValue
    have he : 0 ≤ x*(1-x) := mul_nonneg hx (by linarith)
    have hm := mul_nonneg (sub_nonneg.mpr h) he
    nlinarith [sq_nonneg (x-1/2)]

/-- Positive endpoints do not certify a positive shared-regime margin. -/
theorem endpoints_fail :
    executionGap (5/2) 0 = 1/8 ∧ executionGap (5/2) 1 = 1/8 ∧
      executionGap (5/2) (1/2) = -1/2 := by
  norm_num [executionGap, postValue]

/-- The true robust threshold has an interior tie, but splicing row extremes
from different regimes produces a strictly negative fictitious value. -/
theorem rectangular_splice_fail :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ executionGap (1/2) x) ∧
      executionGap (1/2) (1/2) = 0 ∧ postValue 0 1 (1/8) (1/8-1/2) (1/8) = -3/8 := by
  refine ⟨(execRobust_iff _).mpr le_rfl, ?_⟩
  norm_num [executionGap, postValue]

#print axioms bad_middle_witness
#print axioms bernstein_nonneg_iff
#print axioms post_gap_bernstein
#print axioms post_beats_cross_iff
#print axioms execRobust_iff
#print axioms endpoints_fail
#print axioms rectangular_splice_fail

end SharedRegimeExecution
