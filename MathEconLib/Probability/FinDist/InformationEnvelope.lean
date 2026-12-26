/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of the endpoint bound for the value of information

A risk-neutral agent can take a project at cost c or decline for zero.
X is the conditional expected gross payoff given a report. Compare disclosure
with the best constant decision. The affine chord of the positive part gives
the classical endpoint bound. Its exact slack controls how far conditional
means lie from the two endpoints, even with null reports.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ)

/-- Maximum fee for learning the report before accepting the project. -/
def disclosureGain (c : ℝ) : ℝ :=
  d.expect (fun a ↦ max 0 (X a - c)) - max 0 (d.expect X - c)

/-- Difference from the endpoint benchmark, multiplied by the interval width. -/
def endpointGap (L c U : ℝ) : ℝ :=
  (U - c) * (d.expect X - L) -
    (U - L) * (d.disclosureGain X c + max 0 (d.expect X - c))

private theorem scaleMean (k : ℝ) :
    d.expect (fun a ↦ k * X a) = k * d.expect X :=
  d.expect_smul k X

/-- Exact loss relative to the chord, separated by the chosen decision. -/
theorem endpointGap_eq (L c U : ℝ) :
    d.endpointGap X L c U = d.expect (fun a ↦
      if X a ≤ c then (U - c) * (X a - L) else (c - L) * (U - X a)) := by
  have h : (fun a ↦ if X a ≤ c then (U - c) * (X a - L) else (c - L) * (U - X a)) =
      (fun a ↦ (U - c) * (X a - L) - (U - L) * max 0 (X a - c)) := by
    funext a
    split
    · next ha => rw [max_eq_left (sub_nonpos.mpr ha)]; ring
    · next ha => rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge ha))]; ring
  rw [h, expect_sub, scaleMean, scaleMean, expect_sub, expect_const]
  simp [endpointGap, disclosureGain]

/-- Near-maximal information value forces reports close to the endpoints
in mean distance. The coefficient is positive for an interior cost. -/
theorem endpointGap_stability {L c U : ℝ} (hl : L ≤ c) (hu : c ≤ U)
    (hx : ∀ a ∈ d.support, L ≤ X a ∧ X a ≤ U) :
    min (U - c) (c - L) * d.expect (fun a ↦ min (X a - L) (U - X a)) ≤
      d.endpointGap X L c U := by
  rw [endpointGap_eq, ← scaleMean]
  apply d.expect_mono_of_support
  intro a ha
  have hn := le_min (sub_nonneg.mpr (hx a ha).1) (sub_nonneg.mpr (hx a ha).2)
  split
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hn (sub_nonneg.mpr hu)
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) hn (sub_nonneg.mpr hl)

/-- The endpoint bound at fixed mean, in units of the disclosure fee. -/
theorem disclosureGain_le {L c U : ℝ} (hl : L ≤ c) (hu : c ≤ U) (hne : L < U)
    (hx : ∀ a ∈ d.support, L ≤ X a ∧ X a ≤ U) :
    d.disclosureGain X c ≤ (U - c) * (d.expect X - L) / (U - L) -
      max 0 (d.expect X - c) := by
  have h := d.endpointGap_stability X hl hu hx
  have hp : 0 ≤ d.expect (fun a ↦ min (X a - L) (U - X a)) := by
    rw [← d.expect_const (0 : ℝ)]
    exact d.expect_mono_of_support _ _ fun a ha ↦
      le_min (sub_nonneg.mpr (hx a ha).1) (sub_nonneg.mpr (hx a ha).2)
  have hg := (mul_nonneg (le_min (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)) hp).trans h
  rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hne), mul_comm]
  exact sub_nonneg.mp hg

/-- At an interior cost, equality requires and suffices that every report
of positive probability gives one of the two extreme conditional means. -/
theorem endpointGap_zero_iff {L c U : ℝ} (hl : L < c) (hu : c < U)
    (hx : ∀ a ∈ d.support, L ≤ X a ∧ X a ≤ U) :
    d.endpointGap X L c U = 0 ↔ ∀ a ∈ d.support, X a = L ∨ X a = U := by
  constructor
  · intro he a ha
    by_contra! h
    have hs := d.endpointGap_stability X hl.le hu.le hx
    rw [he] at hs
    have hp : 0 < d.expect (fun b ↦ min (X b - L) (U - X b)) := by
      rw [expect_eq_sum]
      apply Finset.sum_pos'
      · intro b _
        by_cases hb : 0 < d.pmf b
        · have hm : b ∈ d.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          exact smul_nonneg hb.le
            (le_min (sub_nonneg.mpr (hx b hm).1) (sub_nonneg.mpr (hx b hm).2))
        · rw [le_antisymm (le_of_not_gt hb) (d.nonneg b), zero_smul]
      · have hm : 0 < d.pmf a := (Finset.mem_filter.mp ha).2
        exact ⟨a, Finset.mem_univ _, smul_pos hm (lt_min
          (sub_pos.mpr (lt_of_le_of_ne (hx a ha).1 (Ne.symm h.1)))
          (sub_pos.mpr (lt_of_le_of_ne (hx a ha).2 h.2)))⟩
    exact (mul_pos (lt_min (sub_pos.mpr hu) (sub_pos.mpr hl)) hp).not_ge hs
  · intro he
    rw [endpointGap_eq, expect_eq_sum]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : 0 < d.pmf a
    · rcases he a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) with h | h
      · simp [h, hl.le]
      · simp [h, hu.not_ge]
    · rw [le_antisymm (le_of_not_gt ha) (d.nonneg a), zero_smul]

end MathEconLib.Probability.FinDist
