/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Pandora
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact report information loss for the final inspection decision

For a specified finite posterior, a remaining box is worth inspecting exactly when its
conditional expected excess above the outside option covers its inspection fee. Weighting
these gains by report probabilities avoids arbitrary decisions on null reports.

Garbling loses exactly the smaller of positive and negative gain mass mixed together in
each new report. This compares the optimal final inspection-or-stop decision, not an
unrestricted correlated adaptive Pandora search. Classical finite expectation and Blackwell
garbling are used; no novelty claim.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Pandora

variable {I Ω Y Z : Type*} [Fintype Ω]

/-- Unnormalized expected net gain of inspecting one final box after a report. -/
def reportGain [DecidableEq Y] (d : FinDist Ω) (report : Ω → Y) (X : Ω → I → ℝ)
    (i : I) (a c : ℝ) (y : Y) : ℝ :=
  d.expect fun u ↦ if report u = y then excess (X u) (fun _ ↦ a) i - c else 0

/-- The report's gain is its mass times the native conditional expected gain. The
`conditionalOnOrSelf` convention on a null report contributes precisely zero. -/
theorem reportGain_eq_mass_mul [DecidableEq Y] (d : FinDist Ω) (report : Ω → Y)
    (X : Ω → I → ℝ) (i : I) (a c : ℝ) (y : Y) :
    reportGain d report X i a c y = d.probEvent {u | report u = y} *
      (d.conditionalOnOrSelf {u | report u = y}).expect
        (fun u ↦ excess (X u) (fun _ ↦ a) i - c) := by
  classical
  simp only [reportGain, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hm := d.probEvent_mul_conditionalOnOrSelf_apply {u | report u = y} u
  simp only [Set.mem_ofPred_eq] at hm
  change d u * (if report u = y then excess (X u) (fun _ ↦ a) i - c else 0) =
    d.probEvent {u | report u = y} *
      ((d.conditionalOnOrSelf {u | report u = y}) u *
        (excess (X u) (fun _ ↦ a) i - c))
  rw [← mul_assoc, hm]
  by_cases h : report u = y <;> simp [h]

/-- At a positive-mass report, the exact inspection test is the expected excess compared
with the fee. At equality, either decision maximizes the conditional value. -/
theorem reportGain_nonneg_iff [DecidableEq Y] (d : FinDist Ω) (report : Ω → Y)
    (X : Ω → I → ℝ) (i : I) (a c : ℝ) (y : Y)
    (h : 0 < d.probEvent {u | report u = y}) :
    0 ≤ reportGain d report X i a c y ↔
      c ≤ (d.conditionalOn {u | report u = y} h).expect
        (fun u ↦ excess (X u) (fun _ ↦ a) i) := by
  rw [reportGain_eq_mass_mul, ← d.conditionalOn_eq_conditionalOnOrSelf _ h]
  rw [FinDist.expect_sub, FinDist.expect_const]
  exact (mul_nonneg_iff_of_pos_left h).trans sub_nonneg

/-- The gain vanishes at a null report. -/
theorem reportGain_eq_zero_of_null [DecidableEq Y] (d : FinDist Ω) (report : Ω → Y)
    (X : Ω → I → ℝ) (i : I) (a c : ℝ) (y : Y)
    (h : d.probEvent {u | report u = y} = 0) :
    reportGain d report X i a c y = 0 := by
  rw [reportGain_eq_mass_mul, h, zero_mul]

variable [Fintype Y] [Fintype Z]

/-- Best expected gain of report-contingent inspect/stop decisions. -/
def reportValue (g : Y → ℝ) : ℝ := ∑ y, max (g y) 0

/-- The exact maximum among all randomized inspect/stop rules. -/
theorem reportValue_attained (g : Y → ℝ) :
    (∀ r : Y → ℝ, (∀ y, 0 ≤ r y ∧ r y ≤ 1) →
      ∑ y, r y * g y ≤ reportValue g) ∧
    ∃ r : Y → ℝ, (∀ y, 0 ≤ r y ∧ r y ≤ 1) ∧ ∑ y, r y * g y = reportValue g := by
  refine ⟨fun r hr ↦ Finset.sum_le_sum fun y _ ↦ ?_, ?_⟩
  · rcases le_total 0 (g y) with hg | hg
    · rw [max_eq_left hg]
      simpa using mul_le_mul_of_nonneg_right (hr y).2 hg
    · rw [max_eq_right hg]
      exact mul_nonpos_of_nonneg_of_nonpos (hr y).1 hg
  · let r : Y → ℝ := fun y ↦ if 0 ≤ g y then 1 else 0
    refine ⟨r, fun y ↦ ?_, Finset.sum_congr rfl fun y _ ↦ ?_⟩
    · by_cases h : 0 ≤ g y <;> simp [r, h]
    · by_cases h : 0 ≤ g y
      · simp [r, h]
      · simp [r, h, max_eq_right (le_of_not_ge h)]

/-- Coarse unnormalized gains obtained through a finite report garbling. -/
def garbledGain (g : Y → ℝ) (K : Y → FinDist Z) (z : Z) : ℝ :=
  ∑ y, (K y).pmf z * g y

/-- The positive and negative gain masses entering a coarse report. -/
def positiveFlow (g : Y → ℝ) (K : Y → FinDist Z) (z : Z) : ℝ :=
  ∑ y, (K y).pmf z * max (g y) 0

def negativeFlow (g : Y → ℝ) (K : Y → FinDist Z) (z : Z) : ℝ :=
  ∑ y, (K y).pmf z * max (-g y) 0

/-- Actual coarse gain under a garbling of the report law equals transported gains. -/
theorem garbledGain_reportGain [DecidableEq Y] (d : FinDist Ω) (report : Ω → Y)
    (X : Ω → I → ℝ) (i : I) (a c : ℝ) (K : Y → FinDist Z) (z : Z) :
    garbledGain (reportGain d report X i a c) K z =
      d.expect fun u ↦ (K (report u)).pmf z * (excess (X u) (fun _ ↦ a) i - c) := by
  classical
  simp only [garbledGain, reportGain, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ y, if report u = y then
        d.pmf u * ((K (report u)).pmf z * (excess (X u) (fun _ ↦ a) i - c)) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : report u = y
      · simp [h]
        ring
      · simp [h]
    _ = _ := by simp

private theorem garbledGain_eq (g : Y → ℝ) (K : Y → FinDist Z) (z : Z) :
    garbledGain g K z = positiveFlow g K z - negativeFlow g K z := by
  simp only [garbledGain, positiveFlow, negativeFlow, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro y _
  have he : max (g y) 0 - max (-g y) 0 = g y := by
    rcases le_total 0 (g y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  rw [he]

private theorem total_positive (g : Y → ℝ) (K : Y → FinDist Z) :
    ∑ z, positiveFlow g K z = reportValue g := by
  simp only [positiveFlow, reportValue]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul, (K y).sum_one, one_mul]

/-- The exact information loss is cancellation of positive and negative net gains within
each garbled report. This gives more than the usual weak Blackwell inequality. -/
theorem reportValue_sub_garbled_eq (g : Y → ℝ) (K : Y → FinDist Z) :
    reportValue g - reportValue (garbledGain g K) =
      ∑ z, min (positiveFlow g K z) (negativeFlow g K z) := by
  rw [← total_positive g K, reportValue, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [garbledGain_eq]
  rcases le_total (positiveFlow g K z) (negativeFlow g K z) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- A garbling cannot increase the value of the last inspection decision. -/
theorem reportValue_garbled_le (g : Y → ℝ) (K : Y → FinDist Z) :
    reportValue (garbledGain g K) ≤ reportValue g := by
  apply sub_nonneg.mp
  rw [reportValue_sub_garbled_eq]
  exact Finset.sum_nonneg fun z _ ↦ le_min
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ((K y).nonneg z) (le_max_right _ _))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ((K y).nonneg z) (le_max_right _ _))

/-- No information value is lost precisely when no garbled cell mixes strictly positive
and strictly negative gain mass. Null cells and zero gains do not matter. -/
theorem reportValue_garbled_eq_iff (g : Y → ℝ) (K : Y → FinDist Z) :
    reportValue (garbledGain g K) = reportValue g ↔
      ∀ z, positiveFlow g K z = 0 ∨ negativeFlow g K z = 0 := by
  have hp (z : Z) : 0 ≤ positiveFlow g K z :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((K y).nonneg z) (le_max_right _ _)
  have hn (z : Z) : 0 ≤ negativeFlow g K z :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((K y).nonneg z) (le_max_right _ _)
  constructor
  · intro h z
    have hs : ∑ z, min (positiveFlow g K z) (negativeFlow g K z) = 0 := by
      rw [← reportValue_sub_garbled_eq, h, sub_self]
    have hz := Finset.single_le_sum
      (f := fun z ↦ min (positiveFlow g K z) (negativeFlow g K z))
      (fun z _ ↦ le_min (hp z) (hn z)) (Finset.mem_univ z)
    rw [hs] at hz
    rcases le_total (positiveFlow g K z) (negativeFlow g K z) with hle | hle
    · rw [min_eq_left hle] at hz
      exact Or.inl (le_antisymm hz (hp z))
    · rw [min_eq_right hle] at hz
      exact Or.inr (le_antisymm hz (hn z))
  · intro h
    have hs := reportValue_sub_garbled_eq g K
    rw [Finset.sum_eq_zero (fun z _ ↦ by
      rcases h z with hzero | hzero
      · rw [hzero, min_eq_left (hn z)]
      · rw [hzero, min_eq_right (hp z)])] at hs
    linarith

end MathEconLib.Pandora
