/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Std

/-!
# Can a younger cohort close its cumulative birth gap?

Compare two closed cohorts on a common integer scale (e.g. births per 1,000
initial members, with no rounding). At the cutoff the younger cohort trails
by d. Each remaining age band has observed older-cohort births and a scenario
cap on younger-cohort births. Any count from zero through that cap is allowed,
independently across bands, subject to never overtaking at a band boundary.

This tests compatibility with aggregate postponement from the cutoff onward.
It cannot identify individual intentions or infer cohort totals from a period
fertility rate. The last band must extend to the chosen completion horizon.
-/

@[expose] public section

namespace MathEconLibExamples.Labor.FertilityTiming

/-- One remaining age band in chronological order. -/
structure Band where
  older : Nat
  cap : Nat

/-- A feasible path with starting deficit d and completed deficit z.
The balance equation enforces no overtaking without truncated subtraction. -/
def feasible : List Band → Nat → Nat → Prop
  | [], d, z => z = d
  | b :: bs, d, z => ∃ births next : Nat, births ≤ b.cap ∧
      births + next = d + b.older ∧ feasible bs next z

/-- The smallest deficit left by using capacity as soon as the reference permits. -/
def residual : List Band → Nat → Nat
  | [], d => d
  | b :: bs, d => residual bs (d + b.older - b.cap)

/-- Total births in the older cohort over these bands. -/
def reference (bs : List Band) := (bs.map Band.older).sum

/-- Total younger-cohort capacity. -/
def capacity (bs : List Band) := (bs.map Band.cap).sum
/-- A larger initial gap cannot lower the greedy residual. -/
theorem residual_mono (bs : List Band) {d e : Nat} (h : d ≤ e) :
    residual bs d ≤ residual bs e := by
  induction bs generalizing d e with
  | nil => exact h
  | cons b bs ih => simp only [residual]; apply ih; omega

/-- No births in the younger cohort gives the largest possible gap. -/
theorem residual_le (bs : List Band) (d : Nat) : residual bs d ≤ d + reference bs := by
  induction bs generalizing d with
  | nil => simp [residual, reference]
  | cons b bs ih =>
    have h := ih (d + b.older - b.cap)
    simp only [residual, reference, List.map_cons, List.sum_cons] at *
    omega


/-- Every integer between the greedy residual and the zero-birth deficit is attainable. -/
theorem feasible_iff (bs : List Band) (d z : Nat) :
    feasible bs d z ↔ residual bs d ≤ z ∧ z ≤ d + reference bs := by
  induction bs generalizing d with
  | nil => simp [feasible, residual, reference]; omega
  | cons b bs ih =>
    have hr : reference (b :: bs) = b.older + reference bs := by simp [reference]
    rw [feasible, residual, hr]
    constructor
    · rintro ⟨births, next, hc, he, hf⟩
      obtain ⟨hl, hu⟩ := (ih next).mp hf
      have hm := residual_mono bs (show d + b.older - b.cap ≤ next by omega)
      omega
    · rintro ⟨hl, hu⟩
      by_cases h : z ≤ d + b.older - b.cap + reference bs
      · exact ⟨min b.cap (d + b.older), d + b.older - b.cap, by omega, by omega,
          (ih _).mpr ⟨hl, h⟩⟩
      · have hm := residual_le bs (z - reference bs)
        exact ⟨d + b.older - (z - reference bs), z - reference bs, by omega, by omega,
          (ih _).mpr ⟨by omega, by omega⟩⟩

/-- Every remaining suffix must be able to absorb its own reference births. -/
def suffixFits : List Band → Prop
  | [] => True
  | b :: bs => reference (b :: bs) ≤ capacity (b :: bs) ∧ suffixFits bs

/-- A timing-only explanation requires total room for the initial gap and
enough late capacity in every suffix. These conditions also suffice. -/
theorem catchUp_iff (bs : List Band) (d : Nat) :
    feasible bs d 0 ↔ d + reference bs ≤ capacity bs ∧ suffixFits bs := by
  have step (l : List Band) (x : Nat) : feasible l x 0 ↔ residual l x = 0 := by
    rw [feasible_iff]
    omega
  induction bs generalizing d with
  | nil => simp [feasible, reference, capacity, suffixFits, eq_comm]
  | cons b bs ih =>
    refine (step (b :: bs) d).trans ?_
    rw [residual]
    refine ((step bs _).symm.trans (ih _)).trans ?_
    rw [suffixFits]
    have h : suffixFits bs → reference bs ≤ capacity bs := by
      cases bs with
      | nil => simp [reference, capacity]
      | cons a tail => exact fun hf => hf.1
    simp only [reference, capacity, List.map_cons, List.sum_cons] at h ⊢
    by_cases hs : suffixFits bs
    · have := h hs
      simp only [hs, and_true]
      omega
    · simp [hs]

/-- At a gap of 100 per thousand, identical future capacity totals can imply
either full catch-up or at least 50 fewer completed births per thousand. -/
theorem late_bottleneck :
    feasible [⟨100, 150⟩, ⟨100, 150⟩] 100 0 ∧
    (∀ z, feasible [⟨100, 250⟩, ⟨100, 50⟩] 100 z ↔ 50 ≤ z ∧ z ≤ 300) := by
  simp only [feasible_iff, residual, reference, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  constructor
  · decide +kernel
  · intro z
    rfl

end MathEconLibExamples.Labor.FertilityTiming
