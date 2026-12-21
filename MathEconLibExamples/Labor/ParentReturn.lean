/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Std

/-!
# Comparing parental return to work across cohorts

Use the same eligibility rule and follow-up horizon in both cohorts, for example
employment twelve months after a birth among parents employed before leave.
Each row matches one stratum across cohorts (such as age of the parent).
Shares should sum to one in each cohort. Use a common set of strata with
defined rates in both cohorts. A missing rate must not be coded as zero.

The symmetric Kitagawa decomposition averages the two orders of switching
shares and rates. It describes changes without identifying a policy effect.
Rational arithmetic keeps the examples executable and avoids rounding.
-/

@[expose] public section

namespace MathEconLibExamples.Labor.ParentReturn

/-- Population share and employment rate before and after, in proportions. -/
structure Row where
  share₀ : Rat
  share₁ : Rat
  rate₀ : Rat
  rate₁ : Rat

/-- Sum a contribution across matched strata. -/
def total (f : Row → Rat) : List Row → Rat
  | [] => 0
  | r :: rs => f r + total f rs

/-- Employment share in the earlier cohort. -/
def before (r : Row) := r.share₀ * r.rate₀

/-- Employment share in the later cohort. -/
def after (r : Row) := r.share₁ * r.rate₁

/-- Rate change standardized to the average of the two population mixes. -/
def withinGroup (r : Row) := (r.share₀ + r.share₁) * (r.rate₁ - r.rate₀) / 2

/-- Change in composition evaluated at the mean of each stratum's two rates. -/
def composition (r : Row) := (r.share₁ - r.share₀) * (r.rate₀ + r.rate₁) / 2

/-- The two signed contributions exhaust the observed change, including for an empty table. -/
theorem decompose (rs : List Row) :
    total after rs - total before rs = total withinGroup rs + total composition rs := by
  induction rs with
  | nil => decide +kernel
  | cons r rs ih =>
    simp only [total, after, before, withinGroup, composition] at *
    grind

/-- The crude rate falls exactly when composition offsets more than the within-group change. -/
theorem decline_iff (rs : List Row) :
    total after rs < total before rs ↔ total composition rs < -total withinGroup rs := by
  have := decompose rs
  grind

/-- Both strata improve by five points, but the lower-rate stratum grows from 20% to 60%. -/
def exampleRows : List Row :=
  [⟨1/5, 3/5, 2/5, 9/20⟩, ⟨4/5, 2/5, 4/5, 17/20⟩]

/-- The raw decline of eleven points conceals an improvement at fixed composition. -/
theorem reversal :
    (∀ r ∈ exampleRows, r.rate₀ < r.rate₁) ∧
    total before exampleRows = 72/100 ∧ total after exampleRows = 61/100 ∧
    total withinGroup exampleRows = 5/100 ∧ total composition exampleRows = -16/100 := by
  constructor
  · simp only [exampleRows, List.mem_cons, List.not_mem_nil, or_false]
    intro r h
    rcases h with rfl | rfl <;> decide +kernel
  · decide +kernel

/-- A stratum's standard weight and known employed and unobserved fractions.
All four fractions use the full eligible stratum as denominator. -/
structure FollowUp where
  weight : Rat
  known₀ : Rat
  missing₀ : Rat
  known₁ : Rat
  missing₁ : Rat
  nonneg : 0 ≤ weight
  valid₀ : 0 ≤ known₀ ∧ 0 ≤ missing₀ ∧ known₀ + missing₀ ≤ 1
  valid₁ : 0 ≤ known₁ ∧ 0 ≤ missing₁ ∧ known₁ + missing₁ ≤ 1

/-- Allow any employed mass among the missing parents in each stratum and cohort. -/
def possible : List FollowUp → Rat → Prop
  | [], z => z = 0
  | r :: rs, z => ∃ x y t : Rat, 0 ≤ x ∧ x ≤ r.missing₀ ∧ 0 ≤ y ∧ y ≤ r.missing₁ ∧
      possible rs t ∧ z = r.weight * ((r.known₁ + y) - (r.known₀ + x)) + t

/-- Assign every missing earlier parent to employment and every missing later parent
to nonemployment to get the most pessimistic standardized change. -/
def lower : List FollowUp → Rat
  | [] => 0
  | r :: rs => r.weight * (r.known₁ - (r.known₀ + r.missing₀)) + lower rs

/-- Reverse both assignments for the most optimistic change. -/
def upper : List FollowUp → Rat
  | [] => 0
  | r :: rs => r.weight * (r.known₁ + r.missing₁ - r.known₀) + upper rs

/-- Both endpoints are possible under unrestricted missing outcomes. -/
theorem endpoints (rs : List FollowUp) : possible rs (lower rs) ∧ possible rs (upper rs) := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    have h₀ := r.valid₀.2.1
    have h₁ := r.valid₁.2.1
    simp only [possible, lower, upper]
    exact ⟨⟨r.missing₀, 0, lower rs, h₀, by grind, by grind, h₁, ih.1, by grind⟩,
      ⟨0, r.missing₁, upper rs, by grind, h₀, h₁, by grind, ih.2, by grind⟩⟩

/-- No completion can give a change beyond these endpoints. -/
theorem bounds (rs : List FollowUp) (z : Rat) (h : possible rs z) :
    lower rs ≤ z ∧ z ≤ upper rs := by
  induction rs generalizing z with
  | nil => simp only [possible, lower, upper] at *; grind
  | cons r rs ih =>
    rw [possible] at h
    obtain ⟨x, y, t, hx, hx', hy, hy', ht, rfl⟩ := h
    have := ih t ht
    have hw := r.nonneg
    simp only [lower, upper]
    have lo := Rat.mul_le_mul_of_nonneg_left (show r.known₁ - (r.known₀ + r.missing₀) ≤
      r.known₁ + y - (r.known₀ + x) by grind) hw
    have hi := Rat.mul_le_mul_of_nonneg_left (show r.known₁ + y - (r.known₀ + x) ≤
      r.known₁ + r.missing₁ - r.known₀ by grind) hw
    grind

/-- Strict improvement survives every missing-data assignment exactly above this cutoff. -/
theorem robust_iff (rs : List FollowUp) (cutoff : Rat) :
    (∀ z, possible rs z → cutoff < z) ↔ cutoff < lower rs := by
  constructor
  · exact fun h => h _ (endpoints rs).1
  · intro h z hz
    have := (bounds rs z hz).1
    grind

/-- The same two strata with equal standard weights and incomplete follow-up.
Known employment rises five points in each. Earlier missing shares are 4% and 8%,
later missing shares are 2% and 4%. -/
def incomplete : List FollowUp :=
  [⟨1/2, 2/5, 4/100, 9/20, 2/100, by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨1/2, 4/5, 8/100, 17/20, 4/100, by decide +kernel, by decide +kernel, by decide +kernel⟩]

/-- A decline of one point and an increase of eight points are both possible. -/
theorem ambiguous : lower incomplete = -1/100 ∧ upper incomplete = 8/100 := by
  decide +kernel

end MathEconLibExamples.Labor.ParentReturn
