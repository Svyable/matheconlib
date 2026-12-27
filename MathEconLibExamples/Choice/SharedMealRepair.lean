/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.SharedMealDiet
public import MathEconLibExamples.Choice.DietRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restoring access to common and individualized meals

A supply activity adds to the common stock, not to each household's
separate budget. The fixed-share common recipe reduces to the native
repair problem using the largest scaled requirement. An individualized
plan uses the same activities and a single shared stock. Its exact
repair dual is also an instance of DietRepair: retain a reservoir
coordinate for each food and impose that the total allocated amount
does not exceed that reservoir. Replicated coordinate bounds are only
redundant bounds, not permission to duplicate food.

All bills are supply-program costs. The sharp examples use hypothetical
abstract quantities, not nutritional advice.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SharedMealRepair

open Finset DietPrices DietRepair SharedMealDiet SharedMeal

variable {I N F K : Type*} [Fintype I] [Fintype F] [Fintype K]

/-- Fixed shares and one common intervention budget. -/
def CommonCanFund (A : Matrix N F ℝ) (share : I → ℝ) (r : I → N → ℝ)
    (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ) : Prop :=
  ∃ (x : F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
    x ∈ commonMenu A share r (u + B.mulVec z) ∧ dotProduct k z ≤ budget

/-- Household allocations draw on a single common stock after delivery. -/
def IndividualCanFund (A : Matrix N F ℝ) (r : I → N → ℝ) (u : F → ℝ)
    (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ) : Prop :=
  ∃ (v : I × F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
    IndividualAdequate A r (u + B.mulVec z) v ∧ dotProduct k z ≤ budget

section Common

variable [Nonempty I]

/-- Common-menu supply restoration is exactly the native repair problem
at the largest scaled household nutrient requirement. -/
theorem common_repair_iff (A : Matrix N F ℝ) (share : I → ℝ) (r : I → N → ℝ)
    (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ)
    (hs : ∀ i, 0 < share i) :
    CommonCanFund A share r u B k budget ↔
      CanFund A (requiredTotal share r) u B k budget := by
  unfold CommonCanFund CanFund
  simp only [commonMenu_iff A share r _ _ hs]

variable [Fintype N]

/-- Every common-menu repair obeys all native nutrient/stock price tests. -/
theorem common_price_lower (A : Matrix N F ℝ) (share : I → ℝ) (r : I → N → ℝ)
    (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ)
    (hs : ∀ i, 0 < share i) (h : CommonCanFund A share r u B k budget)
    (p : N → ℝ) (q : F → ℝ) (ht : Test A B k p q) :
    dotProduct (requiredTotal share r) p - dotProduct u q ≤ budget :=
  DietRepair.lower_bound ((common_repair_iff A share r u B k budget hs).mp h) ht

/-- The common-menu repair has an exact attained bill and price
certificate, even if some activities are free. -/
theorem common_minimum_repair (A : Matrix N F ℝ) (share : I → ℝ) (r : I → N → ℝ)
    (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ)
    (hs : ∀ i, 0 < share i) (hk : ∀ j, 0 ≤ k j)
    (h : CommonCanFund A share r u B k budget) :
    ∃ x z p q, (∀ j, 0 ≤ z j) ∧ x ∈ commonMenu A share r (u + B.mulVec z) ∧
      Test A B k p q ∧
      dotProduct k z = dotProduct (requiredTotal share r) p - dotProduct u q ∧
      ∀ t, CommonCanFund A share r u B k t ↔ dotProduct k z ≤ t := by
  obtain ⟨x, z, p, q, hz, hx, ht, he, hm⟩ :=
    DietRepair.minimum_repair hk ((common_repair_iff A share r u B k budget hs).mp h)
  exact ⟨x, z, p, q, hz, (commonMenu_iff A share r _ x hs).mpr hx, ht, he,
    fun t ↦ (common_repair_iff A share r u B k t hs).trans (hm t)⟩

/-- A price obstruction to common-menu adequacy, irrespective of the
capital available or the costs of delivery activities. -/
theorem common_impossible_iff (A : Matrix N F ℝ) (share : I → ℝ) (r : I → N → ℝ)
    (u : F → ℝ) (B : Matrix F K ℝ) (hs : ∀ i, 0 < share i) :
    (¬ ∃ (x : F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
      x ∈ commonMenu A share r (u + B.mulVec z)) ↔
      ∃ p q, Test A B 0 p q ∧ dotProduct u q < dotProduct (requiredTotal share r) p := by
  simpa only [commonMenu_iff A share r _ _ hs] using
    (DietRepair.impossible_iff (A := A) (r := requiredTotal share r) (u := u) (B := B))

end Common

/-- Every common recipe splits into a jointly stock-feasible individual
allocation at the same intervention cost. -/
theorem common_to_individual_repair (A : Matrix N F ℝ) (share : I → ℝ)
    (r : I → N → ℝ) (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ)
    (hs : ∀ i, 0 ≤ share i) (hsum : ∑ i, share i = 1)
    (h : CommonCanFund A share r u B k budget) :
    IndividualCanFund A r u B k budget := by
  obtain ⟨x, z, hz, hx, hb⟩ := h
  exact ⟨allocate share x, z, hz,
    (common_to_individual A share r _ (fun _ ↦ 0) x hs hsum hx).1, hb⟩

section Individual

open Classical in
/-- In the lifted repair problem, the left coordinates allocate food
to specific people; right coordinates are the single common reservoirs.
The right rows constrain total allocation by the reservoir. -/
def reservoirYield (A : Matrix N F ℝ) :
    Matrix ((I × N) ⊕ F) ((I × F) ⊕ F) ℝ :=
  Matrix.of fun row col =>
    match row, col with
    | .inl (i, n), .inl (j, f) => if i = j then A n f else 0
    | .inl _, .inr _ => 0
    | .inr f, .inl a => if f = a.2 then -1 else 0
    | .inr f, .inr g => if f = g then 1 else 0

/-- The added reservoir rows require nonnegative stock slack. -/
def reservoirNeed (r : I → N → ℝ) : (I × N) ⊕ F → ℝ :=
  Sum.elim (fun a ↦ r a.1 a.2) 0

/-- Each allocation coordinate is bounded by the total corresponding
stock; the reservoir rows enforce the stronger shared constraint. -/
def reservoirStock (u : F → ℝ) : (I × F) ⊕ F → ℝ :=
  Sum.elim (fun a ↦ u a.2) u

/-- Delivery activity is unchanged; only its stock representation is
lifted to the reservoir and allocation coordinates. -/
def reservoirSupply (B : Matrix F K ℝ) : Matrix ((I × F) ⊕ F) K ℝ :=
  Matrix.of fun a j ↦ Sum.elim (fun l ↦ B l.2 j) (fun f ↦ B f j) a

omit [Fintype I] [Fintype F] in
theorem reservoir_stock_update (u : F → ℝ) (B : Matrix F K ℝ) (z : K → ℝ) :
    reservoirStock (I := I) (u + B.mulVec z) =
      reservoirStock u + (reservoirSupply B).mulVec z := by
  funext a
  cases a <;> rfl

private theorem reservoir_person_row (A : Matrix N F ℝ)
    (w : (I × F) ⊕ F → ℝ) (i : I) (n : N) :
    (reservoirYield A).mulVec w (.inl (i, n)) =
      A.mulVec (fun f ↦ w (.inl (i, f))) n := by
  classical
  simp [reservoirYield, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul]

private theorem reservoir_stock_row (A : Matrix N F ℝ)
    (w : (I × F) ⊕ F → ℝ) (f : F) :
    (reservoirYield A).mulVec w (.inr f) =
      w (.inr f) - aggregateBasket (fun a ↦ w (.inl a)) f := by
  classical
  simp [reservoirYield, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, aggregateBasket, sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- Lift an actual stock-feasible household allocation by its total
allocated food per reservoir. No extra delivery is needed. -/
theorem individual_lift (A : Matrix N F ℝ) (r : I → N → ℝ) (u : F → ℝ)
    (v : I × F → ℝ) (hv : IndividualAdequate A r u v) :
    Adequate (reservoirYield A) (reservoirNeed r) (reservoirStock u)
      (Sum.elim v (aggregateBasket v)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | f)
    · exact hv.1 a
    · exact sum_nonneg fun i _ ↦ hv.1 (i, f)
  · rintro (⟨i, n⟩ | f)
    · rw [reservoir_person_row]
      exact hv.2.1 i n
    · rw [reservoir_stock_row]
      exact sub_nonneg.mpr (le_refl (aggregateBasket v f))
  · rintro (⟨i, f⟩ | f)
    · exact (Finset.single_le_sum (f := fun j ↦ v (j, f))
        (fun j _ ↦ hv.1 (j, f)) (mem_univ i)).trans (hv.2.2 f)
    · exact hv.2.2 f

/-- Project a lifted adequate plan to genuine jointly feasible household
allocations, using the required reservoir rows. -/
theorem individual_project (A : Matrix N F ℝ) (r : I → N → ℝ) (u : F → ℝ)
    (w : (I × F) ⊕ F → ℝ)
    (hw : Adequate (reservoirYield A) (reservoirNeed r) (reservoirStock u) w) :
    IndividualAdequate A r u (fun a ↦ w (.inl a)) := by
  refine ⟨fun a ↦ hw.1 (.inl a), fun i n ↦ ?_, fun f ↦ ?_⟩
  · have h := hw.2.1 (.inl (i, n))
    rwa [reservoir_person_row] at h
  · have h := hw.2.1 (.inr f)
    rw [reservoir_stock_row] at h
    exact (sub_nonneg.mp h).trans (hw.2.2 (.inr f))

/-- Individualized repair is equivalent to native repair on the lifted
stock/requirement system, with precisely the same activity quantities
and bill. This is not the aggregate nutrient relaxation. -/
theorem individual_repair_iff (A : Matrix N F ℝ) (r : I → N → ℝ) (u : F → ℝ)
    (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ) :
    IndividualCanFund A r u B k budget ↔
      CanFund (reservoirYield A) (reservoirNeed r) (reservoirStock u)
        (reservoirSupply B) k budget := by
  constructor
  · rintro ⟨v, z, hz, hv, hb⟩
    refine ⟨Sum.elim v (aggregateBasket v), z, hz, ?_, hb⟩
    rw [← reservoir_stock_update]
    exact individual_lift A r _ v hv
  · rintro ⟨w, z, hz, hw, hb⟩
    rw [← reservoir_stock_update] at hw
    exact ⟨fun a ↦ w (.inl a), z, hz, individual_project A r _ w hw, hb⟩

variable [Fintype N]

/-- The individualized minimum intervention also attains and has a
native price certificate on the reservoir representation. -/
theorem individual_minimum_repair (A : Matrix N F ℝ) (r : I → N → ℝ) (u : F → ℝ)
    (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ) (hk : ∀ j, 0 ≤ k j)
    (h : IndividualCanFund A r u B k budget) :
    ∃ (v : I × F → ℝ) (z : K → ℝ) (p : (I × N) ⊕ F → ℝ)
      (q : (I × F) ⊕ F → ℝ), (∀ j, 0 ≤ z j) ∧
      IndividualAdequate A r (u + B.mulVec z) v ∧
      Test (reservoirYield A) (reservoirSupply B) k p q ∧
      dotProduct k z = dotProduct (reservoirNeed r) p - dotProduct (reservoirStock u) q ∧
      ∀ t, IndividualCanFund A r u B k t ↔ dotProduct k z ≤ t := by
  obtain ⟨w, z, p, q, hz, hw, ht, he, hm⟩ :=
    DietRepair.minimum_repair hk ((individual_repair_iff A r u B k budget).mp h)
  rw [← reservoir_stock_update] at hw
  exact ⟨fun a ↦ w (.inl a), z, p, q, hz, individual_project A r _ w hw, ht, he,
    fun t ↦ (individual_repair_iff A r u B k t).trans (hm t)⟩

omit [Fintype N] in
/-- With normalized positive shares and a feasible common repair, both
minimum bills attain and the individualized bill is no larger. -/
theorem individual_minimum_le_common [Nonempty I] [Finite N] (A : Matrix N F ℝ) (share : I → ℝ)
    (r : I → N → ℝ) (u : F → ℝ) (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ)
    (hs : ∀ i, 0 < share i) (hsum : ∑ i, share i = 1) (hk : ∀ j, 0 ≤ k j)
    (h : CommonCanFund A share r u B k budget) :
    ∃ c d : ℝ, IsLeast {t | CommonCanFund A share r u B k t} c ∧
      IsLeast {t | IndividualCanFund A r u B k t} d ∧ d ≤ c := by
  let := Fintype.ofFinite N
  obtain ⟨x, z, p, q, hz, hx, ht, he, hm⟩ :=
    common_minimum_repair A share r u B k budget hs hk h
  obtain ⟨v, w, p', q', hw, hv, ht', he', hn⟩ :=
    individual_minimum_repair A r u B k budget hk
      (common_to_individual_repair A share r u B k budget (fun i ↦ (hs i).le) hsum h)
  have hc := (hm (dotProduct k z)).mpr le_rfl
  refine ⟨dotProduct k z, dotProduct k w, ⟨hc, fun t ht ↦ (hm t).mp ht⟩,
    ⟨(hn _).mpr le_rfl, fun t ht ↦ (hn t).mp ht⟩, ?_⟩
  exact (hn _).mp (common_to_individual_repair A share r u B k _ (fun i ↦ (hs i).le) hsum hc)

end Individual

/-! ## Sharp hypothetical two-person control -/

open SeasonalNutrition

theorem separate_individual_repair_iff (k : Bool → ℝ) (hk : ∀ i, 0 ≤ k i)
    (budget : ℝ) :
    IndividualCanFund separateYield complementaryNeed (fun _ ↦ 1) separateYield k budget ↔
      0 ≤ budget := by
  constructor
  · rintro ⟨v, z, hz, hv, hb⟩
    exact (sum_nonneg fun i _ ↦ mul_nonneg (hk i) (hz i)).trans hb
  · intro hb
    refine ⟨separateAllocation, 0, fun _ ↦ le_rfl, ?_, ?_⟩
    · simpa only [Matrix.mulVec_zero, add_zero] using separate_individual_one
    · simpa only [dotProduct_zero] using hb

/-- Direct delivery of one more unit of each food is the exact common
half-portion repair. Its supply bill is the sum of the two activity costs. -/
theorem separate_common_repair_iff (k : Bool → ℝ) (hk : ∀ i, 0 ≤ k i)
    (budget : ℝ) :
    CommonCanFund separateYield halfPortion complementaryNeed (fun _ ↦ 1)
        separateYield k budget ↔ k false + k true ≤ budget := by
  have hs (i : Bool) : 0 < halfPortion i := by norm_num [halfPortion]
  rw [common_repair_iff _ _ _ _ _ _ _ hs]
  have hr : requiredTotal halfPortion complementaryNeed = fun _ ↦ 2 :=
    funext fun n ↦ (complementary_required_total n).2
  have hp : Test separateYield separateYield k k k := by
    norm_num [Test, Prices, separateYield, Matrix.mulVec, dotProduct, Bool.forall_bool, hk]
  constructor
  · intro h
    have hl := DietRepair.lower_bound h hp
    rw [hr] at hl
    norm_num [dotProduct] at hl
    linarith
  · intro hb
    refine ⟨fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
    · have hu : (fun _ : Bool ↦ (1 : ℝ)) + separateYield.mulVec (fun _ ↦ 1) =
          fun _ ↦ 2 := by
        funext i
        cases i <;> norm_num [separateYield, Matrix.mulVec, dotProduct, Pi.add_apply]
      rw [hu]
      exact separate_common_match.1
    · norm_num [dotProduct]
      linarith

/-- If neither activity adds any stock, no budget repairs the common
meal, although the individualized plan already exists. -/
theorem separate_no_supply_impossible (k : Bool → ℝ) :
    ¬ ∃ budget, CommonCanFund separateYield halfPortion complementaryNeed (fun _ ↦ 1)
      (0 : Matrix Bool Bool ℝ) k budget := by
  rintro ⟨budget, x, z, hz, hx, hb⟩
  apply separate_common_one_impossible
  exact ⟨x, by simpa only [Matrix.zero_mulVec, add_zero] using hx⟩

end MathEconLib.Examples.SharedMealRepair
