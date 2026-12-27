/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.DietPrices
public import MathEconLibExamples.Choice.SharedMeal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Common-meal diet prices and individualized allocation

This connects the fixed-portion maximum requirement to the actual divisible-food
diet problem. A common purchase plan can be split according to the fixed shares,
but an individualized plan may allocate each food differently. Both use the same
food stocks and prices. Aggregating individual requirements gives only a lower
relaxation, not an allocation theorem.

We use the existing finite LP attainment and DietPrices support certificates,
not a second duality API. Parameters and controls are hypothetical abstract
quantities. There are no diet, health, behavior, or real-world policy claims.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SharedMealDiet

open Finset MathEconLib.Optimization DietPrices SeasonalNutrition SharedMeal

variable {I K F : Type*} [Fintype F]

/-- The purchases offered under given per-food stock bounds. -/
def purchaseStock (u : F → ℝ) : Set (F → ℝ) :=
  {x | ∀ f, 0 ≤ x f ∧ x f ≤ u f}

/-- A common recipe is a purchase plan in the existing shared-meal menu. -/
def commonMenu (A : Matrix K F ℝ) (share : I → ℝ) (r : I → K → ℝ)
    (u : F → ℝ) : Set (F → ℝ) :=
  sharedMenu (purchaseStock u) share A.mulVec r

section Common

variable [Fintype I] [Nonempty I]

/-- Exact reduction of a common recipe to the existing adequate-diet predicate,
including all stock and nonnegativity constraints. -/
theorem commonMenu_iff (A : Matrix K F ℝ) (share : I → ℝ) (r : I → K → ℝ)
    (u x : F → ℝ) (hpos : ∀ i, 0 < share i) :
    x ∈ commonMenu A share r u ↔ Adequate A (requiredTotal share r) u x := by
  unfold commonMenu
  rw [sharedMenu_eq _ _ _ _ hpos]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨fun f => (hx f).1, hr, fun f => (hx f).2⟩
  · rintro ⟨hn, hr, hu⟩
    exact ⟨fun f => ⟨hn f, hu f⟩, hr⟩

/-- Scaled requirement dominance suffices for dominance of the common-recipe
requirements. Unequal fixed shares need not be ordered in this way. -/
theorem requiredTotal_mono (s t : I → ℝ) (r r' : I → K → ℝ)
    (h : ∀ i k, r i k / s i ≤ r' i k / t i) (k : K) :
    requiredTotal s r k ≤ requiredTotal t r' k := by
  unfold requiredTotal
  apply sup'_le
  intro i _
  exact (h i k).trans (le_sup' (fun i => r' i k / t i) (mem_univ i))

variable [Fintype K]

/-- A nonempty common menu with nonnegative prices has an attaining least-cost
basket and native nutrient/stock support certificate, even for continuous purchases. -/
theorem common_attains (A : Matrix K F ℝ) (share : I → ℝ) (r : I → K → ℝ)
    (u c : F → ℝ) (hpos : ∀ i, 0 < share i) (hc : ∀ f, 0 ≤ c f)
    (hne : (commonMenu A share r u).Nonempty) :
    ∃ x p q, x ∈ commonMenu A share r u ∧
      Match A (requiredTotal share r) u c x p q ∧
      ∀ y ∈ commonMenu A share r u, dotProduct c x ≤ dotProduct c y := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, p, q, hm⟩ := strong_duality ((commonMenu_iff A share r u x hpos).mp hx) hc
  exact ⟨y, p, q, (commonMenu_iff A share r u y hpos).mpr hm.1, hm,
    fun z hz => hm.optimal.1 z ((commonMenu_iff A share r u z hpos).mp hz)⟩

/-- An attaining price match gives the exact affordability threshold on the
continuous common menu. No finite-menu assumption is used. -/
theorem access_iff_matched (A : Matrix K F ℝ) (share : I → ℝ) (r : I → K → ℝ)
    (u c x : F → ℝ) (p : K → ℝ) (q : F → ℝ) (cash grant : ℝ)
    (hpos : ∀ i, 0 < share i) (hm : Match A (requiredTotal share r) u c x p q) :
    Access (commonMenu A share r u) (dotProduct c) cash grant ↔
      max 0 (dotProduct c x - cash) ≤ grant := by
  rw [max_le_iff]
  constructor
  · rintro ⟨hg, y, hy, hc⟩
    exact ⟨hg, by linarith [hm.optimal.1 y ((commonMenu_iff A share r u y hpos).mp hy)]⟩
  · rintro ⟨hg, hc⟩
    exact ⟨hg, x, (commonMenu_iff A share r u x hpos).mpr hm.1, by linarith⟩

/-- With the same yields, food prices and stocks, the old nutrient prices
certify a lower bound for any newly adequate common recipe. Its change in
requirements can come from changed minima or fixed portion shares. -/
theorem common_old_price_lower (A : Matrix K F ℝ) (s t : I → ℝ)
    (r r' : I → K → ℝ) (u c x y : F → ℝ) (p : K → ℝ) (q : F → ℝ)
    (ht : ∀ i, 0 < t i) (hm : Match A (requiredTotal s r) u c x p q)
    (hy : y ∈ commonMenu A t r' u) :
    dotProduct (requiredTotal t r' - requiredTotal s r) p ≤ dotProduct c y - dotProduct c x := by
  rw [sub_dotProduct]
  linarith only [hm.2.2, weak_duality ((commonMenu_iff A t r' u y ht).mp hy) hm.2.1]

/-- Nonnegative nutrient prices certify a nonnegative lower bound whenever
the revised scaled minimum dominates the old one. -/
theorem nonneg_scaled_price (s t : I → ℝ) (r r' : I → K → ℝ) (p : K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (h : ∀ i k, r i k / s i ≤ r' i k / t i) :
    0 ≤ dotProduct (requiredTotal t r' - requiredTotal s r) p := by
  exact sum_nonneg fun k _ =>
    mul_nonneg (sub_nonneg.mpr (requiredTotal_mono s t r r' h k)) (hp k)

/-- With unchanged stocks, old and new matched prices bracket the minimum
common-meal bill change under revised requirements or portions. -/
theorem common_sensitivity (A : Matrix K F ℝ) (s t : I → ℝ)
    (r r' : I → K → ℝ) (u c x y : F → ℝ) (p p' : K → ℝ) (q q' : F → ℝ)
    (h : Match A (requiredTotal s r) u c x p q)
    (h' : Match A (requiredTotal t r') u c y p' q') :
    dotProduct (requiredTotal t r' - requiredTotal s r) p ≤ dotProduct c y - dotProduct c x ∧
      dotProduct c y - dotProduct c x ≤ dotProduct (requiredTotal t r' - requiredTotal s r) p' := by
  simpa only [sub_self, zero_dotProduct, sub_zero] using sensitivity h h'

end Common

section Individual

variable [Fintype I]

/-- Total food use across independently allocated individualized portions. -/
def aggregateBasket (v : I × F → ℝ) (f : F) : ℝ := ∑ i, v (i, f)

/-- Aggregate individual nutrient minima, used only as a relaxation. -/
def aggregateNeed (r : I → K → ℝ) (k : K) : ℝ := ∑ i, r i k

/-- Individualized allocation has one variable per person and food, with
shared food stocks and separate nutrient minima for every person. -/
def IndividualAdequate (A : Matrix K F ℝ) (r : I → K → ℝ)
    (u : F → ℝ) (v : I × F → ℝ) : Prop :=
  (∀ a, 0 ≤ v a) ∧ (∀ i k, r i k ≤ A.mulVec (fun f => v (i, f)) k) ∧
    ∀ f, aggregateBasket v f ≤ u f

/-- Each allocated food unit pays the same delivered price. -/
def individualCost (c : F → ℝ) (v : I × F → ℝ) : ℝ :=
  dotProduct (fun a : I × F => c a.2) v

/-- Aggregating food purchases commutes with the native nutrient yield map. -/
theorem aggregate_yield (A : Matrix K F ℝ) (v : I × F → ℝ) (k : K) :
    A.mulVec (aggregateBasket v) k = ∑ i, A.mulVec (fun f => v (i, f)) k := by
  simp only [Matrix.mulVec, dotProduct, aggregateBasket, mul_sum]
  exact sum_comm

/-- The sum of individualized costs is exactly the aggregate purchase bill. -/
theorem aggregate_cost (c : F → ℝ) (v : I × F → ℝ) :
    individualCost c v = dotProduct c (aggregateBasket v) := by
  simp only [individualCost, dotProduct, Fintype.sum_prod_type, aggregateBasket, mul_sum]
  exact sum_comm

/-- Every individually adequate plan induces a feasible aggregate relaxation.
The reverse need not hold even with nonnegative yields and divisible foods. -/
theorem individual_to_aggregate (A : Matrix K F ℝ) (r : I → K → ℝ)
    (u : F → ℝ) (v : I × F → ℝ) (hv : IndividualAdequate A r u v) :
    Adequate A (aggregateNeed r) u (aggregateBasket v) := by
  refine ⟨fun f => sum_nonneg (fun i _ => hv.1 (i, f)), fun k => ?_, hv.2.2⟩
  rw [aggregate_yield]
  exact sum_le_sum fun i _ => hv.2.1 i k

/-- The common purchase plan allocated according to the specified shares. -/
def allocate (share : I → ℝ) (x : F → ℝ) (a : I × F) : ℝ := share a.1 * x a.2

omit [Fintype F] in
/-- Normalized shares preserve the physical aggregate stock. -/
theorem allocate_aggregate (share : I → ℝ) (x : F → ℝ)
    (hsum : (∑ i, share i) = 1) : aggregateBasket (allocate share x) = x := by
  funext f
  exact sum_portions share hsum (x f)

omit [Fintype I] in
/-- Person-specific nutrient yield under the fixed common-recipe allocation. -/
theorem allocate_yield (A : Matrix K F ℝ) (share : I → ℝ) (x : F → ℝ)
    (i : I) (k : K) :
    A.mulVec (fun f => allocate share x (i, f)) k = share i * A.mulVec x k := by
  simp only [Matrix.mulVec, dotProduct, allocate, mul_sum]
  exact sum_congr rfl fun f _ => by ring

/-- The common purchase plan is a special individualized allocation on the
same stocks and with exactly the same cost. -/
theorem common_to_individual (A : Matrix K F ℝ) (share : I → ℝ) (r : I → K → ℝ)
    (u c x : F → ℝ) (hshare : ∀ i, 0 ≤ share i) (hsum : (∑ i, share i) = 1)
    (hx : x ∈ commonMenu A share r u) :
    IndividualAdequate A r u (allocate share x) ∧
      individualCost c (allocate share x) = dotProduct c x := by
  have ht := allocate_aggregate share x hsum
  constructor
  · refine ⟨fun a => mul_nonneg (hshare a.1) (hx.1 a.2).1,
      fun i k => ?_, fun f => ?_⟩
    · rw [allocate_yield]
      exact hx.2 (i, k)
    · rw [ht]
      exact (hx.1 f).2
  · rw [aggregate_cost, ht]

section LP

variable [Fintype K]

private def individualRows [DecidableEq I] [DecidableEq F] (A : Matrix K F ℝ) :
    Matrix ((I × K) ⊕ F) (I × F) ℝ :=
  Matrix.of (Sum.elim (fun (j : I × K) (a : I × F) =>
    if j.1 = a.1 then -A j.2 a.2 else 0) (fun f a => if f = a.2 then 1 else 0))

omit [Fintype K] in
private theorem requirement_row [DecidableEq I] [DecidableEq F] (A : Matrix K F ℝ)
    (v : I × F → ℝ) (i : I) (k : K) :
    (individualRows A).mulVec v (.inl (i, k)) = -A.mulVec (fun f => v (i, f)) k := by
  simp [individualRows, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ite_mul, sum_neg_distrib]

omit [Fintype K] in
private theorem stock_row [DecidableEq I] [DecidableEq F] (A : Matrix K F ℝ)
    (v : I × F → ℝ) (f : F) :
    (individualRows A).mulVec v (.inr f) = aggregateBasket v f := by
  simp [individualRows, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    aggregateBasket]

omit [Fintype K] in
private theorem individual_feasible_iff [DecidableEq I] [DecidableEq F] (A : Matrix K F ℝ)
    (r : I → K → ℝ) (u : F → ℝ) (v : I × F → ℝ) :
    FiniteLP.Feasible (individualRows A) (Sum.elim (fun j : I × K => -r j.1 j.2) u) v ↔
      IndividualAdequate A r u v := by
  simp only [FiniteLP.Feasible, IndividualAdequate, Sum.forall, requirement_row,
    stock_row, Sum.elim_inl, Sum.elim_inr, neg_le_neg_iff, Prod.forall]

omit [Fintype K] in
/-- The individualized least bill is attained by the existing finite LP
theorem, with no assumed allocation optimality or extra stock duplication. -/
theorem individual_attains [Finite K] (A : Matrix K F ℝ) (r : I → K → ℝ) (u c : F → ℝ)
    (hc : ∀ f, 0 ≤ c f) {v : I × F → ℝ} (hv : IndividualAdequate A r u v) :
    ∃ y, IndividualAdequate A r u y ∧
      ∀ z, IndividualAdequate A r u z → individualCost c y ≤ individualCost c z := by
  classical
  letI := Fintype.ofFinite K
  obtain ⟨y, p, hy, hp, he⟩ := FiniteLP.strong
    (c := -(fun a : I × F => c a.2))
    ((individual_feasible_iff A r u v).mpr hv) ⟨0, by
      intro z hz
      rw [neg_dotProduct, neg_nonpos]
      exact sum_nonneg fun a _ => mul_nonneg (hc a.2) (hz.1 a)⟩
  refine ⟨y, (individual_feasible_iff A r u y).mp hy, fun z hz => ?_⟩
  have h := FiniteLP.weak ((individual_feasible_iff A r u z).mpr hz) hp
  rw [← he, neg_dotProduct, neg_dotProduct] at h
  exact neg_le_neg_iff.mp h

/-- Any matched aggregate relaxation is a lower bound on individualized cost. -/
theorem aggregate_bound (A : Matrix K F ℝ) (r : I → K → ℝ) (u c x : F → ℝ)
    (p : K → ℝ) (q : F → ℝ) (v : I × F → ℝ)
    (hm : Match A (aggregateNeed r) u c x p q) (hv : IndividualAdequate A r u v) :
    dotProduct c x ≤ individualCost c v := by
  rw [aggregate_cost]
  exact hm.optimal.1 _ (individual_to_aggregate A r u v hv)

end LP
end Individual

section Premium

variable [Fintype I] [Nonempty I] [Fintype K]

omit [Fintype K] in
/-- Both common and individualized least bills attain under feasible common
stocks and nonnegative delivered costs. Their difference is nonnegative and
is the exact cash premium for access, not an assumption about equal allocations. -/
theorem attained_common_premium [Finite K] (A : Matrix K F ℝ) (share : I → ℝ)
    (r : I → K → ℝ) (u c : F → ℝ) (hs : ∀ i, 0 < share i)
    (hsum : (∑ i, share i) = 1) (hc : ∀ f, 0 ≤ c f)
    (hne : (commonMenu A share r u).Nonempty) :
    ∃ x ∈ commonMenu A share r u, ∃ y,
      IndividualAdequate A r u y ∧
      (∀ z ∈ commonMenu A share r u, dotProduct c x ≤ dotProduct c z) ∧
      (∀ v, IndividualAdequate A r u v → individualCost c y ≤ individualCost c v) ∧
      0 ≤ dotProduct c x - individualCost c y ∧
      ∀ cash grant,
        Access (commonMenu A share r u) (dotProduct c)
          (cash + (dotProduct c x - individualCost c y)) grant ↔
        Access {v | IndividualAdequate A r u v} (individualCost c) cash grant := by
  letI := Fintype.ofFinite K
  obtain ⟨x, _, _, hx, _, hmin⟩ := common_attains A share r u c hs hc hne
  obtain ⟨hv, hb⟩ := common_to_individual A share r u c x (fun i => (hs i).le) hsum hx
  obtain ⟨y, hy, hmin'⟩ := individual_attains A r u c hc hv
  have hle := hmin' _ hv
  rw [hb] at hle
  refine ⟨x, hx, y, hy, hmin, hmin', sub_nonneg.mpr hle, fun cash grant => ?_⟩
  constructor
  · rintro ⟨hg, z, hz, hcost⟩
    exact ⟨hg, y, hy, by linarith [hmin z hz]⟩
  · rintro ⟨hg, v, hv', hcost⟩
    exact ⟨hg, x, hx, by linarith [hmin' v hv']⟩

end Premium

/-! ## Hypothetical sharp controls -/

/-- Two separate foods, each delivering one of two abstract nutrients. -/
def separateYield : Matrix Bool Bool ℝ := Matrix.of fun k f => if k = f then 1 else 0

/-- Person i receives one unit of the separate food labeled i. -/
def separateAllocation (a : Bool × Bool) : ℝ := if a.1 = a.2 then 1 else 0

/-- One unit of each food suffices for individualized complementary needs. -/
theorem separate_individual_one :
    IndividualAdequate separateYield complementaryNeed (fun _ => 1) separateAllocation := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, f⟩
    cases i <;> cases f <;> norm_num [separateAllocation]
  · intro i k
    cases i <;> cases k <;>
      norm_num [complementaryNeed, separateYield, separateAllocation, Matrix.mulVec, dotProduct]
  · intro f
    cases f <;> norm_num [aggregateBasket, separateAllocation, Fintype.sum_bool]

/-- The same stocks cannot serve the common half-portion requirement. -/
theorem separate_common_one_impossible :
    ¬ (commonMenu separateYield halfPortion complementaryNeed (fun _ => 1)).Nonempty := by
  rintro ⟨x, hx⟩
  have h := (commonMenu_iff separateYield halfPortion complementaryNeed _ x
    (by intro i; norm_num [halfPortion])).mp hx
  have hr := h.2.1 false
  rw [(complementary_required_total false).2] at hr
  norm_num [separateYield, Matrix.mulVec, dotProduct] at hr
  linarith [h.2.2 false]

/-- The aggregate relaxation with two units of each stock has a matched
unit-price certificate at one unit of each food. -/
theorem separate_aggregate_match :
    Match separateYield (aggregateNeed complementaryNeed) (fun _ => 2) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  norm_num [Match, Adequate, Prices, aggregateNeed, complementaryNeed, separateYield,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bool.forall_bool]

/-- The common half-portion meal instead requires two units of each food;
its unit nutrient-price certificate attains at that doubled purchase. -/
theorem separate_common_match :
    Match separateYield (requiredTotal halfPortion complementaryNeed) (fun _ => 2) (fun _ => 1)
      (fun _ => 2) (fun _ => 1) (fun _ => 0) := by
  have hr : requiredTotal halfPortion complementaryNeed = fun _ => 2 :=
    funext fun k => (complementary_required_total k).2
  rw [hr]
  norm_num [Match, Adequate, Prices, separateYield, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Bool.forall_bool]

/-- The individualized allocation attains the aggregate relaxation's bill of two. -/
theorem separate_individual_bill :
    IsLeast {b : ℝ | ∃ v, IndividualAdequate separateYield complementaryNeed (fun _ => 2) v ∧
      b = individualCost (fun _ => 1) v} 2 := by
  have h := separate_individual_one
  have hf : IndividualAdequate separateYield complementaryNeed (fun _ => 2) separateAllocation :=
    ⟨h.1, h.2.1, fun f => (h.2.2 f).trans (by norm_num)⟩
  refine ⟨⟨separateAllocation, hf, ?_⟩, ?_⟩
  · simp only [individualCost, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      separateAllocation]
    norm_num
  · rintro _ ⟨v, hv, rfl⟩
    have hb := aggregate_bound separateYield complementaryNeed _ _ _ _ _ v
      separate_aggregate_match hv
    norm_num [dotProduct] at hb
    exact hb

/-- The common recipe's exact attained bill is four under the same two-unit stock. -/
theorem separate_common_bill :
    IsLeast {b : ℝ | ∃ x, x ∈ commonMenu separateYield halfPortion complementaryNeed
      (fun _ => 2) ∧ b = dotProduct (fun _ => 1) x} 4 := by
  have hs (i : Bool) : 0 < halfPortion i := by norm_num [halfPortion]
  refine ⟨⟨fun _ => 2, (commonMenu_iff _ _ _ _ _ hs).mpr separate_common_match.1, ?_⟩, ?_⟩
  · norm_num [dotProduct]
  · rintro _ ⟨x, hx, rfl⟩
    have h := separate_common_match.optimal.1 x ((commonMenu_iff _ _ _ _ _ hs).mp hx)
    norm_num [dotProduct] at h
    simpa [dotProduct] using h

/-- The old aggregate nutrient support prices exactly certify the two-unit
common-meal premium in this instance, with unchanged stocks. -/
theorem separate_price_gap :
    dotProduct (requiredTotal halfPortion complementaryNeed - aggregateNeed complementaryNeed)
      (fun _ => 1) = 2 := by
  have hr : requiredTotal halfPortion complementaryNeed = fun _ => 2 :=
    funext fun k => (complementary_required_total k).2
  have ha : aggregateNeed complementaryNeed = fun _ => 1 :=
    funext fun k => (complementary_required_total k).1
  rw [hr, ha]
  norm_num [dotProduct, Pi.sub_apply]

/-- A single food that delivers both nutrients. -/
def jointYield : Matrix Bool Unit ℝ := Matrix.of fun _ _ => 1

/-- Even with divisible food and nonnegative yields, aggregate feasibility
does not imply individualized feasibility: each person needs the same single
food unit to meet a different nutrient minimum. -/
theorem aggregate_false_positive :
    Adequate jointYield (aggregateNeed complementaryNeed) (fun _ => 1) (fun _ => 1) ∧
      ¬ ∃ v, IndividualAdequate jointYield complementaryNeed (fun _ => 1) v := by
  constructor
  · norm_num [Adequate, jointYield, aggregateNeed, complementaryNeed, Matrix.mulVec,
      dotProduct, Bool.forall_bool]
  · rintro ⟨v, hv⟩
    have h0 := hv.2.1 false false
    have h1 := hv.2.1 true true
    have hu := hv.2.2 ()
    norm_num [complementaryNeed, jointYield, Matrix.mulVec, dotProduct] at h0 h1
    norm_num [aggregateBasket, Fintype.sum_bool] at hu
    linarith

end MathEconLib.Examples.SharedMealDiet
