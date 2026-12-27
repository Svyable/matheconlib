/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.SeasonalNutrition
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed shared portions and household food access

A common recipe has total nutrient amounts, and every person receives a fixed
positive fraction of each amount. We characterize adequacy and compare access
to individualized baskets using the existing menu and access definitions.
A common-meal requirement is a maximum of scaled individual minima, not their
sum. A finite cost premium requires both adequate menus to be nonempty.

The supplement result assumes independently divisible nutrient units; it does
not model food composition, nutrient interactions, consumption, or health.
Requirements, portion shares, stocks, prices and availability are model inputs.
The two-person controls are hypothetical, not dietary advice.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SharedMeal

open Finset Preferences SeasonalNutrition

variable {I K X Y : Type*}

/-- Nutrient content of the fixed portion received by each person. -/
def portionContent (share : I → ℝ) (total : X → K → ℝ) (x : X) (p : I × K) : ℝ :=
  share p.1 * total x p.2

/-- Common recipes satisfying every person's minimum under fixed portions. -/
def sharedMenu (stock : Set X) (share : I → ℝ) (total : X → K → ℝ)
    (need : I → K → ℝ) : Set X :=
  menu stock (portionContent share total) (fun p => need p.1 p.2)

section Requirement

variable [Fintype I] [Nonempty I]

/-- The minimum total recipe amount needed for a nutrient under fixed portions. -/
def requiredTotal (share : I → ℝ) (need : I → K → ℝ) (k : K) : ℝ :=
  univ.sup' univ_nonempty (fun i => need i k / share i)

/-- Exact coordinatewise adequacy test. Positivity of every share is essential;
normalization is needed for conservation, but not for this equivalence. -/
theorem adequate_iff (share : I → ℝ) (need : I → K → ℝ) (z : K → ℝ)
    (hpos : ∀ i, 0 < share i) :
    (∀ i k, need i k ≤ share i * z k) ↔ ∀ k, requiredTotal share need k ≤ z k := by
  constructor
  · intro h k
    unfold requiredTotal
    apply sup'_le
    intro i _
    exact (div_le_iff₀ (hpos i)).mpr (by simpa [mul_comm] using h i k)
  · intro h i k
    have hle : need i k / share i ≤ requiredTotal share need k :=
      le_sup' (fun j => need j k / share j) (mem_univ i)
    have h' := (div_le_iff₀ (hpos i)).mp (hle.trans (h k))
    simpa [mul_comm] using h'

/-- Use the existing menu API with a single total requirement per nutrient. -/
theorem sharedMenu_eq (stock : Set X) (share : I → ℝ) (total : X → K → ℝ)
    (need : I → K → ℝ) (hpos : ∀ i, 0 < share i) :
    sharedMenu stock share total need = menu stock total (requiredTotal share need) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, (adequate_iff share need (total x) hpos).mp (fun i k => hx.2 (i, k))⟩
  · intro hx
    exact ⟨hx.1, fun p => (adequate_iff share need (total x) hpos).mpr hx.2 p.1 p.2⟩

omit [Nonempty I] in
/-- Normalized shares conserve the total amount of each nutrient. -/
theorem sum_portions (share : I → ℝ) (hshare : (∑ i, share i) = 1) (z : ℝ) :
    (∑ i, share i * z) = z := by
  rw [← sum_mul, hshare, one_mul]

/-- The aggregate minimum alone is necessary, but the largest scaled individual
minimum is the exact common-recipe constraint. -/
theorem sum_need_le (share : I → ℝ) (need : I → K → ℝ) (hpos : ∀ i, 0 < share i)
    (hshare : (∑ i, share i) = 1) (k : K) :
    (∑ i, need i k) ≤ requiredTotal share need k := by
  have h := (adequate_iff share need (requiredTotal share need) hpos).mpr (fun _ => le_rfl)
  calc
    (∑ i, need i k) ≤ ∑ i, share i * requiredTotal share need k :=
      sum_le_sum fun i _ => h i k
    _ = requiredTotal share need k := sum_portions share hshare _

end Requirement

/-- When a common recipe maps into an individually allocated available basket
with at least the same content per person, its adequacy is preserved. -/
theorem shared_mem_individual_menu (stockS : Set X) (stockI : Set Y)
    (share : I → ℝ) (total : X → K → ℝ) (content : Y → I × K → ℝ)
    (need : I → K → ℝ) (lift : X → Y)
    (hstock : ∀ x ∈ stockS, lift x ∈ stockI)
    (hcontent : ∀ x ∈ stockS, ∀ i k, share i * total x k ≤ content (lift x) (i, k)) :
    ∀ x ∈ sharedMenu stockS share total need,
      lift x ∈ menu stockI content (fun p => need p.1 p.2) := by
  intro x hx
  exact ⟨hstock x hx.1, fun p => (hx.2 p).trans (hcontent x hx.1 p.1 p.2)⟩

/-- A stock-preserving and cost-nonincreasing basket map preserves access.
Use `shared_mem_individual_menu` for common recipes mapped into individualized baskets. -/
theorem access_of_menu_map (A : Set X) (C : Set Y) (lift : X → Y)
    (costA : X → ℝ) (costC : Y → ℝ)
    (hmap : ∀ x ∈ A, lift x ∈ C) (hcost : ∀ x ∈ A, costC (lift x) ≤ costA x)
    (cash grant : ℝ) : Access A costA cash grant → Access C costC cash grant := by
  rintro ⟨hg, x, hx, hc⟩
  exact ⟨hg, lift x, hmap x hx, (hcost x hx).trans hc⟩

/-- Exact cost premium between a restricted and a flexible finite menu.
The minimizing baskets witness the premium, and shifting cash by the premium
makes the access predicates agree for every cash level and grant. The
comparison requires a nonempty adequate menu on both sides. -/
theorem finite_menu_premium (A : Set X) (C : Set Y)
    (hAf : A.Finite) (hCf : C.Finite) (hA : A.Nonempty) (hC : C.Nonempty)
    (costA : X → ℝ) (costC : Y → ℝ) (lift : X → Y)
    (hmap : ∀ x ∈ A, lift x ∈ C) (hcost : ∀ x ∈ A, costC (lift x) ≤ costA x) :
    ∃ x ∈ A, ∃ y ∈ C,
      (∀ x' ∈ A, costA x ≤ costA x') ∧
      (∀ y' ∈ C, costC y ≤ costC y') ∧
      0 ≤ costA x - costC y ∧
      ∀ cash grant, Access A costA (cash + (costA x - costC y)) grant ↔
        Access C costC cash grant := by
  obtain ⟨x, hx, _⟩ := threshold A hAf hA costA 0
  obtain ⟨y, hy, _⟩ := threshold C hCf hC costC 0
  have hx' := (Choice.mem_maximizers_ofUtility _).mp hx
  have hy' := (Choice.mem_maximizers_ofUtility _).mp hy
  have minA (x' : X) (h : x' ∈ A) : costA x ≤ costA x' := by
    have h' := hx'.2 h
    change -costA x' ≤ -costA x at h'
    linarith only [h']
  have minC (y' : Y) (h : y' ∈ C) : costC y ≤ costC y' := by
    have h' := hy'.2 h
    change -costC y' ≤ -costC y at h'
    linarith only [h']
  refine ⟨x, hx'.1, y, hy'.1, minA, minC,
    sub_nonneg.mpr ((minC (lift x) (hmap x hx'.1)).trans (hcost x hx'.1)), ?_⟩
  intro cash grant
  constructor
  · rintro ⟨hg, x', hx'', hc⟩
    exact ⟨hg, y, hy'.1, by linarith [minA x' hx'']⟩
  · rintro ⟨hg, y', hy'', hc⟩
    exact ⟨hg, x, hx'.1, by linarith [minC y' hy'']⟩

/-- A person's shortfall in a single independently divisible nutrient unit. -/
def deficit (share : I → ℝ) (need : I → K → ℝ) (z : K → ℝ) (i : I) (k : K) : ℝ :=
  max 0 (need i k - share i * z k)

/-- The deficit is the componentwise least nonnegative supplement meeting the
given nutrient minimum. No claim is made about a feasible food recipe. -/
theorem supplement_iff (share : I → ℝ) (need : I → K → ℝ) (z : K → ℝ)
    (k : K) (s : I → ℝ) :
    (∀ i, 0 ≤ s i ∧ need i k ≤ share i * z k + s i) ↔
      ∀ i, deficit share need z i k ≤ s i := by
  constructor
  · intro h i
    exact max_le (h i).1 (by linarith [(h i).2])
  · intro h i
    exact ⟨(le_max_left _ _).trans (h i),
      by linarith [(le_max_right 0 (need i k - share i * z k)).trans (h i)]⟩

/-- The least total supplement in a freely divisible nutrient is the sum of
individual shortfalls, attained by the shortfall assignment itself. -/
theorem supplement_budget_iff [Fintype I] (share : I → ℝ) (need : I → K → ℝ)
    (z : K → ℝ) (k : K) (B : ℝ) :
    (∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ need i k ≤ share i * z k + s i) ∧
      (∑ i, s i) ≤ B) ↔ (∑ i, deficit share need z i k) ≤ B := by
  constructor
  · rintro ⟨s, hs, hb⟩
    exact (sum_le_sum fun i _ => (supplement_iff share need z k s).mp hs i).trans hb
  · intro h
    exact ⟨fun i => deficit share need z i k,
      (supplement_iff share need z k _).mpr (fun _ => le_rfl), h⟩

/-! ## Hypothetical complementary requirements -/

/-- Two people need different nutrients, one unit each. -/
def complementaryNeed (i k : Bool) : ℝ := if i = k then 1 else 0

/-- Each person receives half the common recipe. -/
def halfPortion (_ : Bool) : ℝ := 1 / 2

/-- At most one unit of each abstract nutrient is available. -/
def oneUnitStock : Set (Bool → ℝ) :=
  {z | ∀ k, 0 ≤ z k ∧ z k ≤ 1}

/-- Individual allocations may divide each nutrient differently, but cannot
consume more than the same one-unit total stock. -/
def individualOneUnitStock : Set (Bool → Bool → ℝ) :=
  {x | (∀ i k, 0 ≤ x i k) ∧ ∀ k, (∑ i, x i k) ≤ 1}

/-- The aggregate needs one unit, while fixed half portions require two. -/
theorem complementary_required_total (k : Bool) :
    (∑ i : Bool, complementaryNeed i k) = 1 ∧
      requiredTotal halfPortion complementaryNeed k = 2 := by
  constructor
  · cases k <;> norm_num [complementaryNeed, Fintype.sum_bool]
  · unfold requiredTotal
    apply le_antisymm
    · apply sup'_le
      intro i _
      cases i <;> cases k <;> norm_num [halfPortion, complementaryNeed]
    · have h := le_sup' (fun i : Bool => complementaryNeed i k / halfPortion i) (mem_univ k)
      simpa [halfPortion, complementaryNeed] using h

/-- The map to individualized allocations preserves the stock bound exactly. -/
theorem complementary_stock_map (z : Bool → ℝ) (hz : z ∈ oneUnitStock) :
    (fun i k => halfPortion i * z k) ∈ individualOneUnitStock := by
  refine ⟨fun i k => mul_nonneg (by norm_num [halfPortion]) (hz k).1, fun k => ?_⟩
  rw [sum_portions halfPortion (by norm_num [halfPortion, Fintype.sum_bool])]
  exact (hz k).2

/-- Under the same one-unit aggregate stock no common half-portion meal is adequate. -/
theorem complementary_no_shared_access (cost : (Bool → ℝ) → ℝ) (cash : ℝ) :
    ¬ ∃ grant,
      Access (sharedMenu oneUnitStock halfPortion id complementaryNeed) cost cash grant := by
  rw [any_grant_iff, sharedMenu_eq _ _ _ _ (by intro i; norm_num [halfPortion])]
  rintro ⟨z, hz⟩
  have h := hz.2 false
  change requiredTotal halfPortion complementaryNeed false ≤ z false at h
  rw [(complementary_required_total false).2] at h
  linarith [(hz.1 false).2]

/-- The individualized allocation is available under the same stock and
satisfies every minimum; it is accessible at zero cost with no cash or grant. -/
theorem complementary_individual_access :
    Access (menu individualOneUnitStock (fun x (p : Bool × Bool) => x p.1 p.2)
      (fun p => complementaryNeed p.1 p.2)) (fun _ => 0) 0 0 := by
  refine ⟨le_rfl, complementaryNeed, ⟨?_, fun _ => le_rfl⟩, by norm_num⟩
  refine ⟨?_, ?_⟩
  · intro i k
    cases i <;> cases k <;> norm_num [complementaryNeed]
  · intro k
    rw [(complementary_required_total k).1]

/-- Under fixed half portions, the missing freely divisible nutrient amount
at the one-unit stock is exactly one half, for either nutrient. -/
theorem complementary_supplement_threshold (k : Bool) (B : ℝ) :
    (∃ s : Bool → ℝ, (∀ i, 0 ≤ s i ∧ complementaryNeed i k ≤
      halfPortion i * 1 + s i) ∧ (∑ i, s i) ≤ B) ↔ 1 / 2 ≤ B := by
  rw [supplement_budget_iff halfPortion complementaryNeed (fun _ => 1)]
  cases k <;> norm_num [deficit, complementaryNeed, halfPortion, Fintype.sum_bool]

/-- Two recipe choices with one or two units, respectively, of each nutrient. -/
def recipeTotal (b : Bool) (_ : Bool) : ℝ := if b then 2 else 1

/-- The same stock choices when allocating individual nutrient amounts. -/
def individualRecipe (b : Bool) (p : Bool × Bool) : ℝ :=
  if b then 1 else complementaryNeed p.1 p.2

/-- Hypothetical delivered cost of the low and high stock choices. -/
def recipeCost (b : Bool) : ℝ := if b then 2 else 1

private theorem shared_recipe_menu :
    sharedMenu Set.univ halfPortion recipeTotal complementaryNeed = {true} := by
  rw [sharedMenu_eq _ _ _ _ (by intro i; norm_num [halfPortion])]
  ext b
  cases b
  · constructor
    · intro h
      have h' := h.2 false
      rw [(complementary_required_total false).2] at h'
      norm_num [recipeTotal] at h'
    · simp
  · constructor
    · intro _
      simp
    · intro _
      refine ⟨Set.mem_univ _, fun k => ?_⟩
      rw [(complementary_required_total k).2]
      norm_num [recipeTotal]

private theorem individual_recipe_menu :
    menu Set.univ individualRecipe (fun p => complementaryNeed p.1 p.2) = Set.univ := by
  ext b
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    refine ⟨Set.mem_univ _, fun p => ?_⟩
    rcases p with ⟨i, k⟩
    cases b <;> cases i <;> cases k <;> norm_num [individualRecipe, complementaryNeed]

/-- If both one-unit and two-unit stocks are available, the common meal has
an exact one-unit cash premium over individualized allocation. Both menus are
finite and the flexible menu contains the shared feasible recipe. -/
theorem complementary_cost_premium (cash grant : ℝ) :
    Access (sharedMenu Set.univ halfPortion recipeTotal complementaryNeed)
      recipeCost (cash + 1) grant ↔
      Access (menu Set.univ individualRecipe (fun p => complementaryNeed p.1 p.2))
        recipeCost cash grant := by
  rw [shared_recipe_menu, individual_recipe_menu]
  obtain ⟨x, hx, y, _, _, hmin, _, hiff⟩ := finite_menu_premium
    ({true} : Set Bool) (Set.univ : Set Bool) (Set.toFinite _) (Set.toFinite _)
    ⟨true, by simp⟩ ⟨false, Set.mem_univ _⟩ recipeCost recipeCost id
    (fun _ _ => Set.mem_univ _) (fun _ _ => le_rfl)
  have hx' : x = true := by simpa using hx
  have hy' : y = false := by
    cases y
    · rfl
    · have h := hmin false (Set.mem_univ _)
      norm_num [recipeCost] at h
  subst x
  subst y
  have h := hiff cash grant
  norm_num [recipeCost] at h ⊢
  exact h

end MathEconLib.Examples.SharedMeal
