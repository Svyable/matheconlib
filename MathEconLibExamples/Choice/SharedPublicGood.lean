/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisible shared public-good provision

One unit of provision is nonrival: each beneficiary may use up to the same
shared level, independently, with an individual saturation cap. Linear
nonnegative benefit weights and nonnegative unit provision cost make the
finite linear problem bounded. Native finite LP attainment (using Alexis
Akira Toda's algebraic Farkas lemma) supplies access prices, saturation prices
and a capacity premium. The Samuelson sum is exact for positive provision;
one-sided sums at saturation thresholds bound it. This is a planner's price
certificate, not strategic implementation or a full Lindahl equilibrium.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SharedPublicGood

open Finset MathEconLib.Optimization
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Provision and each beneficiary's served level. -/
abbrev Col (I : Type*) := Unit ⊕ I

/-- Provision capacity, beneficiary access constraints, beneficiary caps. -/
abbrev Row (I : Type*) := Unit ⊕ I ⊕ I

/-- The common provision is purchased once, not once per beneficiary. -/
def PlanFeasible (B : ℝ) (u : I → ℝ) (g : ℝ) (y : I → ℝ) : Prop :=
  0 ≤ g ∧ g ≤ B ∧ ∀ i, 0 ≤ y i ∧ y i ≤ g ∧ y i ≤ u i

/-- Price constraints for the shared provision and for the beneficiary levels. -/
def PriceFeasible (v : I → ℝ) (c p : ℝ) (l m : I → ℝ) : Prop :=
  0 ≤ p ∧ (∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ m i) ∧
    (∑ i, l i) ≤ c + p ∧ ∀ i, v i ≤ l i + m i

/-- Aggregate benefit less the single provision cost. -/
def welfare (v : I → ℝ) (c g : ℝ) (y : I → ℝ) : ℝ :=
  (∑ i, v i * y i) - c * g

/-- The dual bill prices actual provision and saturation capacity. -/
def bill (B : ℝ) (u : I → ℝ) (p : ℝ) (m : I → ℝ) : ℝ :=
  B * p + ∑ i, u i * m i

open scoped Classical in
private def mat : Matrix (Row I) (Col I) ℝ
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => -1
  | .inr (.inl i), .inr j => if j = i then 1 else 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr j => if j = i then 1 else 0

private def rhs (B : ℝ) (u : I → ℝ) : Row I → ℝ :=
  Sum.elim (fun _ ↦ B) (Sum.elim (fun _ ↦ 0) u)

private def coeff (c : ℝ) (v : I → ℝ) : Col I → ℝ :=
  Sum.elim (fun _ ↦ -c) v

private def plan (g : ℝ) (y : I → ℝ) : Col I → ℝ :=
  Sum.elim (fun _ ↦ g) y

private def prices (p : ℝ) (l m : I → ℝ) : Row I → ℝ :=
  Sum.elim (fun _ ↦ p) (Sum.elim l m)

private theorem row_capacity (g : ℝ) (y : I → ℝ) :
    ((mat (I := I)).mulVec (plan g y)) (.inl ()) = g := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mat, plan]

private theorem row_access (g : ℝ) (y : I → ℝ) (i : I) :
    ((mat (I := I)).mulVec (plan g y)) (.inr (.inl i)) = -g + y i := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mat, plan, ite_mul]

private theorem row_cap (g : ℝ) (y : I → ℝ) (i : I) :
    ((mat (I := I)).mulVec (plan g y)) (.inr (.inr i)) = y i := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mat, plan, ite_mul]

private theorem column_provision (p : ℝ) (l m : I → ℝ) :
    ((mat (I := I)).transpose.mulVec (prices p l m)) (.inl ()) =
      p - ∑ i, l i := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mat, prices,
    sum_neg_distrib, sub_eq_add_neg]

private theorem column_service (p : ℝ) (l m : I → ℝ) (i : I) :
    ((mat (I := I)).transpose.mulVec (prices p l m)) (.inr i) = l i + m i := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mat, prices, ite_mul]

private theorem feasible_iff (B : ℝ) (u : I → ℝ) (g : ℝ) (y : I → ℝ) :
    FiniteLP.Feasible mat (rhs B u) (plan g y) ↔ PlanFeasible B u g y := by
  constructor
  · intro h
    refine ⟨h.1 (.inl ()), ?_, fun i ↦ ⟨h.1 (.inr i), ?_, ?_⟩⟩
    · simpa [row_capacity, rhs, prices] using h.2 (.inl ())
    · have h' := h.2 (.inr (.inl i))
      rw [row_access] at h'
      change -g + y i ≤ 0 at h'
      linarith
    · simpa [row_cap, rhs, prices] using h.2 (.inr (.inr i))
  · rintro ⟨hg, hB, hy⟩
    refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
    · rcases i with j | i
      · exact hg
      · exact (hy i).1
    · rcases r with j | r
      · cases j
        simpa [row_capacity, rhs, prices] using hB
      rcases r with i | i
      · rw [row_access]
        change -g + y i ≤ 0
        linarith [(hy i).2.1]
      · simpa [row_cap, rhs, prices] using (hy i).2.2

private theorem covers_iff (v : I → ℝ) (c p : ℝ) (l m : I → ℝ) :
    FiniteLP.Covers mat (coeff c v) (prices p l m) ↔ PriceFeasible v c p l m := by
  constructor
  · intro h
    refine ⟨h.1 (.inl ()), fun i ↦ h.1 (.inr (.inl i)),
      fun i ↦ h.1 (.inr (.inr i)), ?_, fun i ↦ ?_⟩
    · have h' := h.2 (.inl ())
      rw [column_provision] at h'
      change -c ≤ p - ∑ i, l i at h'
      linarith
    · simpa [column_service, coeff, plan] using h.2 (.inr i)
  · rintro ⟨hp, hl, hm, hsum, hv⟩
    refine ⟨fun r ↦ ?_, fun i ↦ ?_⟩
    · rcases r with j | r
      · exact hp
      rcases r with i | i
      · exact hl i
      · exact hm i
    · rcases i with j | i
      · cases j
        rw [column_provision]
        change -c ≤ p - ∑ i, l i
        linarith
      · simpa [column_service, coeff, plan] using hv i

private theorem welfare_lp (v : I → ℝ) (c g : ℝ) (y : I → ℝ) :
    dotProduct (coeff c v) (plan g y) = welfare v c g y := by
  simp [dotProduct, Fintype.sum_sum_type, coeff, plan, welfare]
  ring

private theorem bill_lp (B : ℝ) (u : I → ℝ) (p : ℝ) (l m : I → ℝ) :
    dotProduct (rhs B u) (prices p l m) = bill B u p m := by
  simp [dotProduct, Fintype.sum_sum_type, rhs, prices, bill]

/-- Any feasible supporting price bill certifies a global welfare upper bound. -/
theorem welfare_le_bill {B c p g : ℝ} {u v y l m : I → ℝ}
    (hx : PlanFeasible B u g y) (hp : PriceFeasible v c p l m) :
    welfare v c g y ≤ bill B u p m := by
  rw [← welfare_lp, ← bill_lp B u p l m]
  exact FiniteLP.weak ((feasible_iff B u g y).mpr hx) ((covers_iff v c p l m).mpr hp)

omit [Fintype I] in
private theorem unpack_plan (x : Col I → ℝ) :
    x = plan (x (.inl ())) (fun i ↦ x (.inr i)) := by
  funext i
  rcases i with i | i
  · cases i
    rfl
  · rfl

omit [Fintype I] in
private theorem unpack_price (a : Row I → ℝ) :
    a = prices (a (.inl ())) (fun i ↦ a (.inr (.inl i))) (fun i ↦ a (.inr (.inr i))) := by
  funext r
  rcases r with j | r
  · cases j
    rfl
  rcases r with i | i <;> rfl

/-- Actual native finite LP strong duality: a feasible provision,
beneficiary allocation and supporting prices attain the same welfare/bill. -/
theorem exists_matching (B c : ℝ) (u v : I → ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∃ g y p l m, PlanFeasible B u g y ∧ PriceFeasible v c p l m ∧
      welfare v c g y = bill B u p m := by
  have hzero : FiniteLP.Feasible mat (rhs B u) (plan 0 (fun _ ↦ 0)) :=
    (feasible_iff B u 0 (fun _ ↦ 0)).mpr ⟨le_rfl, hB, fun i ↦ ⟨le_rfl, le_rfl, hu i⟩⟩
  have hbound : ∃ M, ∀ x, FiniteLP.Feasible mat (rhs B u) x →
      dotProduct (coeff c v) x ≤ M := by
    refine ⟨∑ i, v i * u i, fun x hx ↦ ?_⟩
    have hform := unpack_plan x
    rw [hform] at hx ⊢
    rw [welfare_lp]
    have hf := (feasible_iff B u _ _).mp hx
    unfold welfare
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hf.2.2 i).2.2 (hv i))
    exact sub_le_iff_le_add.mpr (hsum.trans (le_add_of_nonneg_right (mul_nonneg hc hf.1)))
  obtain ⟨x, a, hx, ha, he⟩ := FiniteLP.strong (c := coeff c v) hzero hbound
  have hx' := unpack_plan x
  have ha' := unpack_price a
  rw [hx'] at hx he
  rw [ha'] at ha he
  rw [welfare_lp, bill_lp] at he
  exact ⟨_, _, _, _, _, (feasible_iff B u _ _).mp hx, (covers_iff v c _ _ _).mp ha, he⟩

/-- A saturating allocation can always attain the matched bill: each
beneficiary receives the minimum of common provision and their own cap. -/
theorem exists_canonical_matching (B c : ℝ) (u v : I → ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∃ g p l m, PlanFeasible B u g (fun i ↦ min g (u i)) ∧ PriceFeasible v c p l m ∧
      welfare v c g (fun i ↦ min g (u i)) = bill B u p m := by
  obtain ⟨g, y, p, l, m, hx, hp, he⟩ := exists_matching B c u v hB hc hu hv
  have hy : PlanFeasible B u g (fun i ↦ min g (u i)) :=
    ⟨hx.1, hx.2.1, fun i ↦ ⟨le_min hx.1 (hu i), min_le_left _ _, min_le_right _ _⟩⟩
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (le_min (hx.2.2 i).2.1 (hx.2.2 i).2.2) (hv i))
  have hW : welfare v c g y ≤ welfare v c g (fun i ↦ min g (u i)) :=
    sub_le_sub_right hsum _
  exact ⟨g, p, l, m, hy, hp, le_antisymm (welfare_le_bill hy hp) (he ▸ hW)⟩

/-- Economically interpreted local complementarity. -/
def Slackness (B c p g : ℝ) (u v y l m : I → ℝ) : Prop :=
  (B - g) * p = 0 ∧ (c + p - ∑ i, l i) * g = 0 ∧
    ∀ i, (g - y i) * l i = 0 ∧ (u i - y i) * m i = 0 ∧
      (l i + m i - v i) * y i = 0

/-- The native complementary-slackness theorem translated into public-good
capacity, access, saturation and marginal-return conditions. -/
theorem matching_iff_slackness {B c p g : ℝ} {u v y l m : I → ℝ}
    (hx : PlanFeasible B u g y) (hp : PriceFeasible v c p l m) :
    welfare v c g y = bill B u p m ↔ Slackness B c p g u v y l m := by
  rw [← welfare_lp, ← bill_lp B u p l m]
  rw [FiniteLP.eq_iff_complementary_slackness ((feasible_iff B u g y).mpr hx)
    ((covers_iff v c p l m).mpr hp)]
  constructor
  · rintro ⟨hr, ha⟩
    refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa [row_capacity, rhs, prices] using hr (.inl ())
    · have h := ha (.inl ())
      rw [column_provision] at h
      change (p - (∑ i, l i) - -c) * g = 0 at h
      convert h using 1; ring
    · have h := hr (.inr (.inl i))
      rw [row_access] at h
      change (0 - (-g + y i)) * l i = 0 at h
      convert h using 1; ring
    · simpa [row_cap, rhs, prices] using hr (.inr (.inr i))
    · simpa [column_service, coeff, plan] using ha (.inr i)
  · rintro ⟨hb, hg, hi⟩
    refine ⟨fun r ↦ ?_, fun i ↦ ?_⟩
    · rcases r with j | r
      · cases j
        simpa [row_capacity, rhs, prices] using hb
      rcases r with i | i
      · rw [row_access]
        change (0 - (-g + y i)) * l i = 0
        convert (hi i).1 using 1; ring
      · simpa [row_cap, rhs, prices] using (hi i).2.1
    · rcases i with j | i
      · cases j
        rw [column_provision]
        change (p - (∑ i, l i) - -c) * g = 0
        convert hg using 1; ring
      · simpa [column_service, coeff, plan] using (hi i).2.2

/-- Exact public-good welfare shortfall at supporting prices: slack in shared
capacity, unused access and saturation, plus the two activity reduced costs. -/
theorem welfare_gap (B c p g : ℝ) (u v y l m : I → ℝ) :
    bill B u p m - welfare v c g y =
      (B - g) * p + (c + p - ∑ i, l i) * g +
        ∑ i, ((g - y i) * l i + (u i - y i) * m i +
          (l i + m i - v i) * y i) := by
  simp only [bill, welfare, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum, mul_comm (y _)]
  ring

/-- Positive common provision equates the sum of beneficiary access prices
to the unit production cost plus the capacity scarcity premium. -/
theorem samuelson_sum {B c p g : ℝ} {u v y l m : I → ℝ}
    (hs : Slackness B c p g u v y l m) (hg : 0 < g) :
    (∑ i, l i) = c + p := by
  have h := (mul_eq_zero.mp hs.2.1).resolve_right hg.ne'
  linarith

/-- On a positive unsaturated beneficiary level, the access price equals
their marginal benefit. If access is slack, the access price vanishes. -/
theorem beneficiary_prices {B c p g : ℝ} {u v y l m : I → ℝ}
    (hp : PriceFeasible v c p l m) (hs : Slackness B c p g u v y l m) (i : I) :
    (0 < y i → y i < u i → l i = v i) ∧ (y i < g → l i = 0) ∧
      (0 < y i → l i ≤ v i) := by
  refine ⟨fun hy hu ↦ ?_, fun hg ↦ ?_, fun hy ↦ ?_⟩
  · have hm := (mul_eq_zero.mp (hs.2.2 i).2.1).resolve_left (sub_ne_zero.mpr hu.ne')
    have h := (mul_eq_zero.mp (hs.2.2 i).2.2).resolve_right hy.ne'
    linarith
  · exact (mul_eq_zero.mp (hs.2.2 i).1).resolve_left (sub_ne_zero.mpr hg.ne')
  · have h := (mul_eq_zero.mp (hs.2.2 i).2.2).resolve_right hy.ne'
    linarith [hp.2.2.1 i]

/-- At positive canonical provision, the active one-sided marginal values
bracket the cost-plus-scarcity price. Strictly unsaturated beneficiaries count
on both sides; those exactly at their cap count only in the upper sum. -/
theorem samuelson_interval {B c p g : ℝ} {u v y l m : I → ℝ}
    (hp : PriceFeasible v c p l m) (hs : Slackness B c p g u v y l m)
    (hg : 0 < g) (hy : ∀ i, y i = min g (u i)) :
    (∑ i with g < u i, v i) ≤ c + p ∧
      c + p ≤ ∑ i with g ≤ u i, v i := by
  rw [← samuelson_sum hs hg]
  constructor
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : g < u i
    · rw [ite_eq_left hi, (beneficiary_prices hp hs i).1]
      · rw [hy i, min_eq_left hi.le]
        exact hg
      · rw [hy i, min_eq_left hi.le]
        exact hi
    · rw [ite_eq_right hi]
      exact hp.2.1 i
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : g ≤ u i
    · rw [ite_eq_left hi]
      apply (beneficiary_prices hp hs i).2.2
      rw [hy i, min_eq_left hi]
      exact hg
    · rw [ite_eq_right hi, (beneficiary_prices hp hs i).2.1]
      rw [hy i, min_eq_right (le_of_not_ge hi)]
      exact lt_of_not_ge hi

/-- If provision capacity is slack, the scarcity premium is zero and the
one-sided marginal sums bracket the actual provision cost itself. -/
theorem samuelson_interior_interval {B c p g : ℝ} {u v y l m : I → ℝ}
    (hp : PriceFeasible v c p l m) (hs : Slackness B c p g u v y l m)
    (hg : 0 < g) (hB : g < B) (hy : ∀ i, y i = min g (u i)) :
    (∑ i with g < u i, v i) ≤ c ∧ c ≤ ∑ i with g ≤ u i, v i := by
  have h := (mul_eq_zero.mp hs.1).resolve_left (sub_ne_zero.mpr hB.ne')
  simpa only [h, add_zero] using samuelson_interval hp hs hg hy

/-- Without a binding provision cap or any saturated beneficiary, the
ordinary Samuelson sum of marginal benefits equals the production cost. -/
theorem unsaturated_samuelson {B c p g : ℝ} {u v y l m : I → ℝ}
    (hp : PriceFeasible v c p l m) (hs : Slackness B c p g u v y l m)
    (hg : 0 < g) (hB : g < B) (hy : ∀ i, y i = min g (u i))
    (hu : ∀ i, g < u i) : (∑ i, v i) = c := by
  obtain ⟨hlo, hhi⟩ := samuelson_interior_interval hp hs hg hB hy
  rw [sum_filter] at hlo hhi
  simp only [ite_eq_left (hu _), ite_eq_left (hu _).le] at hlo hhi
  exact le_antisymm hlo hhi

end MathEconLib.Examples.SharedPublicGood

