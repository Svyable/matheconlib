/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefCaps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Cap feasibility and attainable final-demand scaling

This is a client of the native productive Leontief inverse and the exact
cap characterization in LeontiefCaps. A failing row of the minimal plan
is already a separating price. For a fixed nonnegative demand shape and
nonnegative capacity bounds, the minimum positive-requirement ratio is
the attainable maximal scale and a binding row supplies supporting rents.

The scale optimization is one-dimensional; this is not a new activity LP,
a full optimal modernization model, or the existence of rents for every
arbitrary welfare objective.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Leontief.CapTargets

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]
variable {A : Matrix I I ℝ} {B : Matrix R I ℝ} {d u : I → ℝ} {c : R → ℝ}

/-- A row is either a sector's gross output requirement or an embodied resource. -/
def need (A : Matrix I I ℝ) (B : Matrix R I ℝ) (d : I → ℝ) : I ⊕ R → ℝ
  | .inl i => ((1 - A)⁻¹ *ᵥ d) i
  | .inr r => ((B * (1 - A)⁻¹) *ᵥ d) r

def cap (u : I → ℝ) (c : R → ℝ) : I ⊕ R → ℝ
  | .inl i => u i
  | .inr r => c r

/-- Fixed-demand feasibility, using the original production inequalities. -/
def feasible (A : Matrix I I ℝ) (B : Matrix R I ℝ) (d u : I → ℝ) (c : R → ℝ) : Prop :=
  ∃ x : I → ℝ, 0 ≤ x ∧ d ≤ (1 - A) *ᵥ x ∧ x ≤ u ∧ B *ᵥ x ≤ c

/-- The native minimal production plan identifies every relevant row. -/
theorem feasible_iff_rows (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    feasible A B d u c ↔ ∀ j, need A B d j ≤ cap u c j := by
  rw [feasible, capped_iff ha hp hb hd]
  constructor
  · rintro ⟨hu, hc⟩ (i | r)
    · exact hu i
    · exact hc r
  · intro h
    exact ⟨fun i => h (.inl i), fun r => h (.inr r)⟩

/-- A fixed target fails precisely when one of its necessary rows fails. -/
theorem infeasible_iff_row (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    ¬ feasible A B d u c ↔ ∃ j, cap u c j < need A B d j := by
  rw [feasible_iff_rows ha hp hb hd]
  constructor
  · intro h
    by_contra hn
    apply h
    intro j
    exact le_of_not_gt fun hj => hn ⟨j, hj⟩
  · rintro ⟨j, hj⟩ h
    exact (not_le_of_gt hj) (h j)

private theorem oneRent_dotProduct {J : Type*} [Fintype J] [DecidableEq J]
    (i : J) (f : J → ℝ) :
    (fun j => if j = i then (1 : ℝ) else 0) ⬝ᵥ f = f i := by
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem zeroRent_dotProduct {J : Type*} [Fintype J] (f : J → ℝ) :
    (0 : J → ℝ) ⬝ᵥ f = 0 := by
  simp [dotProduct]

/-- The price of any selected row is its native one-hot sector/resource rent. -/
theorem row_price (A : Matrix I I ℝ) (B : Matrix R I ℝ) (d u : I → ℝ)
    (c : R → ℝ) (j : I ⊕ R) :
    ∃ (s : I → ℝ) (t : R → ℝ), 0 ≤ s ∧ 0 ≤ t ∧
      ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d = need A B d j ∧
      s ⬝ᵥ u + t ⬝ᵥ c = cap u c j := by
  classical
  cases j with
  | inl i =>
    refine ⟨fun k => if k = i then 1 else 0, 0, ?_, le_rfl, ?_, ?_⟩
    · intro k
      by_cases h : k = i <;> simp [h]
    · simp [charge_bill, oneRent_dotProduct, zeroRent_dotProduct, need]
    · simp [oneRent_dotProduct, zeroRent_dotProduct, cap]
  | inr r =>
    refine ⟨0, fun k => if k = r then 1 else 0, le_rfl, ?_, ?_, ?_⟩
    · intro k
      by_cases h : k = r <;> simp [h]
    · simp [charge_bill, oneRent_dotProduct, zeroRent_dotProduct, need]
    · simp [oneRent_dotProduct, zeroRent_dotProduct, cap]

/-- Exact alternative: an infeasible target has a nonnegative separating
sector/resource price, and every such strict price inequality falsifies feasibility. -/
theorem infeasible_iff_price (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    ¬ feasible A B d u c ↔
      ∃ (s : I → ℝ) (t : R → ℝ), 0 ≤ s ∧ 0 ≤ t ∧
        s ⬝ᵥ u + t ⬝ᵥ c < ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (infeasible_iff_row ha hp hb hd).mp h
    obtain ⟨s, t, hs, ht, hv, hc⟩ := row_price A B d u c j
    exact ⟨s, t, hs, ht, by rwa [hv, hc]⟩
  · rintro ⟨s, t, hs, ht, hprice⟩ h
    have hrows := (feasible_iff_rows ha hp hb hd).mp h
    rw [charge_bill] at hprice
    have h₁ : s ⬝ᵥ ((1 - A)⁻¹ *ᵥ d) ≤ s ⬝ᵥ u :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows (.inl i)) (hs i)
    have h₂ : t ⬝ᵥ ((B * (1 - A)⁻¹) *ᵥ d) ≤ t ⬝ᵥ c :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hrows (.inr r)) (ht r)
    exact (not_le_of_gt hprice) (add_le_add h₁ h₂)

theorem need_smul (A : Matrix I I ℝ) (B : Matrix R I ℝ) (d : I → ℝ)
    (λ : ℝ) (j : I ⊕ R) : need A B (λ • d) j = λ * need A B d j := by
  cases j <;> simp [need, mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem scale_feasible_iff (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) {λ : ℝ} (hλ : 0 ≤ λ) :
    feasible A B (λ • d) u c ↔ ∀ j, λ * need A B d j ≤ cap u c j := by
  have h : 0 ≤ λ • d := fun i => mul_nonneg hλ (hd i)
  rw [feasible_iff_rows ha hp hb h]
  simp only [need_smul]

theorem need_nonneg (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) (j : I ⊕ R) :
    0 ≤ need A B d j := by
  have h : 0 ≤ (1 - A)⁻¹ *ᵥ d := requirements_nonneg ((inverse_iff ha).mp hp).2 hd
  cases j with
  | inl i => exact h i
  | inr r =>
    change 0 ≤ ((B * (1 - A)⁻¹) *ᵥ d) r
    rw [← mulVec_mulVec]
    exact requirements_nonneg hb h r

private theorem min_ratio {J : Type*} [Fintype J] (v w : J → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) (hpos : ∃ j, 0 < v j) :
    ∃ j, 0 < v j ∧ 0 ≤ w j / v j ∧
      (∀ k, w j / v j * v k ≤ w k) ∧
      ∀ λ, (∀ k, λ * v k ≤ w k) → λ ≤ w j / v j := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun k => 0 < v k) (fun k => w k / v k)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨j, hj', div_nonneg (hw j) hj'.le, ?_, ?_⟩
  · intro k
    by_cases hk : 0 < v k
    · exact (le_div_iff₀ hk).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    · have hz : v k = 0 := le_antisymm (le_of_not_gt hk) (hv k)
      rw [hz, mul_zero]
      exact hw k
  · intro λ h
    exact (le_div_iff₀ hj').mpr (h j)

/-- The maximal nonnegative demand scale is attained at a minimum positive
requirement ratio. Its binding row supplies a supporting nonnegative price. -/
theorem greatest_scale (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hpos : ∃ j, 0 < need A B d j) :
    ∃ j, 0 < need A B d j ∧
      IsGreatest {λ : ℝ | 0 ≤ λ ∧ feasible A B (λ • d) u c}
        (cap u c j / need A B d j) ∧
      ∃ (s : I → ℝ) (t : R → ℝ), 0 ≤ s ∧ 0 ≤ t ∧
        ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d = need A B d j ∧
        s ⬝ᵥ u + t ⬝ᵥ c =
          (cap u c j / need A B d j) * (((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d) := by
  have hcap : ∀ j, 0 ≤ cap u c j := by
    rintro (i | r)
    · exact hu i
    · exact hc r
  obtain ⟨j, hj, hn, hf, hm⟩ := min_ratio (need A B d) (cap u c)
    (need_nonneg ha hp hb hd) hcap hpos
  refine ⟨j, hj, ⟨⟨hn, (scale_feasible_iff ha hp hb hd hn).mpr hf⟩, ?_⟩, ?_⟩
  · intro λ hλ
    exact hm λ ((scale_feasible_iff ha hp hb hd hλ.1).mp hλ.2)
  · obtain ⟨s, t, hs, ht, hval, hbill⟩ := row_price A B d u c j
    refine ⟨s, t, hs, ht, hval, ?_⟩
    rw [hbill, hval, div_mul_cancel₀ _ hj.ne']

/-- With no positive requirement, every nonnegative scale is feasible. -/
theorem zero_requirements_unbounded (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hz : ∀ j, need A B d j = 0)
    {λ : ℝ} (hλ : 0 ≤ λ) : feasible A B (λ • d) u c := by
  apply (scale_feasible_iff ha hp hb hd hλ).mpr
  intro j
  rw [hz j, mul_zero]
  cases j with
  | inl i => exact hu i
  | inr r => exact hc r

end MathEconLibExamples.Leontief.CapTargets
