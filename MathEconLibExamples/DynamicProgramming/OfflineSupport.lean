/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Offline evaluation at the level of complete histories

Use the behavior and target path masses b and t. Outcomes agree on observed
histories. Each missing conditional mean may vary independently in [L,U].
No parametric extrapolation or additional restrictions across histories are imposed.
Only nonnegativity of target weights is needed for the bounds.
-/

@[expose] public section

namespace MathEconLib.Examples.OfflineSupport

open Finset

variable {H : Type*} [Fintype H]

noncomputable def value (t r : H → ℝ) : ℝ := ∑ i, t i * r i

/-- The population importance-weighted functional. At behavior mass zero the
term vanishes regardless of the division convention. -/
noncomputable def reweighted (b t r : H → ℝ) : ℝ :=
  ∑ i, b i * (t i / b i) * r i

noncomputable def missing (b t : H → ℝ) : ℝ :=
  ∑ i, if b i = 0 then t i else 0

theorem covered (b t r : H → ℝ) (h : ∀ i, b i = 0 → t i = 0) :
    reweighted b t r = value t r := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : b i = 0
  · simp [hi, h i hi]
  · rw [mul_div_cancel₀ _ hi]

/-- A constant completion is sufficient at either endpoint and in the interior. -/
noncomputable def fill (b r : H → ℝ) (a : ℝ) (i : H) : ℝ :=
  if b i = 0 then a else r i

theorem value_fill (b t r : H → ℝ) (a : ℝ) :
    value t (fill b r a) = reweighted b t r + missing b t * a := by
  unfold value reweighted missing
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : b i = 0
  · simp [fill, h]
  · simp only [fill, ite_eq_right h, mul_div_cancel₀ _ h, zero_mul, add_zero]

/-- Complete sharp interval. The observed means need no extrapolation. -/
theorem attainable_iff (b t r : H → ℝ) (ht : ∀ i, 0 ≤ t i)
    {L U : ℝ} (hLU : L ≤ U) (v : ℝ) :
    (∃ y : H → ℝ, (∀ i, b i ≠ 0 → y i = r i) ∧
      (∀ i, b i = 0 → L ≤ y i ∧ y i ≤ U) ∧ value t y = v) ↔
    reweighted b t r + missing b t * L ≤ v ∧ v ≤ reweighted b t r + missing b t * U := by
  constructor
  · rintro ⟨y, ho, hm, rfl⟩
    rw [← value_fill, ← value_fill]
    constructor
    · refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht i)
      unfold fill
      split
      next h => exact (hm i h).1
      next h => exact (ho i h).symm.le
    · refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht i)
      unfold fill
      split
      next h => exact (hm i h).2
      next h => exact (ho i h).le
  · rintro ⟨hl, hu⟩
    have hn : 0 ≤ missing b t :=
      sum_nonneg fun i _ ↦ by split <;> simp [ht i]
    have ha : ∃ a, L ≤ a ∧ a ≤ U ∧ reweighted b t r + missing b t * a = v := by
      rcases hn.eq_or_lt with hz | hp
      · rw [← hz, zero_mul, add_zero] at hl hu
        exact ⟨L, le_rfl, hLU, by rw [← hz, zero_mul, add_zero]; exact le_antisymm hl hu⟩
      · refine ⟨(v - reweighted b t r) / missing b t, (le_div_iff₀ hp).mpr ?_,
          (div_le_iff₀ hp).mpr ?_, ?_⟩
        · linarith
        · linarith
        · rw [mul_div_cancel₀ _ hp.ne']; ring
    obtain ⟨a, ha, hu, hv⟩ := ha
    exact ⟨fill b r a, fun i h ↦ ite_eq_right h, fun i h ↦ by
      rw [fill, ite_eq_left h]; exact ⟨ha, hu⟩, (value_fill ..).trans hv⟩

/-- Both second moves are observed after the first move false. The target also plays
true first. All observed rewards are zero, so every finite clipping threshold gives
zero even when the true target value is one half. -/
theorem two_step :
    let b := fun h : Bool × Bool ↦ if h.1 then (0 : ℝ) else 1/2
    let t := fun _ : Bool × Bool ↦ (1/4 : ℝ)
    let r := fun h : Bool × Bool ↦ if h.1 then (1 : ℝ) else 0
    missing b t = 1/2 ∧ value t r = 1/2 ∧
      ∀ cap : ℝ, ∑ i, b i * min cap (t i / b i) * r i = 0 := by
  intro b t r
  have hu : (univ : Finset (Bool × Bool)) =
      {(false,false), (false,true), (true,false), (true,true)} := by decide
  refine ⟨?_, ?_, ?_⟩
  · norm_num [missing, hu, b, t]
  · norm_num [value, hu, t, r]
  · intro cap
    refine sum_eq_zero fun i _ ↦ ?_
    cases i with
    | mk x y => cases x <;> simp [b, r]

end MathEconLib.Examples.OfflineSupport
