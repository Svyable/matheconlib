/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.InterbankClearing
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Minimum outside cash for two-asset interbank clearing

Each bank can exchange residual balances in either direction at a common retention
rate in [0,1]. Cash injections cost one per unit in either asset. Transfers and
settlement are simultaneous, with no intraday funding constraint. The payment
network may route between assets. Strict row leakage ensures unique clearing.
Face amounts are strictly positive so full repayment certifies funding in each account.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

/-- Four supporting prices for the minimum outside funding of signed gaps x and y. -/
def exchangeCost (r x y : ℝ) : ℝ :=
  max 0 (max (x + y) (max (x + r * y) (r * x + y)))

/-- No feasible exchange plan beats the four-price bound. -/
theorem exchange_lower {r x y a b u v : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ≤ a - u + r * v) (hy : y ≤ b - v + r * u) :
    exchangeCost r x y ≤ a + b := by
  have h := sub_nonneg.mpr hr.2
  have hs : 0 ≤ 1 - r * r := by nlinarith [hr.1, hr.2]
  simp only [exchangeCost, max_le_iff]
  refine ⟨add_nonneg ha hb, ?_, ?_, ?_⟩
  · linarith [mul_nonneg h hu, mul_nonneg h hv]
  · linarith [mul_le_mul_of_nonneg_left hy hr.1, mul_nonneg hs hu, mul_nonneg h hb]
  · linarith [mul_le_mul_of_nonneg_left hx hr.1, mul_nonneg hs hv, mul_nonneg h ha]

/-- Send spare balances and inject only residual shortages. -/
theorem exchange_attain (r x y : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b u v : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧
      x ≤ a - u + r * v ∧ y ≤ b - v + r * u ∧ a + b ≤ exchangeCost r x y := by
  unfold exchangeCost
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact ⟨x, y, 0, 0, hx, hy, le_rfl, le_rfl, by simp, by simp, by grind⟩
  · refine ⟨max 0 (x + r * y), 0, 0, -y, le_max_left _ _, le_rfl, le_rfl,
      neg_nonneg.mpr hy, ?_, by simp, ?_⟩
    · linarith [le_max_right (0 : ℝ) (x + r * y)]
    · grind
  · refine ⟨0, max 0 (r * x + y), -x, 0, le_rfl, le_max_left _ _, neg_nonneg.mpr hx,
      le_rfl, by simp, ?_, ?_⟩
    · linarith [le_max_right (0 : ℝ) (r * x + y)]
    · grind
  · exact ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, by simpa using hx, by simpa using hy, by grind⟩

variable {B : Type*} [Fintype B]

/-- The two external injections and the two directed swaps are chosen before clearing. -/
def funded (cash : B × Bool → ℝ) (r : ℝ) (a b u v : B → ℝ) (i : B × Bool) : ℝ :=
  cash i + if i.2 then b i.1 - v i.1 + r * u i.1 else a i.1 - u i.1 + r * v i.1

/-- Exact least budget ensuring full payment as the unique clearing outcome. -/
theorem least_exchange_budget (k : B × Bool → B × Bool → ℝ) (face cash : B × Bool → ℝ)
    (hk : ∀ j i, 0 ≤ k j i) (ho : ∀ j, ∑ i, k j i < 1)
    (hf : ∀ i, 0 < face i) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let gap := fun i => face i - (cash i + receipts k face i)
    IsLeast {cost : ℝ | ∃ a b u v : B → ℝ,
      (∀ j, 0 ≤ a j ∧ 0 ≤ b j ∧ 0 ≤ u j ∧ 0 ≤ v j) ∧
      (∑ j, (a j + b j)) ≤ cost ∧
      ∀ p, clears k face (funded cash r a b u v) 0 p ↔ p = face}
      (∑ j, exchangeCost r (gap (j, false)) (gap (j, true))) := by
  intro gap
  have full (c : B × Bool → ℝ) :
      (∀ p, clears k face c 0 p ↔ p = face) ↔ ∀ i, face i ≤ c i + receipts k face i := by
    constructor
    · intro h i
      have e := congrFun ((h face).mpr rfl).2 i
      simp only [step, Pi.zero_apply] at e
      have := hf i
      grind
    · intro h
      have fixed : clears k face c 0 face := by
        refine ⟨fun i => ⟨(hf i).le, le_rfl⟩, ?_⟩
        funext i
        exact min_eq_left ((h i).trans (le_max_right _ _))
      exact fun p => ⟨fun hp => unique k face c 0 hk ho hp fixed, by rintro rfl; exact fixed⟩
  constructor
  · choose a b u v h using fun j => exchange_attain r (gap (j, false)) (gap (j, true)) hr
    refine ⟨a, b, u, v, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, (h j).2.2.2.1⟩,
      Finset.sum_le_sum (fun j _ => (h j).2.2.2.2.2.2), (full _).mpr ?_⟩
    rintro ⟨j, z⟩
    obtain ⟨hx, hy, _⟩ := (h j).2.2.2.2
    dsimp [gap] at hx hy
    cases z <;> simp [funded] <;> linarith
  · rintro cost ⟨a, b, u, v, hab, hc, hp⟩
    apply le_trans _ hc
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨ha, hb, hu, hv⟩ := hab j
    have hx := (full _).mp hp (j, false)
    have hy := (full _).mp hp (j, true)
    simp [funded] at hx hy
    apply exchange_lower hr ha hb hu hv <;> dsimp [gap] <;> linarith

end MathEconLib.Examples.Choice.InterbankClearing
