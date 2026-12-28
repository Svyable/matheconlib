/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.Hotelling
public import MathEconLib.Competition.BilateralBargaining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cost of retiming extraction between date-specific rights holders

The native extraction model has two dates, a divisible stock, and no rate
limits. Retiming a nonnegative amount δ from the early date to the late date
preserves actual stock feasibility. The two rights holders receive the
discounted operating receipts at their respective dates. The late holder
pays a fixed retiming fee, and compensates the early holder with a lossy
transfer; the reverse direction is also permitted.

The exact participation threshold is stricter than the frictionless
Hotelling timing condition. This is a price-taking two-date model, with
known prices and no claim about equilibrium resource prices or private
information.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Extraction.Retiming

open MathEconLib MathEconLib.Preferences
open MathEconLib.Competition.BilateralBargaining

/-- Move δ units from the early date to the late date. -/
def move (q : Bool → ℝ) (δ : ℝ) : Bool → ℝ :=
  fun t => if t then q t + δ else q t - δ

theorem move_feasible {stock δ : ℝ} {q : Bool → ℝ}
    (hq : q ∈ feasible stock) (hδ : 0 ≤ δ) (hδq : δ ≤ q false) :
    move q δ ∈ feasible stock := by
  refine ⟨?_, ?_⟩
  · intro t
    cases t
    · exact sub_nonneg.mpr hδq
    · exact add_nonneg (hq.1 true) hδ
  · have he : (∑ t, move q δ t) = ∑ t, q t := by
      simp [move]
    rw [he]
    exact hq.2

/-- Exact native profit gain of moving a feasible amount between the dates. -/
theorem profit_move (m q : Bool → ℝ) (δ : ℝ) :
    profit m (move q δ) - profit m q = δ * (m true - m false) := by
  simp [profit, move]
  ring

/-- Operating margin at the specified date; the other date belongs to the other owner. -/
def ownedMargin (t : Bool) (m : Bool → ℝ) : Bool → ℝ :=
  fun j => if j = t then m j else 0

/-- Early rights holder's gross gain from retiming. -/
def earlyGain (m q : Bool → ℝ) (δ : ℝ) : ℝ :=
  profit (ownedMargin false m) (move q δ) - profit (ownedMargin false m) q

/-- Late rights holder's gross gain net of the fixed fee. -/
def lateGain (m q : Bool → ℝ) (δ fee : ℝ) : ℝ :=
  profit (ownedMargin true m) (move q δ) - profit (ownedMargin true m) q - fee

theorem earlyGain_eq (m q : Bool → ℝ) (δ : ℝ) :
    earlyGain m q δ = -(δ * m false) := by
  rw [earlyGain, profit_move]
  simp [ownedMargin]

theorem lateGain_eq (m q : Bool → ℝ) (δ fee : ℝ) :
    lateGain m q δ fee = δ * m true - fee := by
  rw [lateGain, profit_move]
  simp [ownedMargin]

/-- Frictionless total gain equals the actual native profit increment minus the fee. -/
theorem gains_eq (m q : Bool → ℝ) (δ fee : ℝ) :
    lateGain m q δ fee + earlyGain m q δ =
      profit m (move q δ) - profit m q - fee := by
  rw [earlyGain_eq, lateGain_eq, profit_move]
  ring

/-- Sharp fee threshold for weak voluntary retiming. With nonnegative early receipts,
reverse payment cannot improve the compensation bound. -/
theorem retime_implementable_iff (m q : Bool → ℝ) (δ fee η ξ : ℝ)
    (hδ : 0 ≤ δ) (h0 : 0 ≤ m false) (hη : 0 < η) (hξ : 0 ≤ ξ) :
    Implementable η ξ (lateGain m q δ fee) (earlyGain m q δ) ↔
      fee ≤ δ * (m true - m false / η) := by
  rw [earlyGain_eq, lateGain_eq, implementable_iff hη.le hξ]
  have hl : 0 ≤ δ * m false := mul_nonneg hδ h0
  have transfer : (δ * m false) / η = δ * (m false / η) := by ring
  constructor
  · intro H
    have hh : δ * m false ≤ η * (δ * m true - fee) := by
      rcases H with ⟨_, h⟩ | ⟨he, h⟩
      · linarith
      · have hz : δ * m false = 0 := by linarith
        rw [hz, neg_zero, mul_zero, add_zero] at h
        rw [hz]
        exact mul_nonneg hη.le h
    have hh' := (div_le_iff₀ hη).mpr (show δ * m false ≤ (δ * m true - fee) * η by
      simpa only [mul_comm η] using hh)
    rw [transfer] at hh'
    linarith [mul_sub δ (m true) (m false / η)]
  · intro h
    have hh' : (δ * m false) / η ≤ δ * m true - fee := by
      rw [transfer]
      linarith [mul_sub δ (m true) (m false / η)]
    have hx := (div_nonneg hl hη.le).trans hh'
    have hh := (div_le_iff₀ hη).mp hh'
    exact Or.inl ⟨hx, by linarith only [hh, mul_comm (δ * m true - fee) η]⟩

/-- Strictly beneficial bargaining is possible exactly below the same fee threshold. -/
theorem retime_strict_iff (m q : Bool → ℝ) (δ fee η ξ : ℝ)
    (hδ : 0 ≤ δ) (h0 : 0 ≤ m false) (hη : 0 < η) :
    StrictlyImplementable η ξ (lateGain m q δ fee) (earlyGain m q δ) ↔
      fee < δ * (m true - m false / η) := by
  rw [earlyGain_eq, lateGain_eq]
  have hl : 0 ≤ δ * m false := mul_nonneg hδ h0
  have transfer : (δ * m false) / η = δ * (m false / η) := by ring
  constructor
  · intro H
    rcases H with H | ⟨t, ht, hy, _⟩
    · have hh := (left_strict_iff hη.le).mp H
      have he : δ * m false < (δ * m true - fee) * η := by
        linarith only [hh.2, mul_comm (δ * m true - fee) η]
      have hh' := (div_lt_iff₀ hη).mpr he
      rw [transfer] at hh'
      linarith [mul_sub δ (m true) (m false / η)]
    · linarith
  · intro h
    have hh' : (δ * m false) / η < δ * m true - fee := by
      rw [transfer]
      linarith [mul_sub δ (m true) (m false / η)]
    have hx := (div_nonneg hl hη.le).trans_lt hh'
    have hh := (div_lt_iff₀ hη).mp hh'
    exact Or.inl ((left_strict_iff hη.le).mpr
      ⟨hx, by linarith only [hh, mul_comm (δ * m true - fee) η]⟩)

/-- At a native optimum with positive early output and nonnegative early margin,
no positive fee can make retiming individually rational with lossy delivery. -/
theorem optimal_early_blocks_fee {a n q : Bool → ℝ} {stock δ fee η ξ : ℝ}
    (ha : ∀ t, 0 < a t)
    (hopt : q ∈ Choice.maximizers (Preference.ofUtility (profit (discounted a n)))
      (feasible stock)) (hi : 0 < q false)
    (hδ : 0 ≤ δ) (h0 : 0 ≤ discounted a n false)
    (hf : 0 < fee) (hη : 0 < η) (hη1 : η ≤ 1) (hξ : 0 ≤ ξ) :
    ¬ Implementable η ξ (lateGain (discounted a n) q δ fee)
      (earlyGain (discounted a n) q δ) := by
  have htime : discounted a n true ≤ discounted a n false :=
    (div_le_div_iff₀ (ha true) (ha false)).mpr (active_le ha hopt hi true)
  have he : discounted a n false ≤ discounted a n false / η :=
    (le_div_iff₀ hη).mpr (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hη1)])
  have hm : 0 ≤ discounted a n false / η - discounted a n true :=
    sub_nonneg.mpr (htime.trans he)
  intro h
  have hh := (retime_implementable_iff _ _ _ _ _ _ hδ h0 hη hξ).mp h
  nlinarith [mul_nonneg hδ hm]

/-- The actual native two-date case with net receipts 10 and 12, and 10% return. -/
def caseMargin : Bool → ℝ :=
  discounted (fun t => if t then 11/10 else 1) (fun t => if t then 12 else 10)

/-- One unit scheduled at each date initially. -/
def casePlan : Bool → ℝ := fun _ => 1

/-- Positive discounted profit gain does not imply voluntary retiming.
A delivery rate 9/10 fails, while 11/12 is the exact weak boundary. -/
theorem friction_boundary :
    move casePlan 1 ∈ feasible 2 ∧
    profit caseMargin (move casePlan 1) - profit caseMargin casePlan = 10/11 ∧
    ¬ Implementable (9/10) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) ∧
    Implementable (11/12) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) ∧
    ¬ StrictlyImplementable (11/12) 1 (lateGain caseMargin casePlan 1 0)
      (earlyGain caseMargin casePlan 1) := by
  refine ⟨move_feasible (by norm_num [casePlan, feasible]) (by norm_num)
    (by norm_num [casePlan]), ?_, ?_, ?_, ?_⟩
  · rw [profit_move]
    norm_num [caseMargin, discounted]
  · rw [retime_implementable_iff _ _ _ _ _ _ (by norm_num)
      (by norm_num [caseMargin, discounted]) (by norm_num) (by norm_num)]
    norm_num [caseMargin, discounted]
  · rw [retime_implementable_iff _ _ _ _ _ _ (by norm_num)
      (by norm_num [caseMargin, discounted]) (by norm_num) (by norm_num)]
    norm_num [caseMargin, discounted]
  · rw [retime_strict_iff _ _ _ _ _ _ (by norm_num)
      (by norm_num [caseMargin, discounted]) (by norm_num)]
    norm_num [caseMargin, discounted]

end MathEconLibExamples.Extraction.Retiming
