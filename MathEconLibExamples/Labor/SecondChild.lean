/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Std

/-!
# Can extra shifts cover the cost of a second child?

Hold the one-child budget fixed at current hours. Compare it with the two-child
budget after n additional identical shifts in the same accounting period.
Common income and expenses cancel. Costs are before subsidies. The one-child
award is the amount actually received at baseline. The two-child award is the
entire household benefit, lost above an inclusive gross earnings cutoff.

Amounts are integer money units. Net pay already deducts taxes and any constant
per-shift costs, including variable care. Fixed care costs do not vary with shifts.
Assume strictly positive net pay. This is a budget comparison, not a fertility
choice model. Thresholds on the unrestricted shift grid can be tested against
a feasible hours limit using feasible_iff. Related to MathEconLib issue #948.
-/

@[expose] public section

namespace MathEconLibExamples.Labor.SecondChild

/-- Inputs for one period. Gross pay determines eligibility, net pay finances care. -/
structure Budget where
  oneCost : Nat
  oneAward : Nat
  twoCost : Nat
  twoAward : Nat
  income : Nat
  cutoff : Nat
  gross : Nat
  net : Nat
  positive : 0 < net
  retained : net ≤ gross

/-- Compare the two budgets by moving costs across the inequality. -/
def affordable (b : Budget) (n : Nat) : Prop :=
  b.twoCost + b.oneAward ≤ b.oneCost + n * b.net +
    (if b.income + n * b.gross ≤ b.cutoff then b.twoAward else 0)

/-- First ineligible shift count, including zero if already over the limit. -/
def exitAt (b : Budget) :=
  if b.income ≤ b.cutoff then (b.cutoff - b.income) / b.gross + 1 else 0

/-- Exact ceiling for the number of shifts needed with a fixed award. -/
def needed (b : Budget) (award : Nat) :=
  (b.twoCost + b.oneAward - (b.oneCost + award) + b.net - 1) / b.net

/-- Break-even assuming the full award. -/
def low (b : Budget) := needed b b.twoAward

/-- Break-even with no award. -/
def high (b : Budget) := needed b 0

/-- The cliff belongs to the eligible side at equality. -/
theorem eligible_iff (b : Budget) (n : Nat) :
    b.income + n * b.gross ≤ b.cutoff ↔ n < exitAt b := by
  have hg := Nat.lt_of_lt_of_le b.positive b.retained
  unfold exitAt
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg]
    omega
  · omega

/-- The ceiling handles zero or negative incremental cost without signed rounding. -/
theorem needed_iff (b : Budget) (s n : Nat) :
    needed b s ≤ n ↔ b.twoCost + b.oneAward ≤ b.oneCost + n * b.net + s := by
  unfold needed
  rw [Nat.div_le_iff_le_mul b.positive]
  have := b.positive
  omega

/-- Removing the benefit cannot lower the required employment level. -/
theorem low_le_high (b : Budget) : low b ≤ high b := by
  have h := (needed_iff b 0 (high b)).mp (Nat.le_refl _)
  unfold low
  rw [needed_iff]
  omega

/-- Exact affordable set, potentially two disjoint intervals of shifts. -/
theorem affordable_iff (b : Budget) (n : Nat) :
    affordable b n ↔ (low b ≤ n ∧ n < exitAt b) ∨ high b ≤ n := by
  unfold affordable low high
  rw [needed_iff, needed_iff, ← eligible_iff]
  split <;> omega

/-- Least affordable count, even if a higher count loses the award. -/
def first (b : Budget) := if low b < exitAt b then low b else high b

/-- Least count from which every further shift count is affordable. -/
def stable (b : Budget) := if high b ≤ exitAt b then low b else high b

/-- A household with at most k additional shifts has a feasible option exactly here. -/
theorem feasible_iff (b : Budget) (k : Nat) :
    (∃ n, n ≤ k ∧ affordable b n) ↔ first b ≤ k := by
  have := low_le_high b
  unfold first
  constructor
  · rintro ⟨n, hn, ha⟩
    rw [affordable_iff] at ha
    split <;> omega
  · intro h
    split at h
    · exact ⟨low b, h, (affordable_iff b _).mpr (by omega)⟩
    · exact ⟨high b, h, (affordable_iff b _).mpr (by omega)⟩

/-- The first threshold itself breaks even or better. -/
theorem first_affordable (b : Budget) : affordable b (first b) := by
  rw [affordable_iff]
  unfold first
  split <;> omega

/-- A sharp guarantee for every shift count at or above k. -/
theorem stable_iff (b : Budget) (k : Nat) :
    (∀ n, k ≤ n → affordable b n) ↔ stable b ≤ k := by
  have := low_le_high b
  unfold stable
  constructor
  · intro h
    have hk := (affordable_iff b k).mp (h k (by omega))
    have he := (affordable_iff b (max k (exitAt b))).mp (h _ (by omega))
    split <;> omega
  · intro h n hn
    rw [affordable_iff]
    split at h <;> omega

/-- A loss of affordability after reaching break-even happens exactly when
the first ineligible shift lies strictly between the two fixed-award thresholds. -/
theorem reversal_iff (b : Budget) :
    (∃ i j, i < j ∧ affordable b i ∧ ¬ affordable b j) ↔
    low b < exitAt b ∧ exitAt b < high b := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [affordable_iff] at hi hj
    omega
  · intro h
    refine ⟨low b, exitAt b, h.1, ?_, ?_⟩ <;> rw [affordable_iff] <;> omega

/-- At a proposed starting count only two budget checks are necessary.
If already ineligible, the two checks coincide. -/
theorem two_checks_iff (b : Budget) (k : Nat) :
    (∀ n, k ≤ n → affordable b n) ↔ affordable b k ∧ affordable b (max k (exitAt b)) := by
  rw [stable_iff, affordable_iff, affordable_iff]
  have := low_le_high b
  unfold stable
  split <;> omega

/-- For a bounded range of possible schedules, check the lower endpoint and
the first loss of eligibility only if it occurs inside the range. -/
theorem range_iff (b : Budget) (k u : Nat) (hku : k ≤ u) :
    (∀ n, k ≤ n → n ≤ u → affordable b n) ↔
      affordable b k ∧ (k < exitAt b → exitAt b ≤ u → affordable b (exitAt b)) := by
  constructor
  · intro h
    exact ⟨h k (by omega) hku, fun hk hu => h _ (by omega) hu⟩
  · rintro ⟨hk, he⟩ n hn hu
    rw [affordable_iff] at hk ⊢
    by_cases h : k < exitAt b ∧ exitAt b ≤ u
    · have := (affordable_iff b _).mp (he h.1 h.2)
      omega
    · omega

/-- A move to more shifts reduces net resources precisely when it crosses
the cutoff and the extra net pay fails to replace the award. -/
theorem extra_shift_loss_iff (b : Budget) (i j : Nat) (h : i < j) :
    j * b.net + (if b.income + j * b.gross ≤ b.cutoff then b.twoAward else 0) <
    i * b.net + (if b.income + i * b.gross ≤ b.cutoff then b.twoAward else 0) ↔
      i < exitAt b ∧ exitAt b ≤ j ∧ (j - i) * b.net < b.twoAward := by
  have hi := eligible_iff b i
  have hj := eligible_iff b j
  have hm := Nat.mul_le_mul_right b.net (Nat.le_of_lt h)
  rw [Nat.sub_mul]
  split <;> split <;> omega

/-- Smallest net pay per shift covering the budget with n positive shifts
and a fixed transfer. Gross earnings and eligibility are held fixed. -/
def requiredPay (b : Budget) (n s : Nat) :=
  (b.twoCost + b.oneAward - (b.oneCost + s) + n - 1) / n

/-- Invert the budget in the pay dimension. -/
theorem requiredPay_iff (b : Budget) (n s : Nat) (hn : 0 < n) :
    requiredPay b n s ≤ b.net ↔ b.twoCost + b.oneAward ≤ b.oneCost + n * b.net + s := by
  unfold requiredPay
  rw [Nat.div_le_iff_le_mul hn, Nat.mul_comm b.net n]
  omega

/-- Sharp net-pay threshold for all schedules starting at positive k.
If the threshold exceeds gross pay, no admissible retention rate suffices. -/
theorem stable_pay_iff (b : Budget) (k : Nat) (hk : 0 < k) :
    stable b ≤ k ↔
      max (requiredPay b k (if k < exitAt b then b.twoAward else 0))
        (requiredPay b (max k (exitAt b)) 0) ≤ b.net := by
  rw [← stable_iff, two_checks_iff, Nat.max_le, requiredPay_iff b k _ hk,
    requiredPay_iff b _ _ (show 0 < max k (exitAt b) by omega)]
  unfold affordable
  have h : ¬ b.income + max k (exitAt b) * b.gross ≤ b.cutoff := by
    rw [eligible_iff]
    omega
  rw [ite_eq_right h]
  by_cases he : k < exitAt b
  · rw [ite_eq_left he, ite_eq_left ((eligible_iff b k).mpr he)]
  · rw [ite_eq_right he, ite_eq_right (mt (eligible_iff b k).mp he)]

/-- Minimum replacement transfer after loss of eligibility, in money units. -/
def bridge (b : Budget) (n : Nat) :=
  b.twoCost + b.oneAward - (b.oneCost + n * b.net)

/-- A post-cliff transfer schedule succeeds everywhere exactly when it
dominates the bridge pointwise. The schedule does not count as earnings. -/
theorem bridge_iff (b : Budget) (grant : Nat → Nat) :
    (∀ n, exitAt b ≤ n → b.twoCost + b.oneAward ≤ b.oneCost + n * b.net + grant n) ↔
    (∀ n, exitAt b ≤ n → bridge b n ≤ grant n) := by
  unfold bridge
  constructor <;> intro h n hn <;> specialize h n hn <;> omega

/-- Each extra shift reduces the required bridge by net pay, floored at zero. -/
theorem bridge_step (b : Budget) (n : Nat) :
    bridge b (n + 1) = bridge b n - b.net := by
  unfold bridge
  rw [Nat.succ_mul]
  omega

/-- The largest required replacement occurs at the first ineligible count.
This is also the sharp uniform spending cap per household. -/
theorem bridge_cap_iff (b : Budget) (cap : Nat) :
    (∀ n, exitAt b ≤ n → bridge b n ≤ cap) ↔ bridge b (exitAt b) ≤ cap := by
  constructor
  · exact fun h => h _ (Nat.le_refl _)
  · intro h n hn
    have := Nat.mul_le_mul_right b.net hn
    unfold bridge at *
    omega

/-- Synthetic monthly budget. Extra shifts pay 100 gross and 80 net.
The one-child household pays 300 and receives 100. Two children cost 650
before the household award of 250. -/
def sample : Budget := ⟨300, 100, 650, 250, 1000, 1300, 100, 80, by decide, by decide⟩

/-- The third shift reaches the inclusive cutoff. The next two fail the budget test.
At three shifts, net pay of 113 would be needed for a lasting guarantee,
exceeding gross pay. -/
theorem sample_thresholds :
    first sample = 3 ∧ exitAt sample = 4 ∧ stable sample = 6 ∧
    requiredPay sample 3 250 = 67 ∧ requiredPay sample 4 0 = 113 ∧
    bridge sample 4 = 130 ∧ bridge sample 5 = 50 ∧ bridge sample 6 = 0 := by
  decide +kernel

/-- Complete classification, including arbitrarily many shifts. -/
theorem sample_affordable (n : Nat) : affordable sample n ↔ n = 3 ∨ 6 ≤ n := by
  rw [affordable_iff]
  change (3 ≤ n ∧ n < 4 ∨ 6 ≤ n) ↔ _
  omega

end MathEconLibExamples.Labor.SecondChild
