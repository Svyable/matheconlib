/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.SignalProfit
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The price of contracting on a noisy binary performance measure

A firm can pay a fee to make a pass/fail measure contractible. The production law and
gross returns are unchanged. Without monitoring only a flat wage is feasible. Effort
costs `c > 0` in utility units and raises the pass probability from `q` to `p`.
The worker has square-root utility, outside option zero and limited liability.

A positive fee can be recovered under every effort tie breaking exactly when the bonus
cap exceeds the critical bonus and incremental revenue covers the fee and the limiting
expected wage bill strictly. At the critical bonus shirking is also optimal.
All guarantees are conditional on acceptance.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.ContractTheory.HiddenAction.BinaryMonitoring

/-- Only the high effort costs utility. -/
noncomputable def cost (c : ℝ) (a : Bool) : ℝ := if a then c else 0

private theorem expect_bool (D : FinDist Bool) (f : Bool → ℝ) :
    D.expect f = D.pmf true * f true + (1 - D.pmf true) * f false := by
  have h := D.sum_one
  rw [Fintype.sum_bool] at h
  have he : D.pmf false = 1 - D.pmf true := by linarith
  simp only [FinDist.expect_eq_sum, Fintype.sum_bool, smul_eq_mul]
  linear_combination f false * he

variable {P : Bool → FinDist Bool} {p q c : ℝ}

/-- The incentive gain is the change in pass probability times the utility spread,
less the cost of effort. -/
theorem utility_gap (hp : (P true).pmf true = p) (hq : (P false).pmf true = q)
    (w : Bool → ℝ) (c : ℝ) :
    agentUtility P Real.sqrt (cost c) w true - agentUtility P Real.sqrt (cost c) w false =
      (p - q) * (Real.sqrt (w true) - Real.sqrt (w false)) - c := by
  simp only [agentUtility, expect_bool, Function.comp_apply, hp, hq, cost, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- The best flat wage guarantee is low-effort revenue, attained by paying zero. -/
theorem flat_iff (P : Bool → FinDist Bool) (r : Bool → ℝ) (hc : 0 < c) (g : ℝ) :
    (∃ b : ℝ, 0 ≤ b ∧ GuaranteesProfit P Real.sqrt (cost c) 0 r (fun _ ↦ b) g) ↔
      g ≤ (P false).expect r := by
  have gap (b : ℝ) : agentUtility P Real.sqrt (cost c) (fun _ ↦ b) true <
      agentUtility P Real.sqrt (cost c) (fun _ ↦ b) false := by
    apply sub_neg.mp
    rw [utility_gap (P := P) rfl rfl, sub_self, mul_zero, zero_sub]
    exact neg_lt_zero.mpr hc
  have low (b : ℝ) : EffortIC P Real.sqrt (cost c) (fun _ ↦ b) false := by
    rw [effortIC_iff]
    intro a
    cases a
    · exact le_rfl
    · exact (gap b).le
  constructor
  · rintro ⟨b, hb, h⟩
    have hg := h.2 false (low b)
    rw [principalPayoff, FinDist.expect_sub, FinDist.expect_const] at hg
    exact hg.trans (sub_le_self _ hb)
  · intro hg
    refine ⟨0, le_rfl, ⟨false, low 0, ?_⟩, ?_⟩
    · simp [Participates, agentUtility, cost, Function.comp_def, FinDist.expect_const]
    · intro a ha
      cases a
      · simpa [principalPayoff] using hg
      · exact ((gap 0).not_ge ((effortIC_iff.mp ha) false)).elim

/-- A positive monitoring fee is recoverable exactly below the fee cutoff and above
the bonus cutoff. The reverse direction constructs a pass-only bonus. -/
theorem recoverable_iff (hp : (P true).pmf true = p) (hq : (P false).pmf true = q)
    (hinf : q < p) (hc : 0 < c) (r : Bool → ℝ) (B : ℝ) {fee : ℝ} (hf : 0 < fee) :
    (∃ w : Bool → ℝ, LimitedLiability w ∧ TransferCap B w ∧
      GuaranteesProfit P Real.sqrt (cost c) 0 r w ((P false).expect r + fee)) ↔
    (c / (p - q)) ^ 2 < B ∧
      fee < (P true).expect r - (P false).expect r - p * (c / (p - q)) ^ 2 := by
  have hd := sub_pos.mpr hinf
  have hp0 : 0 < p := (((P false).nonneg true).trans hq.le).trans_lt hinf
  have hd0 := div_pos hc hd
  constructor
  · rintro ⟨w, hw, hB, hg⟩
    have hstrict : agentUtility P Real.sqrt (cost c) w false <
        agentUtility P Real.sqrt (cost c) w true := by
      apply lt_of_not_ge
      intro h
      have hl : EffortIC P Real.sqrt (cost c) w false := by
        rw [effortIC_iff]
        intro a
        cases a
        · exact le_rfl
        · exact h
      have bad := hg.2 false hl
      rw [principalPayoff, FinDist.expect_sub] at bad
      linarith only [bad, hf, (P false).expect_nonneg w hw]
    have hg' := sub_pos.mpr hstrict
    rw [utility_gap hp hq, sub_pos, mul_comm] at hg'
    have hs : c / (p - q) < Real.sqrt (w true) :=
      ((div_lt_iff₀ hd).mpr hg').trans_le (sub_le_self _ (Real.sqrt_nonneg _))
    have hb : (c / (p - q)) ^ 2 < w true := by
      nlinarith only [Real.sq_sqrt (hw true), mul_pos (sub_pos.mpr hs)
        (add_pos (hd0.trans hs) hd0)]
    have hh : EffortIC P Real.sqrt (cost c) w true := by
      rw [effortIC_iff]
      intro a
      cases a
      · exact hstrict.le
      · exact le_rfl
    have budget := hg.2 true hh
    rw [principalPayoff, FinDist.expect_sub, expect_bool (P true) w, hp] at budget
    refine ⟨hb.trans_le (hB true), ?_⟩
    have hp1 : p ≤ 1 := hp.ge.trans ((P true).pmf_le_one true)
    linarith only [budget, mul_lt_mul_of_pos_left hb hp0,
      mul_nonneg (sub_nonneg.mpr hp1) (hw false)]
  · rintro ⟨hB, hf'⟩
    let b := min B (((P true).expect r - (P false).expect r - fee) / p)
    have hb : (c / (p - q)) ^ 2 < b := by
      refine lt_min hB ((lt_div_iff₀ hp0).mpr ?_)
      linarith only [hf']
    have hb0 := (sq_nonneg _).trans hb.le
    have hbB : b ≤ B := min_le_left _ _
    have budget : b * p ≤ (P true).expect r - (P false).expect r - fee :=
      (le_div_iff₀ hp0).mp (min_le_right _ _)
    let w : Bool → ℝ := fun y ↦ if y then b else 0
    have hs : c / (p - q) < Real.sqrt b := by
      apply lt_of_not_ge
      intro h
      nlinarith only [hb, Real.sq_sqrt hb0, mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg hd0.le (Real.sqrt_nonneg b))]
    have hstrict : agentUtility P Real.sqrt (cost c) w false <
        agentUtility P Real.sqrt (cost c) w true := by
      apply sub_pos.mp
      rw [utility_gap hp hq]
      have hi := (div_lt_iff₀ hd).mp hs
      simp only [w, ite_true, Bool.false_eq_true, ite_false, Real.sqrt_zero, sub_zero]
      linarith only [hi]
    have hh : EffortIC P Real.sqrt (cost c) w true := by
      rw [effortIC_iff]
      intro a
      cases a
      · exact hstrict.le
      · exact le_rfl
    refine ⟨w, ?_, ?_, ⟨true, hh, ?_⟩, ?_⟩
    · intro a
      cases a
      · exact le_rfl
      · exact hb0
    · intro a
      cases a
      · exact hb0.trans hbB
      · exact hbB
    · refine le_trans ?_ hstrict.le
      rw [agentUtility, show cost c false = 0 from rfl, sub_zero]
      exact (P false).expect_nonneg _ (fun _ ↦ Real.sqrt_nonneg _)
    · intro a ha
      cases a
      · exact (hstrict.not_ge ((effortIC_iff.mp ha) true)).elim
      · rw [principalPayoff, FinDist.expect_sub, expect_bool (P true) w, hp,
          show w true = b from rfl, show w false = 0 from rfl, mul_zero, add_zero]
        linarith only [budget]

/-- At the limiting bonus, the wage bill covers the certain participation wage,
the risk premium and the monetary rent induced by false positives. -/
theorem wage_bill_split (hpq : q < p) (c : ℝ) :
    p * (c / (p - q)) ^ 2 = c ^ 2 + p * (1 - p) * (c / (p - q)) ^ 2 +
      q * (2 * p - q) * (c / (p - q)) ^ 2 := by
  have h := div_mul_cancel₀ c (sub_pos.mpr hpq).ne'
  linear_combination (c + c / (p - q) * (p - q)) * h

end MathEconLib.ContractTheory.HiddenAction.BinaryMonitoring
