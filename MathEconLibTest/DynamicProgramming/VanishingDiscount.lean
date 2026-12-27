/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.VanishingDiscount
public import MathEconLibExamples.DynamicProgramming.IndustrialDispatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vanishing-discount witnesses and boundary checks

A two-state Markov reward attains the bias-span bound. A tied average-reward
action with margin zero is never discounted-optimal below discount one. The
gain bound is checked at `κ = 0` and `β = 0`, and the industrial dispatch rule
is the economic consumer of the stability threshold.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.DynamicProgramming.StochasticBellman.IndustrialDispatch
open NNReal Filter
open scoped Topology

namespace MathEconLib.Tests.DynamicProgramming.VanishingDiscount

/-! ### Two-state chain attaining the bias-span bound -/

/-- Persistence probability `(1 + κ) / 2`. -/
def persist (κ : ℝ) : ℝ := (1 + κ) / 2

theorem persist_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ persist κ := by
  unfold persist
  linarith

theorem persist_le_one {κ : ℝ} (hκ1 : κ ≤ 1) : persist κ ≤ 1 := by
  unfold persist
  linarith

/-- Uncontrolled two-state reward. `true` pays `1` and persists with probability
`(1 + κ) / 2`; `false` pays `0` and persists with the same probability. -/
def chain (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : Model Bool Unit where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun s _ => if s then 1 else 0
  row := fun s _ =>
    coin (if s then persist κ else 1 - persist κ)
      (by
        cases s
        · exact sub_nonneg.mpr (persist_le_one hκ1)
        · exact persist_nonneg hκ)
      (by
        cases s
        · exact sub_le_self 1 (persist_nonneg hκ)
        · exact persist_le_one hκ1)

theorem chain_tv {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    tv ((chain κ hκ hκ1).row true ()) ((chain κ hκ hκ1).row false ()) = κ := by
  change tv (coin (persist κ) (persist_nonneg hκ) (persist_le_one hκ1))
      (coin (1 - persist κ) (sub_nonneg.mpr (persist_le_one hκ1))
        (sub_le_self 1 (persist_nonneg hκ))) = κ
  rw [tv_coin]
  have hdiff : persist κ - (1 - persist κ) = κ := by
    unfold persist
    ring
  rw [hdiff, abs_of_nonneg hκ]

theorem chain_mixes {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    RowBound (chain κ hκ hκ1) κ := by
  intro i j hij a _ b _
  have hsymm : tv ((chain κ hκ hκ1).row false ()) ((chain κ hκ hκ1).row true ()) = κ := by
    simpa [tv, abs_sub_comm] using chain_tv hκ hκ1
  cases i <;> cases j
  · exact (hij rfl).elim
  · simp [hsymm]
  · simp [chain_tv hκ hκ1]
  · exact (hij rfl).elim

/-- Bias normalized to zero on the low state. -/
def chainBias (κ : ℝ) : Bool → ℝ := fun s => if s then 1 / (1 - κ) else 0

theorem chain_score (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (β : ℝ≥0) (v : Bool → ℝ)
    (s : Bool) :
    score (chain κ hκ hκ1) β v s () =
      (if s then 1 else 0) +
        (β : ℝ) *
          ((if s then persist κ else 1 - persist κ) * v true +
            (if s then 1 - persist κ else persist κ) * v false) := by
  cases s <;> simp [score, chain, FinDist.expect_eq_sum, coin, persist, FinDist.pmf]

theorem chain_solution {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (s : Bool) :
    bellman (chain κ hκ hκ1.le) 1 (chainBias κ) s = chainBias κ s + 1 / 2 := by
  obtain ⟨a, _, ha⟩ := attained (chain κ hκ hκ1.le) 1 (chainBias κ) s
  rw [ha, chain_score]
  have hden : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.ne'
  cases s <;> simp [chainBias, persist] <;> field_simp [hden] <;> ring

theorem chain_span {κ : ℝ} (hκ1 : κ < 1) (i j : Bool) :
    chainBias κ i - chainBias κ j ≤ 1 / (1 - κ) := by
  have hpos : 0 < 1 - κ := sub_pos.mpr hκ1
  cases i <;> cases j <;> simp [chainBias] <;> field_simp [hpos.ne'] <;> linarith

/-- Discounted value table of the two-state chain. -/
def chainValue (κ : ℝ) (β : ℝ) : Bool → ℝ := fun s =>
  let gap := 1 / (1 - β * κ)
  let low := β * ((1 - κ) / 2) * gap / (1 - β)
  if s then low + gap else low

theorem chain_fixed {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (β : ℝ≥0) (hβ : β < 1)
    (s : Bool) :
    bellman (chain κ hκ hκ1.le) β (chainValue κ β) s = chainValue κ β s := by
  obtain ⟨a, _, ha⟩ := attained (chain κ hκ hκ1.le) β (chainValue κ β) s
  rw [ha, chain_score]
  have hβ1 : (β : ℝ) < 1 := hβ
  have hdenκ : 1 - (β : ℝ) * κ ≠ 0 := by
    have : (β : ℝ) * κ < 1 :=
      (mul_le_of_le_one_left hκ hβ1.le).trans_lt hκ1
    exact sub_ne_zero.mpr this.ne'
  have hdenβ : 1 - (β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  cases s <;> simp [chainValue, persist] <;> field_simp [hdenκ, hdenβ] <;> ring

theorem chain_value {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (β : ℝ≥0) (hβ : β < 1) :
    valueFunction (chain κ hκ hκ1.le) β hβ = chainValue κ β := by
  have hw : bellman (chain κ hκ hκ1.le) β (chainValue κ β) = chainValue κ β :=
    funext (chain_fixed hκ hκ1 β hβ)
  exact ((contracts (chain κ hκ hκ1.le) β hβ).fixedPoint_unique hw).symm

/-- The bias-span bound is attained by the two-state chain. -/
theorem chain_bias_span_sharp {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (β : ℝ≥0) (hβ : β < 1) :
    (chainBias κ true - (β : ℝ) * valueFunction (chain κ hκ hκ1.le) β hβ true) -
        (chainBias κ false - (β : ℝ) * valueFunction (chain κ hκ hκ1.le) β hβ false) =
      (1 - (β : ℝ)) * (1 / (1 - κ)) / (1 - (β : ℝ) * κ) := by
  have hβ1 : (β : ℝ) < 1 := hβ
  have hdenκ : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.ne'
  have hdenβκ : 1 - (β : ℝ) * κ ≠ 0 := by
    have : (β : ℝ) * κ < 1 :=
      (mul_le_of_le_one_left hκ hβ1.le).trans_lt hκ1
    exact sub_ne_zero.mpr this.ne'
  have hdenβ : 1 - (β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [chain_value hκ hκ1 β hβ]
  simp [chainBias, chainValue]
  field_simp [hdenκ, hdenβκ, hdenβ]
  ring_nf
  field_simp [hdenκ, hdenβκ, hdenβ]
  ring

theorem chain_bias_span_bound {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (β : ℝ≥0) (hβ : β < 1) (hc : (β : ℝ) * κ < 1) :
    (chainBias κ true - (β : ℝ) * valueFunction (chain κ hκ hκ1.le) β hβ true) -
        (chainBias κ false - (β : ℝ) * valueFunction (chain κ hκ hκ1.le) β hβ false) ≤
      (1 - (β : ℝ)) * (1 / (1 - κ)) / (1 - (β : ℝ) * κ) :=
  discounted_bias_span (chain κ hκ hκ1.le) hκ (chain_mixes hκ hκ1.le) β hβ hc
    (chainBias κ) (1 / 2) (1 / (1 - κ)) (chain_solution hκ hκ1) (chain_span hκ1)
    true false

/-! ### Boundary regimes `κ = 0` and `β = 0` -/

theorem kappa_zero_gain (β : ℝ≥0) (hβ : β < 1) (s : Bool) :
    |(1 - (β : ℝ)) * valueFunction (chain 0 (by norm_num) (by norm_num)) β hβ s - 1 / 2| ≤
      (1 - (β : ℝ)) * 1 := by
  have h := discounted_gain_approx_span (chain 0 (by norm_num) (by norm_num)) β hβ
    (chainBias 0) (1 / 2) 1 (chain_solution (by norm_num) (by norm_num))
    (fun i j => by simpa using chain_span (κ := 0) (by norm_num) i j) s
  simpa using h

theorem beta_zero_gain (s : Bool) :
    |valueFunction (chain (1 / 2) (by norm_num) (by norm_num)) 0 (by norm_num) s - 1 / 2| ≤
      1 / (1 - 1 / 2) := by
  have h := discounted_gain_approx_span (chain (1 / 2) (by norm_num) (by norm_num))
    0 (by norm_num) (chainBias (1 / 2)) (1 / 2) (1 / (1 - 1 / 2))
    (chain_solution (by norm_num) (by norm_num))
    (chain_span (by norm_num)) s
  simpa using h

theorem beta_zero_bias_span :
    chainBias (1 / 2) true - chainBias (1 / 2) false = 1 / (1 - 1 / 2) := by
  norm_num [chainBias]

theorem gain_tendsto_boundary (s : Bool) :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then
          (1 - (β : ℝ)) *
            valueFunction (chain (1 / 2) (by norm_num) (by norm_num)) β hβ s
        else 1 / 2)
      (𝓝[<] 1) (𝓝 (1 / 2)) :=
  discounted_gain_tendsto (chain (1 / 2) (by norm_num) (by norm_num))
    (chainBias (1 / 2)) (1 / 2) (1 / (1 - 1 / 2))
    (chain_solution (by norm_num) (by norm_num)) (chain_span (by norm_num)) s

theorem bias_tendsto_boundary :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then
          valueFunction (chain (1 / 2) (by norm_num) (by norm_num)) β hβ true -
            valueFunction (chain (1 / 2) (by norm_num) (by norm_num)) β hβ false
        else chainBias (1 / 2) true - chainBias (1 / 2) false)
      (𝓝[<] 1) (𝓝 (chainBias (1 / 2) true - chainBias (1 / 2) false)) :=
  discounted_bias_tendsto (chain (1 / 2) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (chain_mixes (by norm_num) (by norm_num))
    (chainBias (1 / 2)) (1 / 2) (1 / (1 - 1 / 2))
    (chain_solution (by norm_num) (by norm_num)) (chain_span (by norm_num)) true false

/-! ### Tied actions: a zero margin does not select a stable action -/

/-- `true` is the stay action and `false` is the leave action. States: `0` start,
`1` high, `2` low. -/
def tied : Model (Fin 3) Bool where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun s a =>
    if s = 0 then (if a then 1 else 3) else if s = 1 then 2 else 0
  row := fun s a =>
    if s = 0 then (if a then FinDist.pure 0 else FinDist.pure 1)
    else if s = 1 then FinDist.pure 2 else FinDist.pure 1

def tiedBias : Fin 3 → ℝ := fun s => if s = 0 then 3 else if s = 1 then 1 else 0

theorem tied_score (β : ℝ≥0) (v : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    score tied β v s a =
      tied.reward s a + (β : ℝ) * (tied.row s a).expect v :=
  rfl

theorem tied_score_unit (s : Fin 3) (a : Bool) :
    score tied 1 tiedBias s a = tiedBias s + 1 := by
  fin_cases s <;> cases a <;>
    simp [score, tied, tiedBias, FinDist.expect_pure] <;> norm_num

theorem tied_solution (s : Fin 3) : bellman tied 1 tiedBias s = tiedBias s + 1 := by
  obtain ⟨a, _, ha⟩ := attained tied 1 tiedBias s
  rw [ha, tied_score_unit]

theorem tied_gap_zero :
    gap tied 1 tiedBias 0 true false = 0 := by
  simp [gap, score, tied, tiedBias, FinDist.expect_pure]
  norm_num

def tiedValue (β : ℝ) : Fin 3 → ℝ := fun s =>
  if s = 0 then 3 + 2 * β / (1 - β ^ 2)
  else if s = 1 then 2 / (1 - β ^ 2)
  else 2 * β / (1 - β ^ 2)

theorem tied_leave_score (β : ℝ≥0) (hβ : β < 1) :
    score tied β (tiedValue β) 0 false = tiedValue β 0 := by
  have hsq : 1 - (β : ℝ) ^ 2 ≠ 0 := by
    have : (β : ℝ) ^ 2 < 1 := by nlinarith [NNReal.coe_nonneg β, (show (β : ℝ) < 1 from hβ)]
    exact sub_ne_zero.mpr this.ne'
  simp [score, tied, tiedValue, FinDist.expect_pure]
  field_simp [hsq]

theorem tied_stay_le_leave (β : ℝ≥0) (hβ : β < 1) :
    score tied β (tiedValue β) 0 true ≤ score tied β (tiedValue β) 0 false := by
  have hβ1 : (β : ℝ) < 1 := hβ
  have hineq :
      1 + (β : ℝ) * (3 + 2 * (β : ℝ) / (1 - (β : ℝ) ^ 2)) <
        3 + (β : ℝ) * (2 / (1 - (β : ℝ) ^ 2)) := by
    have hsq : 0 < 1 - (β : ℝ) ^ 2 := by nlinarith [NNReal.coe_nonneg β]
    field_simp [hsq.ne']
    nlinarith [sq_nonneg (1 - (β : ℝ)), NNReal.coe_nonneg β, hβ1]
  have hstay :
      score tied β (tiedValue β) 0 true = 1 + (β : ℝ) * tiedValue β 0 := by
    simp [score, tied, FinDist.expect_pure]
  have hleave :
      score tied β (tiedValue β) 0 false = 3 + (β : ℝ) * tiedValue β 1 := by
    simp [score, tied, FinDist.expect_pure]
  rw [hstay, hleave]
  simpa [tiedValue] using hineq.le

theorem tied_cycle_score (β : ℝ≥0) (hβ : β < 1) (s : Fin 3) (hs : s ≠ 0) (a : Bool) :
    score tied β (tiedValue β) s a = tiedValue β s := by
  have hsq : 1 - (β : ℝ) ^ 2 ≠ 0 := by
    have : (β : ℝ) ^ 2 < 1 := by nlinarith [NNReal.coe_nonneg β, (show (β : ℝ) < 1 from hβ)]
    exact sub_ne_zero.mpr this.ne'
  fin_cases s
  · exact (hs rfl).elim
  · simp [score, tied, tiedValue, FinDist.expect_pure]
    field_simp [hsq]
    ring
  · simp [score, tied, tiedValue, FinDist.expect_pure]
    field_simp [hsq]

theorem tied_fixed (β : ℝ≥0) (hβ : β < 1) (s : Fin 3) :
    bellman tied β (tiedValue β) s = tiedValue β s := by
  by_cases hs : s = 0
  · subst hs
    have hleave := score_le_bellman tied β (tiedValue β) 0 (a := false) (Finset.mem_univ _)
    have hupper : bellman tied β (tiedValue β) 0 ≤ score tied β (tiedValue β) 0 false := by
      obtain ⟨a, _, ha⟩ := attained tied β (tiedValue β) 0
      rw [ha]
      cases a
      · exact le_rfl
      · exact tied_stay_le_leave β hβ
    rw [← tied_leave_score β hβ]
    exact le_antisymm hupper hleave
  · obtain ⟨a, _, ha⟩ := attained tied β (tiedValue β) s
    rw [ha, tied_cycle_score β hβ s hs]

theorem tied_value (β : ℝ≥0) (hβ : β < 1) :
    valueFunction tied β hβ = tiedValue β := by
  have hw : bellman tied β (tiedValue β) = tiedValue β := funext (tied_fixed β hβ)
  exact ((contracts tied β hβ).fixedPoint_unique hw).symm

/-- Staying is average-reward greedy, yet it is strictly suboptimal at every
discount below one. A zero margin therefore cannot certify a stable selection. -/
theorem stay_not_discount_optimal (β : ℝ≥0) (hβ : β < 1) :
    score tied β (valueFunction tied β hβ) 0 true <
      score tied β (valueFunction tied β hβ) 0 false := by
  have hβ1 : (β : ℝ) < 1 := hβ
  have hsq : 0 < 1 - (β : ℝ) ^ 2 := by
    nlinarith [NNReal.coe_nonneg β]
  rw [tied_value β hβ]
  simp [score, tied, tiedValue, FinDist.expect_pure]
  have hsq : 0 < 1 - (β : ℝ) ^ 2 := by nlinarith [NNReal.coe_nonneg β]
  field_simp [hsq.ne']
  nlinarith [sq_nonneg (1 - (β : ℝ)), NNReal.coe_nonneg β, hβ1]

theorem zero_margin_threshold :
    stabilityThreshold 1 3 0 0 = 1 :=
  stabilityThreshold_zero_margin (by norm_num)

/-! ### Industrial dispatch consumer -/

theorem dispatch_gain_and_stability (β : ℝ≥0) (hβ : β < 1) (hlo : 2 / 3 ≤ (β : ℝ))
    (s : Bool) :
    |(1 - (β : ℝ)) * valueFunction plant β hβ s - 2| ≤ (1 - (β : ℝ)) * (4 / 3) ∧
      policyStep plant β rule (valueFunction plant β hβ) s =
        valueFunction plant β hβ s :=
  ⟨discounted_gain_approx_span plant β hβ bias 2 (4 / 3) plant_solution bias_span s,
    rule_safe_on_interval β hβ hlo s⟩

end MathEconLib.Tests.DynamicProgramming.VanishingDiscount
