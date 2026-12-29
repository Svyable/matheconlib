/-
Copyright (c) 2026 the anonymous constantterm/gln contributors.
Adapted by Sven Hardy Benson, under Apache 2.0.
Donor: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Analysis/RealVariable/Supergradient.lean
-/
module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact value of a supporting-price path

The anonymous GL(n) project proves a real-variable supergradient integral
identity by doubling an interval subdivision. This adaptation derives
antitonicity from two-sided price support, permits arbitrary values outside
the feasible interval, and exposes the finite dyadic error bound.

The application is resource-price integration for economic value functions,
not the broader arithmetic claims of the donor.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Topology

namespace MathEconLib.Optimization.ShadowPricePath

variable {a b : ℝ} {value price : ℝ → ℝ}

/-- Supporting prices on an interval give an upper bound for every finite
value change. Applying the same bound in reverse gives a lower bound. -/
def Supports (a b : ℝ) (value price : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, value t - value s ≤ (t-s) * price s

theorem Supports.bracket (h : Supports a b value price)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (t-s) * price t ≤ value t - value s ∧
      value t - value s ≤ (t-s) * price s := by
  refine ⟨?_, h s hs t ht⟩
  have hr := h t ht s hs
  linarith

/-- Directional supporting prices are antitone on the feasible interval. -/
theorem Supports.antitoneOn (h : Supports a b value price) :
    AntitoneOn price (Icc a b) := by
  intro s hs t ht hst
  rcases hst.lt_or_eq with hlt | rfl
  · exact le_of_mul_le_mul_left ((h.bracket hs ht).1.trans (h.bracket hs ht).2)
      (sub_pos.mpr hlt)
  · rfl

private theorem Supports.intervalIntegrable (h : Supports a b value price)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable price volume s t :=
  (h.antitoneOn.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable

/-- The donor's subdivision proof, localized to a feasible interval.
Each doubling halves the bound on the integral/value discrepancy. -/
theorem Supports.dyadic_bound (h : Supports a b value price) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |(∫ u in s..t, price u) - (value t - value s)| ≤ (t-s) * (price s-price t) / 2^n := by
  induction n generalizing s t with
  | zero =>
    have lower : ∫ _ in s..t, price t ≤ ∫ u in s..t, price u :=
      intervalIntegral.integral_mono_on hst (by simp) (h.intervalIntegrable hs ht)
        fun u hu => h.antitoneOn
          ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ ht hu.2
    have upper : ∫ u in s..t, price u ≤ ∫ _ in s..t, price s :=
      intervalIntegral.integral_mono_on hst (h.intervalIntegrable hs ht) (by simp)
        fun u hu => h.antitoneOn hs ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ hu.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at lower upper
    have hb := h.bracket hs ht
    rw [pow_zero, div_one, abs_le]
    constructor <;> nlinarith [hb.1, hb.2, lower, upper]
  | succ n ih =>
    let m := (s+t)/2
    have hsm : s ≤ m := by dsimp [m]; linarith
    have hmt : m ≤ t := by dsimp [m]; linarith
    have hm : m ∈ Icc a b := ⟨hs.1.trans hsm, hmt.trans ht.2⟩
    have hsplit :=
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable hs hm) (h.intervalIntegrable hm ht)
    have hdecomp :
        (∫ u in s..t, price u) - (value t - value s) =
          ((∫ u in s..m, price u) - (value m - value s)) +
            ((∫ u in m..t, price u) - (value t - value m)) := by
      rw [← hsplit]
      ring
    rw [hdecomp]
    calc
      _ ≤ |(∫ u in s..m, price u) - (value m - value s)| +
            |(∫ u in m..t, price u) - (value t - value m)| := abs_add_le _ _
      _ ≤ (m-s)*(price s-price m)/2^n + (t-m)*(price m-price t)/2^n :=
        add_le_add (ih hs hm hsm) (ih hm ht hmt)
      _ = _ := by
        dsimp [m]
        rw [pow_succ]
        ring

/-- A finite economic value change is exactly the integral of any supporting
directional price selection, even when the selection jumps at kinks. -/
theorem Supports.integral_eq_gain (h : Supports a b value price) (hab : a ≤ b) :
    ∫ t in a..b, price t = value b - value a := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  exact ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop _)
    (fun n => h.dyadic_bound n ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)

/-- Monetized directional slopes at two endpoints bound their exact gain. -/
theorem Supports.endpoint_width (h : Supports a b value price) (hab : a ≤ b) :
    (b-a)*price b ≤ (∫ t in a..b, price t) ∧
      (∫ t in a..b, price t) ≤ (b-a)*price a := by
  rw [h.integral_eq_gain hab]
  exact h.bracket ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩

/-- A kinked capped value curve: neither differentiability nor a continuously
selected shadow price is required. -/
theorem capped_value_supports : Supports 0 2 (fun t => min t 1)
    (fun t => if t ≤ 1 then 1 else 0) := by
  intro s hs t ht
  by_cases h : s ≤ 1
  · simp [h, min_eq_left h]
    linarith [min_le_left t (1 : ℝ)]
  · have h' : 1 ≤ s := le_of_not_ge h
    simpa [h, min_eq_right h'] using sub_nonpos.mpr (min_le_right t (1 : ℝ))

theorem capped_value_integral :
    (∫ t in (0:ℝ)..2, if t ≤ 1 then (1:ℝ) else 0) = 1 := by
  have h := capped_value_supports.integral_eq_gain (by norm_num)
  norm_num at h
  exact h

#print axioms Supports.bracket
#print axioms Supports.antitoneOn
#print axioms Supports.dyadic_bound
#print axioms Supports.integral_eq_gain
#print axioms Supports.endpoint_width
#print axioms capped_value_supports
#print axioms capped_value_integral

end MathEconLib.Optimization.ShadowPricePath
