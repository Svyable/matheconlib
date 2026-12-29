/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the Apache 2.0 license.
-/
module

public import MathEconLibExamples.Choice.HouseholdLiquidity
public import MathEconLib.Optimization.ShadowPricePath

/-!
# Financing savings along a household liquidity path

The interval envelope applies directly to certified optimal stable receipts,
without requiring differentiability or a unique optimal payment schedule.
-/

@[expose] public noncomputable section

open Set Finset MeasureTheory

namespace MathEconLib.Examples.PortfolioCover

variable {J W : Type*} [Fintype W] {hits : J → W → Prop} {f : J → ℝ}

/-- Supporting receipts at every point on an affine cap path imply the
monetized directional price is a supporting slope on that path. -/
theorem liquidity_path_supports (a d : W → ℝ) (v p : ℝ → W → ℝ)
    (lo hi : ℝ)
    (h : ∀ t ∈ Icc lo hi, LiquidityPrices hits f
      (fun w ↦ a w + t*d w) (v t) (p t)) :
    MathEconLib.Optimization.ShadowPricePath.Supports lo hi
      (fun t ↦ ∑ w, v t w) (fun t ↦ dotProduct d (p t)) := by
  intro s hs t ht
  have hbound := (h s hs).2.2 _ _ (h t ht).1
  have hdot : dotProduct ((fun w ↦ a w + t*d w) - (fun w ↦ a w + s*d w)) (p s) =
      (t-s)*dotProduct d (p s) := by
    unfold dotProduct
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [Pi.sub_apply]
    ring
  rw [hdot] at hbound
  exact hbound

/-- Exact total public grant saving along an arbitrary affine cap path with
certified endpoint and intermediate receipts. No price smoothness is assumed.
The fixed physical service bill cancels. -/
theorem liquidity_path_integral (a d : W → ℝ) (v p : ℝ → W → ℝ)
    {lo hi : ℝ} (hle : lo ≤ hi) (I : ℝ)
    (h : ∀ t ∈ Icc lo hi, LiquidityPrices hits f
      (fun w ↦ a w + t*d w) (v t) (p t)) :
    (∫ t in lo..hi, dotProduct d (p t)) =
      (I - ∑ w, v lo w) - (I - ∑ w, v hi w) := by
  have H := (liquidity_path_supports a d v p lo hi h).integral_eq_gain hle
  linarith

/-- The directional price falls as the financing path advances, even when
the underlying optimal household payments change discontinuously. -/
theorem liquidity_path_antitone (a d : W → ℝ) (v p : ℝ → W → ℝ)
    (lo hi : ℝ) (h : ∀ t ∈ Icc lo hi, LiquidityPrices hits f
      (fun w ↦ a w + t*d w) (v t) (p t)) :
    AntitoneOn (fun t ↦ dotProduct d (p t)) (Icc lo hi) :=
  (liquidity_path_supports a d v p lo hi h).antitoneOn

#print axioms liquidity_path_supports
#print axioms liquidity_path_integral
#print axioms liquidity_path_antitone

end MathEconLib.Examples.PortfolioCover
