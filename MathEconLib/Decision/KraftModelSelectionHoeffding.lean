/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.KraftModelSelection
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Kraft-budgeted model selection from independent bounded losses

The analyst observes `n` independent losses in `[0, 1]` for every model, each with the model's
true risk as its mean, and picks a minimizer of empirical risk plus the Kraft-budgeted radius
`confidenceRadius n δ ℓ(j)`. Hoeffding's inequality (from Mathlib, via Hoeffding's lemma for
bounded variables) gives each model the two-sided tail `2 · exp(-2 n t²)`, the radius turns that
tail into the budget `δ · 2^{-ℓ(j)}`, and the Kraft-budgeted union bound of
`MathEconLib.Decision.KraftModelSelection` finishes: with probability at least `1 - δ`, the
selected model's true risk is within `2 · confidenceRadius n δ ℓ(i)` of every model `i`.

Only the losses of a single model need to be independent across observations; losses of
different models may be dependent in any way.

## Main statements

* `KraftModelSelection.measureReal_deviation_le`: two-sided Hoeffding tail for a sample mean.
* `KraftModelSelection.nonneg_of_kraft`: lengths satisfying Kraft are nonnegative.
* `KraftModelSelection.one_sub_le_regret_event_hoeffding`: the end-to-end regret guarantee.

## Tags

model selection, Hoeffding inequality, minimum description length, Occam bound
-/

@[expose] public section

open Real Finset MeasureTheory ProbabilityTheory
open scoped NNReal
open MathEconLib.Decision.DescriptionLength

namespace MathEconLib.Decision.KraftModelSelection

noncomputable section

/-- Lengths that satisfy Kraft's inequality are nonnegative. -/
theorem nonneg_of_kraft {M : Type*} [Fintype M] {ℓ : M → ℝ} (hℓ : kraftSum ℓ ≤ 1) (j : M) :
    0 ≤ ℓ j := by
  have h1 : (2 : ℝ) ^ (-ℓ j) ≤ 1 :=
    (single_le_sum (f := fun i ↦ (2 : ℝ) ^ (-ℓ i)) (fun i _ ↦ by positivity) (mem_univ j)).trans
      hℓ
  by_contra h
  have h2 : 1 < (2 : ℝ) ^ (-ℓ j) := one_lt_rpow one_lt_two (by linarith)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Hoeffding parameter of a variable in `[0, 1]`. -/
theorem hoeffding_param : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = ((1 / 4 : ℝ≥0)) := by
  ext
  first | (norm_num; done) | (simp; done) | (simp; norm_num; done)

/-- **Two-sided Hoeffding tail for a sample mean.** For independent variables in `[0, 1]` with
common mean `r`, the sample mean of `n > 0` of them is more than `s ≥ 0` away from `r` with
probability at most `2 · exp(-2 n s²)`. -/
theorem measureReal_deviation_le (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : ℕ → Ω → ℝ) (hindep : iIndepFun X μ) (hm : ∀ t, AEMeasurable (X t) μ)
    (hb : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : ∀ t, μ[X t] = r)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < |(∑ t ∈ range n, X t ω) / n - r|} ≤ 2 * exp (-(2 * n * s ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  set Y : ℕ → Ω → ℝ := fun t ω ↦ X t ω - r with hY
  have hYsub : ∀ t, HasSubgaussianMGF (Y t) (1 / 4) μ := fun t ↦ by
    have h := hasSubgaussianMGF_of_mem_Icc (hm t) (hb t)
    rw [hoeffding_param, hr t] at h
    exact h
  have hYind : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ x - r) fun _ ↦ measurable_id.sub_const r
  have hNind : iIndepFun (fun t ω ↦ -Y t ω) μ :=
    hYind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hε : 0 ≤ (n : ℝ) * s := by positivity
  have hup := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hYind
    (fun t _ ↦ hYsub t) hε
  have hdown := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hNind
    (fun t _ ↦ (hYsub t).neg) hε
  have hexp : exp (-((n : ℝ) * s) ^ 2 / (2 * n * ((1 / 4 : ℝ≥0) : ℝ))) =
      exp (-(2 * n * s ^ 2)) := by
    congr 1
    push_cast
    field_simp
    try ring
  rw [hexp] at hup hdown
  have hsumY : ∀ ω, ∑ t ∈ range n, Y t ω = (∑ t ∈ range n, X t ω) - n * r := fun ω ↦ by
    simp [hY, sum_sub_distrib]
  have hsub : {ω | s < |(∑ t ∈ range n, X t ω) / n - r|} ⊆
      {ω | (n : ℝ) * s ≤ ∑ t ∈ range n, Y t ω} ∪
        {ω | (n : ℝ) * s ≤ ∑ t ∈ range n, -Y t ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hω' : (n : ℝ) * s < |∑ t ∈ range n, Y t ω| := by
      rw [hsumY]
      have : (∑ t ∈ range n, X t ω) / n - r = ((∑ t ∈ range n, X t ω) - n * r) / n := by
        field_simp
      rw [this, abs_div, abs_of_pos hn', lt_div_iff₀ hn'] at hω
      linarith
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl h.le
    · right
      simp only [Set.mem_ofPred_eq, sum_neg_distrib]
      exact h.le
  calc μ.real {ω | s < |(∑ t ∈ range n, X t ω) / n - r|}
      ≤ μ.real ({ω | (n : ℝ) * s ≤ ∑ t ∈ range n, Y t ω} ∪
          {ω | (n : ℝ) * s ≤ ∑ t ∈ range n, -Y t ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | (n : ℝ) * s ≤ ∑ t ∈ range n, Y t ω} +
          μ.real {ω | (n : ℝ) * s ≤ ∑ t ∈ range n, -Y t ω} := measureReal_union_le _ _
    _ ≤ exp (-(2 * n * s ^ 2)) + exp (-(2 * n * s ^ 2)) := add_le_add hup hdown
    _ = 2 * exp (-(2 * n * s ^ 2)) := by ring

/-- **Kraft-budgeted model selection from bounded losses.** Model `j` has `n > 0` independent
losses `X j t ∈ [0, 1]` with mean `R j`. Let `sel ω` minimize the empirical mean loss plus the
radius `confidenceRadius n δ ℓ(j)`, where the lengths `ℓ` satisfy Kraft's inequality. Then, with
probability at least `1 - δ`, the selected model's true risk is at most
`R(i) + 2 · confidenceRadius n δ ℓ(i)` for every model `i`. -/
theorem one_sub_le_regret_event_hoeffding {M : Type*} [Fintype M] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ℓ : M → ℝ} (hℓ : kraftSum ℓ ≤ 1) (X : M → ℕ → Ω → ℝ) (hindep : ∀ j, iIndepFun (X j) μ)
    (hm : ∀ j t, AEMeasurable (X j t) μ) (hb : ∀ j t, ∀ᵐ ω ∂μ, X j t ω ∈ Set.Icc (0 : ℝ) 1)
    (R : M → ℝ) (hR : ∀ j t, μ[X j t] = R j) (sel : Ω → M)
    (hsel : ∀ ω j, (∑ t ∈ range n, X (sel ω) t ω) / n + confidenceRadius n δ (ℓ (sel ω)) ≤
      (∑ t ∈ range n, X j t ω) / n + confidenceRadius n δ (ℓ j)) :
    1 - δ ≤ μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * confidenceRadius n δ (ℓ i)} := by
  refine one_sub_le_regret_event μ hℓ hδ0.le R (fun ω j ↦ (∑ t ∈ range n, X j t ω) / n)
    (fun j ↦ confidenceRadius n δ (ℓ j)) (fun j ↦ ?_) sel hsel
  calc μ.real {ω | confidenceRadius n δ (ℓ j) < |(∑ t ∈ range n, X j t ω) / n - R j|}
      ≤ 2 * exp (-(2 * n * confidenceRadius n δ (ℓ j) ^ 2)) :=
        measureReal_deviation_le μ hn (X j) (hindep j) (hm j) (hb j) (hR j)
          (Real.sqrt_nonneg _)
    _ = δ * (2 : ℝ) ^ (-ℓ j) :=
        two_mul_exp_neg_radius hn hδ0 (by linarith) (nonneg_of_kraft hℓ j)

end

end MathEconLib.Decision.KraftModelSelection
