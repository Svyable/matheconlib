/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.DescriptionLength
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Finite model selection with a Kraft-budgeted confidence penalty

An analyst chooses among finitely many models `M` by minimizing empirical risk plus a penalty.
Each model `j` carries a description length `ℓ(j)`. The confidence budget `δ` is split across the
models in proportion to `2^{-ℓ(j)}`: model `j` is allowed to miss its confidence radius with
probability at most `δ · 2^{-ℓ(j)}`. When the lengths satisfy Kraft's inequality, these misses
together have probability at most `δ`, and on the complementary event the penalized choice has
true risk within twice the penalty of every competitor.

This is the Occam bound behind Rissanen's minimum description length principle, in the form of a
finite union bound. Two sources of lengths satisfy Kraft's inequality and plug in directly:

* **literal codes**: the codeword lengths of a uniquely decodable binary codebook for the models
  (Kraft–McMillan, `kraftSum_literal`);
* **priors**: ideal lengths `-log₂ q(j)` of a sub-probability `q` (`kraftSum_prior`).

A real-valued objective that is merely *called* a length is not enough: lengths that violate
Kraft's inequality (here, negative ones, as a formal description-length objective can produce)
break the guarantee outright (`kraft_needed`).

The calibration `confidenceRadius` turns a two-sided tail bound of the Hoeffding form
`2 · exp(-2 n t²)` into exactly the per-model budget `δ · 2^{-ℓ(j)}`
(`two_mul_exp_neg_radius`).

## Main definitions

* `KraftModelSelection.confidenceRadius`: `√((ℓ · log 2 + log (2/δ)) / (2n))`.

## Main statements

* `KraftModelSelection.risk_le_of_deviation`: regret on the confidence event.
* `KraftModelSelection.measureReal_iUnion_le_of_kraft`: the Kraft-budgeted union bound.
* `KraftModelSelection.one_sub_le_regret_event`: with probability at least `1 - δ`, the penalized
  choice has true risk at most `R(i) + 2 · pen(i)` for every model `i`.
* `KraftModelSelection.one_sub_le_regret_event_literal`: the same with literal code lengths.
* `KraftModelSelection.two_mul_exp_neg_radius`: the radius calibrates a Hoeffding-type tail.
* `KraftModelSelection.kraft_needed`: the guarantee fails for lengths that violate Kraft.

## Tags

model selection, minimum description length, Occam bound, Kraft inequality, union bound
-/

@[expose] public section

open Real Finset MeasureTheory
open MathEconLib.Decision.DescriptionLength

namespace MathEconLib.Decision.KraftModelSelection

noncomputable section

variable {M : Type*} [Fintype M]

/-! ### Kraft lengths from codes and priors -/

/-- Literal lengths of a uniquely decodable codebook for the models satisfy Kraft. -/
theorem kraftSum_literal (c : M → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    kraftSum (fun j ↦ ((c j).length : ℝ)) ≤ 1 :=
  kraftSum_length_le_one c hc hdec

/-- Ideal lengths `-log₂ q(j)` of a positive sub-probability satisfy Kraft. -/
theorem kraftSum_prior {q : M → ℝ} (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j ≤ 1) :
    kraftSum (fun j ↦ -logb 2 (q j)) ≤ 1 := by
  refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) hq1
  rw [neg_neg, rpow_logb two_pos (by norm_num) (hq j)]

/-! ### Regret on the confidence event -/

omit [Fintype M] in
/-- **Regret on the confidence event.** If every model's empirical risk is within its penalty of
its true risk, a minimizer of empirical risk plus penalty has true risk at most
`R(i) + 2 · pen(i)` for every model `i`. -/
theorem risk_le_of_deviation {R Rhat pen : M → ℝ} (hdev : ∀ j, |Rhat j - R j| ≤ pen j)
    {k : M} (hsel : ∀ j, Rhat k + pen k ≤ Rhat j + pen j) (i : M) :
    R k ≤ R i + 2 * pen i := by
  have h1 := (abs_le.mp (hdev k)).1
  have h2 := (abs_le.mp (hdev i)).2
  have h3 := hsel i
  linarith

omit [Fintype M] in
/-- A penalized empirical-risk minimizer exists over a finite nonempty model class. -/
theorem exists_selection [Finite M] [Nonempty M] (Rhat pen : M → ℝ) :
    ∃ k, ∀ j, Rhat k + pen k ≤ Rhat j + pen j :=
  Finite.exists_min fun j ↦ Rhat j + pen j

/-! ### The Kraft-budgeted union bound -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Kraft-budgeted union bound.** If event `j` has probability at most `δ · 2^{-ℓ(j)}` and the
lengths satisfy Kraft, the union has probability at most `δ`. -/
theorem measureReal_iUnion_le_of_kraft (μ : Measure Ω) [IsFiniteMeasure μ] {ℓ : M → ℝ}
    (hℓ : kraftSum ℓ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (bad : M → Set Ω)
    (hbad : ∀ j, μ.real (bad j) ≤ δ * (2 : ℝ) ^ (-ℓ j)) :
    μ.real (⋃ j, bad j) ≤ δ :=
  calc μ.real (⋃ j, bad j) ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ j, δ * (2 : ℝ) ^ (-ℓ j) := sum_le_sum fun j _ ↦ hbad j
    _ = δ * kraftSum ℓ := by rw [kraftSum, mul_sum]
    _ ≤ δ := mul_le_of_le_one_right hδ hℓ

/-- **Finite model-selection regret with a Kraft-budgeted confidence penalty.** Let `Rhat ω j`
be the empirical risk of model `j` on sample `ω`, and let `sel ω` minimize `Rhat ω + pen`. If
model `j` misses its radius `pen j` with probability at most `δ · 2^{-ℓ(j)}` and the lengths
satisfy Kraft, then with probability at least `1 - δ` the selected model has true risk at most
`R(i) + 2 · pen(i)` for every model `i`. No measurability of the selection is needed. -/
theorem one_sub_le_regret_event (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ : M → ℝ}
    (hℓ : kraftSum ℓ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (R : M → ℝ) (Rhat : Ω → M → ℝ)
    (pen : M → ℝ) (htail : ∀ j, μ.real {ω | pen j < |Rhat ω j - R j|} ≤ δ * (2 : ℝ) ^ (-ℓ j))
    (sel : Ω → M) (hsel : ∀ ω j, Rhat ω (sel ω) + pen (sel ω) ≤ Rhat ω j + pen j) :
    1 - δ ≤ μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i} := by
  set G := {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i}
  have hsub : Gᶜ ⊆ ⋃ j, {ω | pen j < |Rhat ω j - R j|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hω fun i ↦ risk_le_of_deviation hnot (hsel ω) i
  have h1 := measureReal_iUnion_le_of_kraft μ hℓ hδ _ htail
  have h2 : μ.real Gᶜ ≤ μ.real (⋃ j, {ω | pen j < |Rhat ω j - R j|}) := measureReal_mono hsub
  have h3 : μ.real (G ∪ Gᶜ) ≤ μ.real G + μ.real Gᶜ := measureReal_union_le _ _
  rw [Set.union_compl_self, probReal_univ] at h3
  linarith

omit [Fintype M] in
/-- The regret guarantee with the literal codeword lengths of a uniquely decodable codebook for
the models as description lengths. -/
theorem one_sub_le_regret_event_literal [Finite M] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : M → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) {δ : ℝ} (hδ : 0 ≤ δ)
    (R : M → ℝ) (Rhat : Ω → M → ℝ) (pen : M → ℝ)
    (htail : ∀ j, μ.real {ω | pen j < |Rhat ω j - R j|} ≤
      δ * (2 : ℝ) ^ (-((c j).length : ℝ)))
    (sel : Ω → M) (hsel : ∀ ω j, Rhat ω (sel ω) + pen (sel ω) ≤ Rhat ω j + pen j) :
    1 - δ ≤ μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i} := by
  have := Fintype.ofFinite M
  exact one_sub_le_regret_event μ (kraftSum_literal c hc hdec) hδ R Rhat pen htail sel hsel

/-! ### Calibrating the radius -/

/-- The Kraft-budgeted confidence radius for `n` observations, confidence `δ` and length `ℓ`. -/
def confidenceRadius (n : ℕ) (δ ℓ : ℝ) : ℝ :=
  √((ℓ * log 2 + log (2 / δ)) / (2 * n))

/-- **Calibration.** At the radius `confidenceRadius n δ ℓ`, a two-sided tail of the Hoeffding
form `2 · exp(-2 n t²)` equals the per-model budget `δ · 2^{-ℓ}`. -/
theorem two_mul_exp_neg_radius {n : ℕ} (hn : 0 < n) {δ ℓ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hℓ : 0 ≤ ℓ) :
    2 * exp (-(2 * n * confidenceRadius n δ ℓ ^ 2)) = δ * (2 : ℝ) ^ (-ℓ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log (2 / δ) := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hℓ2 : 0 ≤ ℓ * log 2 := mul_nonneg hℓ (log_nonneg one_le_two)
  have harg : 0 ≤ (ℓ * log 2 + log (2 / δ)) / (2 * n) := by positivity
  have h1 : 2 * n * ((ℓ * log 2 + log (2 / δ)) / (2 * n)) = ℓ * log 2 + log (2 / δ) := by
    field_simp
  have e1 : exp (-(ℓ * log 2)) = (2 : ℝ) ^ (-ℓ) := by
    rw [rpow_def_of_pos two_pos]
    congr 1
    ring
  have e2 : exp (-log (2 / δ)) = δ / 2 := by
    rw [exp_neg, exp_log (by positivity), inv_div]
  rw [confidenceRadius, sq_sqrt harg, h1, neg_add, exp_add, e1, e2]
  ring

/-! ### Kraft is load-bearing -/

/-- **Kraft is needed.** With two models of length `-1` each (Kraft sum `4`), every per-model
budget `δ · 2^{1} = 1` for `δ = 1/2` is vacuous, and the penalized choice can be the worse model
with probability one: the regret event has probability `0 < 1 - δ`. Real-valued lengths that are
not code lengths cannot carry the confidence guarantee. -/
theorem kraft_needed :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (ℓ R pen : Bool → ℝ)
      (Rhat : Unit → Bool → ℝ) (sel : Unit → Bool),
      1 < kraftSum ℓ ∧
      (∀ j, μ.real {ω | pen j < |Rhat ω j - R j|} ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-ℓ j)) ∧
      (∀ ω j, Rhat ω (sel ω) + pen (sel ω) ≤ Rhat ω j + pen j) ∧
      μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i} < 1 - 1 / 2 := by
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ -1, fun j ↦ if j then 1 else 0, fun _ ↦ 0,
    fun _ j ↦ if j then -1 else 0, fun _ ↦ true, ?_, ?_, ?_, ?_⟩
  · simp [kraftSum]
    norm_num
  · intro j
    have h : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(-1 : ℝ)) = 1 := by norm_num
    simp only [h]
    exact measureReal_le_one
  · intro ω j
    cases j <;> norm_num
  · have h : {ω : Unit | ∀ i : Bool, (if true then (1 : ℝ) else 0) ≤
        (if i then 1 else 0) + 2 * 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨false, by norm_num⟩
    rw [h, measureReal_empty]
    norm_num

end

end MathEconLib.Decision.KraftModelSelection
