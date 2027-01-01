/-
Copyright (c) 2026 Sven Hardy Benson (Svyable). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (Svyable)
-/
module

public import MathEconLib

/-!
# Cantelli's inequality: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the exact
statements of Cantelli's inequality (real and `ℝ≥0∞` forms), the reserve form, and
the sharpness package for the attaining two-point law.
-/

@[expose] public section

open MeasureTheory

open scoped ProbabilityTheory ENNReal

namespace MathEconLibTest.Cantelli

/-- Pin: Cantelli's inequality, real form. -/
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ], MeasureTheory.MemLp X 2 μ →
    ∀ {t : ℝ}, 0 < t → μ {ω | t ≤ X ω - μ[X]}
      ≤ ENNReal.ofReal (ProbabilityTheory.variance X μ
        / (ProbabilityTheory.variance X μ + t ^ 2)) :=
  fun hX t ht => ProbabilityTheory.meas_ge_le_variance_cantelli hX ht

/-- Pin: Cantelli's inequality, `ℝ≥0∞`-valued variance form. -/
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ], MeasureTheory.MemLp X 2 μ →
    ∀ {t : ℝ}, 0 < t → μ {ω | t ≤ X ω - μ[X]}
      ≤ ProbabilityTheory.evariance X μ
        / (ProbabilityTheory.evariance X μ + ENNReal.ofReal (t ^ 2)) :=
  fun hX t ht => ProbabilityTheory.meas_ge_le_evariance_cantelli hX ht

/-- Pin: the reserve form, for a threshold above the mean. -/
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {D : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ], MeasureTheory.MemLp D 2 μ →
    ∀ {R : ℝ}, μ[D] < R → μ {ω | R ≤ D ω}
      ≤ ENNReal.ofReal (ProbabilityTheory.variance D μ
        / (ProbabilityTheory.variance D μ + (R - μ[D]) ^ 2)) :=
  fun hD R hR => ProbabilityTheory.meas_ge_le_variance_cantelli_apply hD hR

/-- Pin: sharpness — the bound is attained by an explicit two-point law. -/
example : ∀ {m s t : ℝ}, 0 ≤ s → 0 < t →
    ∃ ν : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure ν ∧ ν[id] = m ∧
      ProbabilityTheory.variance id ν = s ∧
      ν (Set.Ici (m + t)) = ENNReal.ofReal (s / (s + t ^ 2)) :=
  fun hs ht => ProbabilityTheory.cantelli_sharp hs ht

end MathEconLibTest.Cantelli
