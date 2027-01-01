/-
Copyright (c) 2026 Sven Hardy Benson (Svyable). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (Svyable)
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-!
# Cantelli's inequality (one-sided Chebyshev)

Cantelli's inequality controls the *one-sided* deviation probability of a real random
variable by its variance: for `t > 0`,
`μ {ω | t ≤ X ω - μ[X]} ≤ Var[X] / (Var[X] + t ^ 2)`.
It is strictly stronger than the one-sided bound obtained from the two-sided Chebyshev
inequality `ProbabilityTheory.meas_ge_le_variance_div_sq` (which gives `Var[X] / t ^ 2`
on the same event). At this Mathlib revision the inequality does not exist yet in any
form (the only `Cantelli` material in Mathlib is Borel–Cantelli).

## Proof idea

For every shift `u` with `0 < t + u`, Markov's inequality applied to the nonnegative
variable `(X - μ[X] + u) ^ 2` at level `(t + u) ^ 2` gives
`μ {ω | t ≤ X ω - μ[X]} ≤ (Var[X] + u ^ 2) / (t + u) ^ 2`,
since `∫ (X - μ[X] + u) ^ 2 = Var[X] + u ^ 2` on a probability space. The bound is
minimized at `u = Var[X] / t`, where it equals `Var[X] / (Var[X] + t ^ 2)`.

## Sharpness

The bound is attained: the two-point law with atoms `m + t` (mass `s / (s + t ^ 2)`)
and `m - s / t` (mass `t ^ 2 / (s + t ^ 2)`) has mean `m`, variance `s`, and its upper
tail at `m + t` is exactly `s / (s + t ^ 2)`. The last section certifies the moment
identities and the tail probability for this law on the `bernoulliMeasure` carrier,
and assembles them into an existence statement. Note that the lower atom
`m - s / t` is nonnegative iff `s ≤ m * t` (for `m > 0`); outside that regime the
attaining law leaves the nonnegative half-line, which is exactly where the
support-constrained (reserve) theory needs a different extremal law.

## Main statements

* `ProbabilityTheory.integral_sq_add_const_centered`: the shifted second moment
  `∫ (X - μ[X] + u) ^ 2 = Var[X] + u ^ 2`.
* `ProbabilityTheory.meas_ge_le_variance_cantelli`: Cantelli's inequality, real form.
* `ProbabilityTheory.meas_ge_le_evariance_cantelli`: Cantelli's inequality,
  `ℝ≥0∞`-valued variance form.
* `ProbabilityTheory.meas_ge_le_variance_cantelli_apply`: the reserve form, for a
  threshold `R` above the mean.
* `ProbabilityTheory.cantelli_two_point_mean`, `cantelli_two_point_sq`,
  `cantelli_two_point_tail`: the attaining two-point law.
* `ProbabilityTheory.cantelli_sharp`: the bound is attained by an explicit law.

## References

* F. P. Cantelli, *Sui confini della probabilita*, 1928.
* Roos, Brekelmans, van Eekelen, den Hertog, van Leeuwaarden, *Tight tail probability
  bounds for distribution-free decision making*, European J. Oper. Res. 299 (2022).
-/

@[expose] public section

open MeasureTheory

open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω}

/-- The second moment of the centered-and-shifted variable: on a probability space,
`∫ (X - μ[X] + u) ^ 2 = Var[X] + u ^ 2`, because the cross term `∫ (X - μ[X])`
vanishes. -/
theorem integral_sq_add_const_centered [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (u : ℝ) : ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ = variance X μ + u ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hcent : Integrable (fun ω => X ω - μ[X]) μ := hX1.sub (integrable_const _)
  have hsq : Integrable (fun ω => (X ω - μ[X]) ^ 2) μ :=
    (hX.sub (memLp_const _)).integrable_sq
  have hmean : ∫ ω, (X ω - μ[X]) ∂μ = 0 := by
    rw [integral_sub hX1 (integrable_const _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have e1 : ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ
      = ∫ ω, ((X ω - μ[X]) ^ 2 + ((2 * u) * (X ω - μ[X]) + u ^ 2)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  have hrest : Integrable (fun ω => (2 * u) * (X ω - μ[X]) + u ^ 2) μ :=
    (hcent.const_mul _).add (integrable_const _)
  have step1 : (∫ ω, ((X ω - μ[X]) ^ 2 + ((2 * u) * (X ω - μ[X]) + u ^ 2)) ∂μ)
      = (∫ ω, (X ω - μ[X]) ^ 2 ∂μ) + ∫ ω, ((2 * u) * (X ω - μ[X]) + u ^ 2) ∂μ :=
    integral_add hsq hrest
  have step2 : (∫ ω, ((2 * u) * (X ω - μ[X]) + u ^ 2) ∂μ)
      = (∫ ω, (2 * u) * (X ω - μ[X]) ∂μ) + ∫ _ω, u ^ 2 ∂μ :=
    integral_add (hcent.const_mul _) (integrable_const _)
  rw [e1, step1, step2, integral_const_mul, hmean,
    ← variance_eq_integral hX.aemeasurable, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Markov step with a shift: for every `u` with `0 < t + u`,
`μ {ω | t ≤ X ω - μ[X]} ≤ ENNReal.ofReal ((Var[X] + u ^ 2) / (t + u) ^ 2)`. -/
theorem meas_ge_le_variance_cantelli_shift [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    {t u : ℝ} (htu : 0 < t + u) :
    μ {ω | t ≤ X ω - μ[X]}
      ≤ ENNReal.ofReal ((variance X μ + u ^ 2) / (t + u) ^ 2) := by
  have hshift : MemLp (fun ω => X ω - μ[X] + u) 2 μ :=
    (hX.sub (memLp_const _)).add (memLp_const _)
  have hsq : Integrable (fun ω => (X ω - μ[X] + u) ^ 2) μ := hshift.integrable_sq
  have hmarkov := mul_meas_ge_le_lintegral₀
    (f := fun ω => ENNReal.ofReal ((X ω - μ[X] + u) ^ 2))
    (ENNReal.measurable_ofReal.comp_aemeasurable hsq.aemeasurable)
    (ε := ENNReal.ofReal ((t + u) ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hsq
    (Filter.Eventually.of_forall fun ω => sq_nonneg _),
    integral_sq_add_const_centered hX u] at hmarkov
  have hset : {x | ENNReal.ofReal ((t + u) ^ 2) ≤ ENNReal.ofReal ((X x - μ[X] + u) ^ 2)}
      = {ω | (t + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
  rw [hset] at hmarkov
  have hsub : {ω | t ≤ X ω - μ[X]} ⊆ {ω | (t + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ htu.le (by linarith) 2
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos htu)]
  refine (ENNReal.le_div_iff_mul_le ?_ ?_).mpr ?_
  · exact Or.inl (by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le_of_gt (sq_pos_of_pos htu))
  · exact Or.inl ENNReal.ofReal_ne_top
  · rwa [mul_comm]

/-- **Cantelli's inequality** (one-sided Chebyshev), real form: for `t > 0`,
`μ {ω | t ≤ X ω - μ[X]} ≤ ENNReal.ofReal (Var[X] / (Var[X] + t ^ 2))`. -/
theorem meas_ge_le_variance_cantelli [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω - μ[X]}
      ≤ ENNReal.ofReal (variance X μ / (variance X μ + t ^ 2)) := by
  have hs : 0 ≤ variance X μ := variance_nonneg _ _
  have htu : 0 < t + variance X μ / t := by
    have hnn : 0 ≤ variance X μ / t := div_nonneg hs ht.le
    linarith
  have hstep := meas_ge_le_variance_cantelli_shift hX (u := variance X μ / t) htu
  refine hstep.trans (le_of_eq ?_)
  have ht0 : t ≠ 0 := ht.ne'
  have ht2 : variance X μ + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  congr 1
  field_simp
  ring

/-- **Cantelli's inequality**, `ℝ≥0∞`-valued variance form: for `t > 0`,
`μ {ω | t ≤ X ω - μ[X]} ≤ evariance X μ / (evariance X μ + ENNReal.ofReal (t ^ 2))`. -/
theorem meas_ge_le_evariance_cantelli [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω - μ[X]}
      ≤ evariance X μ / (evariance X μ + ENNReal.ofReal (t ^ 2)) := by
  refine (meas_ge_le_variance_cantelli hX ht).trans (le_of_eq ?_)
  have hs : 0 ≤ variance X μ := variance_nonneg _ _
  have ht2 : (0:ℝ) < variance X μ + t ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos ht2, ENNReal.ofReal_add hs (sq_nonneg t),
    hX.ofReal_variance_eq]

/-- **Cantelli's inequality in reserve form**: for a threshold `R` above the mean,
`μ {ω | R ≤ D ω} ≤ ENNReal.ofReal (Var[D] / (Var[D] + (R - μ[D]) ^ 2))`.

In the reserve reading `D` is a nonnegative demand variable; the bound itself does
not use nonnegativity — Cantelli's inequality holds for every real random variable.
Nonnegativity matters only for the sharpness regime: the attaining two-point law of
`cantelli_sharp` is supported on the nonnegative half-line only in the regime where
its lower atom `μ[D] - Var[D] / (R - μ[D])` is nonnegative. -/
theorem meas_ge_le_variance_cantelli_apply [IsProbabilityMeasure μ] {D : Ω → ℝ}
    (hD : MemLp D 2 μ) {R : ℝ} (hR : μ[D] < R) :
    μ {ω | R ≤ D ω}
      ≤ ENNReal.ofReal (variance D μ / (variance D μ + (R - μ[D]) ^ 2)) := by
  have hset : {ω | R ≤ D ω} = {ω | R - μ[D] ≤ D ω - μ[D]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_le_sub_iff_right]
  rw [hset]
  exact meas_ge_le_variance_cantelli hD (sub_pos.mpr hR)

/-! ### Sharpness: the attaining two-point law -/

section Sharpness

variable {m s t : ℝ}

/-- The Cantelli two-point law (atoms `m + t` and `m - s / t`) has mean `m`:
the mass at the upper atom is `s / (s + t ^ 2)`. -/
theorem cantelli_two_point_mean (hs : 0 ≤ s) (ht : 0 < t) {p : unitInterval}
    (hp : (p : ℝ) = s / (s + t ^ 2)) :
    ∫ z, z ∂Ber(m + t, m - s / t, p) = m := by
  have hst : (0:ℝ) < s + t ^ 2 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  have hst0 : s + t ^ 2 ≠ 0 := hst.ne'
  have h1q : (1 : ℝ) - s / (s + t ^ 2) = t ^ 2 / (s + t ^ 2) := by
    field_simp
    ring
  have hst'' : t ^ 2 * (s / t) = t * s := by
    field_simp
  rw [integral_bernoulliMeasure, hp, smul_eq_mul, smul_eq_mul, h1q,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hst0,
    mul_sub, hst'']
  ring

/-- The Cantelli two-point law has centered second moment `s`. -/
theorem cantelli_two_point_sq (hs : 0 ≤ s) (ht : 0 < t) {p : unitInterval}
    (hp : (p : ℝ) = s / (s + t ^ 2)) :
    ∫ z, (z - m) ^ 2 ∂Ber(m + t, m - s / t, p) = s := by
  have hst : (0:ℝ) < s + t ^ 2 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  have hst0 : s + t ^ 2 ≠ 0 := hst.ne'
  have h1q : (1 : ℝ) - s / (s + t ^ 2) = t ^ 2 / (s + t ^ 2) := by
    field_simp
    ring
  have hsq' : t ^ 2 * (s / t) ^ 2 = s ^ 2 := by
    field_simp
  rw [integral_bernoulliMeasure, hp, smul_eq_mul, smul_eq_mul,
    show (m + t) - m = t by ring, show (m - s / t) - m = -(s / t) by ring,
    neg_sq, h1q, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_iff hst0, hsq']
  ring

/-- The Cantelli two-point law puts exactly the Cantelli bound of mass at and above
the upper atom `m + t`. -/
theorem cantelli_two_point_tail (hs : 0 ≤ s) (ht : 0 < t) {p : unitInterval}
    (hp : (p : ℝ) = s / (s + t ^ 2)) :
    Ber(m + t, m - s / t, p) (Set.Ici (m + t))
      = ENNReal.ofReal (s / (s + t ^ 2)) := by
  have hmem : m + t ∈ Set.Ici (m + t) := Set.mem_Ici.mpr (le_refl _)
  have hnotmem : m - s / t ∉ Set.Ici (m + t) := by
    simp only [Set.mem_Ici, not_le]
    have hnn : 0 ≤ s / t := div_nonneg hs ht.le
    linarith
  rw [bernoulliMeasure_apply_of_mem_of_notMem p measurableSet_Ici hmem hnotmem, ← hp,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

/-- The two-point law is a probability measure, and the identity function is
`MemLp` of every order under it. -/
theorem cantelli_two_point_memLp (p : unitInterval) (q : ℝ≥0∞) :
    MemLp (fun z : ℝ => z) q Ber(m + t, m - s / t, p) := by
  have : IsProbabilityMeasure Ber(m + t, m - s / t, p) :=
    ⟨bernoulliMeasure_apply_of_mem_of_mem p MeasurableSet.univ
      (Set.mem_univ _) (Set.mem_univ _)⟩
  refine MemLp.of_bound measurable_id.aestronglyMeasurable
    (max ‖m + t‖ ‖m - s / t‖) ?_
  rw [ae_iff]
  have hzero : Ber(m + t, m - s / t, p) ({m + t, m - s / t} : Set ℝ)ᶜ = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem p
      (by measurability : MeasurableSet ({m + t, m - s / t} : Set ℝ)).compl
      (by simp) (by simp)
  apply measure_mono_null _ hzero
  intro z hz
  simp only [Set.mem_ofPred_eq, not_le] at hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor <;> rintro rfl <;> simp_all

/-- **Sharpness of Cantelli's inequality**: for every `m`, every `s ≥ 0` and every
`t > 0` there is a probability law on `ℝ` with mean `m` and variance `s` whose upper
tail at `m + t` equals the Cantelli bound `s / (s + t ^ 2)` exactly. -/
theorem cantelli_sharp (hs : 0 ≤ s) (ht : 0 < t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν[id] = m ∧ variance id ν = s ∧
      ν (Set.Ici (m + t)) = ENNReal.ofReal (s / (s + t ^ 2)) := by
  have hst : (0:ℝ) < s + t ^ 2 := by positivity
  have hq0 : 0 ≤ s / (s + t ^ 2) := by positivity
  have hq1 : s / (s + t ^ 2) ≤ 1 := by
    rw [div_le_one hst]
    linarith [sq_nonneg t]
  refine ⟨Ber(m + t, m - s / t, ⟨s / (s + t ^ 2), hq0, hq1⟩), ?_, ?_, ?_, ?_⟩
  · exact ⟨bernoulliMeasure_apply_of_mem_of_mem _ MeasurableSet.univ
      (Set.mem_univ _) (Set.mem_univ _)⟩
  · exact cantelli_two_point_mean hs ht rfl
  · have hmean : (Ber(m + t, m - s / t, ⟨s / (s + t ^ 2), hq0, hq1⟩))[id] = m :=
      cantelli_two_point_mean hs ht rfl
    rw [variance_eq_integral measurable_id.aemeasurable, hmean]
    exact cantelli_two_point_sq hs ht rfl
  · exact cantelli_two_point_tail hs ht rfl

/-- For the attaining law, Cantelli's inequality is an equality: the tail in the
form stated by `meas_ge_le_variance_cantelli` attains the bound. -/
theorem cantelli_sharp_eq (hs : 0 ≤ s) (ht : 0 < t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν {z | t ≤ z - ν[id]} = ENNReal.ofReal (s / (s + t ^ 2)) := by
  obtain ⟨ν, hprob, hmean, -, htail⟩ := cantelli_sharp (m := 0) hs ht
  refine ⟨ν, hprob, ?_⟩
  have hset : {z : ℝ | t ≤ z - ν[id]} = Set.Ici (ν[id] + t) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hset, hmean]
  exact htail

end Sharpness

end ProbabilityTheory
