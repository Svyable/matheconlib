/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StrongDataProcessing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Log regret contracts by the Dobrushin coefficient

`StrongDataProcessing` proves that log regret contracts by the Doeblin coefficient
`doeblinCoeff K`. This file proves the sharper factor: under the support condition,

`logRegret (garble K μ) (garble K ν) ≤ dobrushin K * logRegret μ ν`

where `dobrushin K` is the largest total variation distance between two rows of
`K`. This is the theorem of Cohen, Kemperman and Zbăganu that the KL contraction
coefficient of a channel is at most its Dobrushin coefficient, here for finite
alphabets with the `log 0 = 0` convention of `logRegret`.

## Main statements

* `sum_max_garble_le_dobrushin` (hockey-stick contraction): for a signed vector
  `w` with `∑ y, w y ≤ 0`, `∑ z, (∑ y, w y * K y z)⁺ ≤ dobrushin K * ∑ y, (w y)⁺`.
  With `w = μ - γ ν` this says that the hockey-stick divergence
  `excessHi μ ν γ = ∑ y, (μ y - γ ν y)⁺` contracts by `dobrushin K` for every
  `γ ≥ 1` (`excessHi_garble_le`), and with `w = γ ν - μ` the same holds for
  `excessLo` and `γ ≤ 1` (`excessLo_garble_le`).
* `mul_log_sub_eq_integral`, `logRegret_eq_integral` (layer-cake identity): if
  `μ ≤ M ν` with `1 ≤ M`, then
  `logRegret μ ν = ∫ γ in 1..M, excessHi μ ν γ / γ + ∫ γ in 0..1, excessLo μ ν γ / γ`.
  The integrals are proper: the upper integrand vanishes past `M`, and the lower one
  is bounded and monotone on `[0, 1]`.
* `logRegret_garble_le_dobrushin`: the two combine, since both integrands contract
  pointwise in `γ`.
* `mutualInfo_garble_le_dobrushin`: the same factor for mutual information at every
  prior, with no hypotheses.

## Sharpness

* `dobrushin_erasure`, `isLeast_logRegret_contraction_erasure_dobrushin`: for the
  erasure channel the Dobrushin coefficient is `1 - ε` and the least valid
  log-regret factor is the same number. So the factor `dobrushin K` cannot be
  improved as a function of the Dobrushin coefficient alone.
* For other kernels the KL contraction coefficient can be strictly smaller than
  `dobrushin K` (for the binary symmetric channel it is the square of the Dobrushin
  coefficient); this file does not prove that.
* The support condition is needed for this definition of log regret, as for plain
  data processing (`logRegret_garble_support_necessary`).

## Labels

Classical: Cohen, Kemperman and Zbăganu (1998); see also Polyanskiy and Wu (2017),
which presents the contraction of every f-divergence through hockey-stick
divergences. No novelty is claimed. The proof here is a finite reduction: the
hockey-stick step uses only the total-variation Dobrushin theorem
(`tv_garble_le_dobrushin_mul`), and the integral representation is computed in
closed form on each side of the ratio `p / q`.

## References

* Joel E. Cohen, Johannes H. B. Kemperman, Gheorghe Zbăganu (1998),
  *Comparisons of Stochastic Matrices with Applications in Information Theory,
  Statistics, Economics and Population Sciences*, Birkhäuser.
* Yury Polyanskiy, Yihong Wu (2017), *Strong data-processing inequalities for
  channels and Bayesian networks*, in *Convexity and Concentration*, IMA Volumes
  in Mathematics and its Applications **161**, Springer, 211–249.
-/

@[expose] public section

open BigOperators MeasureTheory intervalIntegral

namespace MathEconLib.Probability.GarblingKernel

open MathEconLib.Probability.ScoreRegret

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-! ### Scalar integral representation -/

/-- The upper layer integrand `γ ↦ (p - γ q)⁺ / γ` is integrable away from zero. -/
lemma layerHi_intervalIntegrable (p q : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun γ : ℝ => max (p - γ * q) 0 / γ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
    ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousOn
    continuousOn_id
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  exact ne_of_gt (lt_of_lt_of_le ha hx.1)

/-- The lower layer integrand `γ ↦ (γ q - p)⁺ / γ` is monotone on `[0, ∞)` (its value
at `0` is `0` by the convention `x / 0 = 0`). -/
lemma layerLo_monotoneOn {p q : ℝ} (hp : 0 ≤ p) :
    MonotoneOn (fun γ : ℝ => max (γ * q - p) 0 / γ) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [div_zero]
    exact div_nonneg (le_max_right _ _) hb
  · have hb' : 0 < b := lt_of_lt_of_le h hab
    have e : ∀ x : ℝ, 0 < x → max (x * q - p) 0 / x = max (q - p / x) 0 := by
      intro x hx
      rw [← max_div_div_right hx.le, zero_div, sub_div, mul_div_cancel_left₀ _ hx.ne']
    simp only
    rw [e a h, e b hb']
    refine max_le_max ?_ le_rfl
    have : p / b ≤ p / a := div_le_div_of_nonneg_left hp h hab
    linarith

/-- The lower layer integrand is integrable on any interval in `[0, ∞)`. -/
lemma layerLo_intervalIntegrable {p q : ℝ} (hp : 0 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun γ : ℝ => max (γ * q - p) 0 / γ) volume a b := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (layerLo_monotoneOn hp).mono fun x hx => le_trans ha hx.1

/-- **Scalar layer-cake identity.** For `0 ≤ p ≤ M q` with `1 ≤ M`,
`p log (p / q) - (p - q)` is the integral of `(p - γ q)⁺ / γ` over `[1, M]` plus the
integral of `(γ q - p)⁺ / γ` over `[0, 1]`. -/
theorem mul_log_sub_eq_integral {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M)
    (hpM : p ≤ M * q) :
    p * Real.log (p / q) - (p - q)
      = (∫ γ in (1 : ℝ)..M, max (p - γ * q) 0 / γ)
        + ∫ γ in (0 : ℝ)..1, max (γ * q - p) 0 / γ := by
  rcases eq_or_lt_of_le hq with hq0 | hqpos
  · subst hq0
    have hp0 : p = 0 := le_antisymm (by simpa using hpM) hp
    subst hp0
    simp
  set r := p / q with hr
  have hpr : p = r * q := by rw [hr, div_mul_cancel₀ _ hqpos.ne']
  have hr0 : 0 ≤ r := div_nonneg hp hqpos.le
  have hrM : r ≤ M := by rw [hr, div_le_iff₀ hqpos]; exact hpM
  rcases le_or_gt 1 r with h1 | h1
  · -- `p ≥ q`: only the upper integral survives
    have hlo : (∫ γ in (0 : ℝ)..1, max (γ * q - p) 0 / γ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have : x * q - p ≤ 0 := by rw [hpr]; nlinarith [hx.2]
      simp [max_eq_right this]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (layerHi_intervalIntegrable p q zero_lt_one h1)
      (layerHi_intervalIntegrable p q (by linarith) hrM)
    have htop : (∫ γ in r..M, max (p - γ * q) 0 / γ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le hrM] at hx
      have : p - x * q ≤ 0 := by rw [hpr]; nlinarith [hx.1]
      simp [max_eq_right this]
    have hmid : (∫ γ in (1 : ℝ)..r, max (p - γ * q) 0 / γ)
        = ∫ γ in (1 : ℝ)..r, (p * γ⁻¹ - q) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h1] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have : 0 ≤ p - x * q := by rw [hpr]; nlinarith [hx.2]
      simp only [max_eq_left this]
      field_simp
    have hcalc : (∫ γ in (1 : ℝ)..r, (p * γ⁻¹ - q)) = p * Real.log r - q * (r - 1) := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (by linarith), intervalIntegral.integral_const]
      · simp; ring
      · exact (intervalIntegrable_inv
          (fun x hx => by rw [Set.uIcc_of_le h1] at hx; exact (by linarith [hx.1] : (0:ℝ) < x).ne')
          continuousOn_id).const_mul p
      · exact intervalIntegrable_const
    rw [hlo, ← hsplit, htop, hmid, hcalc, hpr]
    ring
  · -- `p < q`: only the lower integral survives
    have hhi : (∫ γ in (1 : ℝ)..M, max (p - γ * q) 0 / γ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le hM] at hx
      have : p - x * q ≤ 0 := by rw [hpr]; nlinarith [hx.1]
      simp [max_eq_right this]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (layerLo_intervalIntegrable (q := q) hp le_rfl hr0)
      (layerLo_intervalIntegrable (q := q) hp hr0 h1.le)
    have hbot : (∫ γ in (0 : ℝ)..r, max (γ * q - p) 0 / γ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le hr0] at hx
      have : x * q - p ≤ 0 := by rw [hpr]; nlinarith [hx.2]
      simp [max_eq_right this]
    have hmid : (∫ γ in r..(1 : ℝ), max (γ * q - p) 0 / γ)
        = ∫ γ in r..(1 : ℝ), (q - p * γ⁻¹) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le h1.le] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hr0 hx.1
      have : 0 ≤ x * q - p := by rw [hpr]; nlinarith [hx.1]
      simp only [max_eq_left this]
      field_simp
    rcases eq_or_lt_of_le hr0 with hr00 | hrpos
    · have hp0 : p = 0 := by rw [hpr, ← hr00, zero_mul]
      rw [hhi, ← hsplit, hbot, hmid, ← hr00, hp0]
      simp
    · have hcalc : (∫ γ in r..(1 : ℝ), (q - p * γ⁻¹)) = q * (1 - r) - p * Real.log (1 / r) := by
        rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hrpos zero_lt_one, intervalIntegral.integral_const]
        · simp; ring
        · exact intervalIntegrable_const
        · exact (intervalIntegrable_inv
            (fun x hx => by
              rw [Set.uIcc_of_le h1.le] at hx; exact (by linarith [hx.1] : (0:ℝ) < x).ne')
            continuousOn_id).const_mul p
      rw [hhi, ← hsplit, hbot, hmid, hcalc, one_div, Real.log_inv, hpr]
      ring


/-! ### Assembly -/

/-- Total variation is the positive part of the mass difference. -/
theorem sum_max_sub_eq_tv {α : Type*} [Fintype α] (μ ν : FinDist α) :
    ∑ a, max (μ a - ν a) 0 = tv μ ν := by
  have hpt : ∀ a, |μ a - ν a| = 2 * max (μ a - ν a) 0 - (μ a - ν a) := by
    intro a
    rcases le_total 0 (μ a - ν a) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hs : ∑ a, (μ a - ν a) = 0 := by
    rw [Finset.sum_sub_distrib, show (∑ a, μ a) = 1 from μ.sum_one,
      show (∑ a, ν a) = 1 from ν.sum_one, sub_self]
  unfold tv
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  ring

/-- A nonnegative vector of positive mass, normalized to a law. -/
noncomputable def normalize (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (hA : 0 < ∑ y, f y) : FinDist Y :=
  ⟨fun y => f y / ∑ y, f y, fun y => div_nonneg (hf y) hA.le, by
    change ∑ y, f y / ∑ y, f y = 1
    rw [← Finset.sum_div, div_self hA.ne']⟩

/-- Entries of a normalized vector. -/
theorem normalize_apply (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (hA : 0 < ∑ y, f y) (y : Y) :
    normalize f hf hA y = f y / ∑ y, f y := rfl

/-- **Hockey-stick contraction.** For a signed vector `w` of nonpositive total mass,
garbling shrinks the positive mass of `w` by the Dobrushin coefficient. The
negative part is scaled down to the mass of the positive part, which only raises
the garbled vector; the two parts are then two laws, and total variation
contracts by `dobrushin K`. -/
theorem sum_max_garble_le_dobrushin [Nonempty Y] (K : Y → FinDist Z) (w : Y → ℝ)
    (hw : ∑ y, w y ≤ 0) :
    ∑ z, max (∑ y, w y * K y z) 0 ≤ dobrushin K * ∑ y, max (w y) 0 := by
  set f : Y → ℝ := fun y => max (w y) 0 with hf
  set g : Y → ℝ := fun y => max (-w y) 0 with hg
  have hf0 : ∀ y, 0 ≤ f y := fun y => le_max_right _ _
  have hg0 : ∀ y, 0 ≤ g y := fun y => le_max_right _ _
  have hfg : ∀ y, w y = f y - g y := by
    intro y
    rcases le_total 0 (w y) with h | h
    · simp [hf, hg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [hf, hg, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  set A := ∑ y, f y with hA
  set B := ∑ y, g y with hB
  have hAB : A ≤ B := by
    have : ∑ y, w y = A - B := by
      simp only [hfg, Finset.sum_sub_distrib, hA, hB]
    linarith
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun y _ => hf0 y
  have hδ := dobrushin_nonneg K
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · have hfz : ∀ y, f y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hf0 y)).mp hAz.symm y (Finset.mem_univ y)
    have hz : ∀ z, max (∑ y, w y * K y z) 0 = 0 := by
      intro z
      apply max_eq_right
      apply Finset.sum_nonpos
      intro y _
      rw [hfg y, hfz y, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hg0 y)) ((K y).nonneg z)
    simp only [hz, Finset.sum_const_zero]
    rw [← hAz, mul_zero]
  · have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
    set μ' := normalize f hf0 hApos
    set ν' := normalize g hg0 hBpos
    have hpt : ∀ z, max (∑ y, w y * K y z) 0
        ≤ A * max (garble K μ' z - garble K ν' z) 0 := by
      intro z
      have hμ : ∑ y, f y * K y z = A * garble K μ' z := by
        rw [garble_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [normalize_apply, ← hA]; field_simp
      have hν : ∑ y, g y * K y z = B * garble K ν' z := by
        rw [garble_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [normalize_apply, ← hB]; field_simp
      have hsplit : ∑ y, w y * K y z = A * garble K μ' z - B * garble K ν' z := by
        rw [← hμ, ← hν, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by rw [hfg y]; ring
      have hνK : 0 ≤ garble K ν' z := (garble K ν').nonneg z
      rw [hsplit, mul_max_of_nonneg _ _ hApos.le, mul_zero]
      exact max_le_max (by nlinarith) le_rfl
    calc ∑ z, max (∑ y, w y * K y z) 0
        ≤ ∑ z, A * max (garble K μ' z - garble K ν' z) 0 :=
          Finset.sum_le_sum fun z _ => hpt z
      _ = A * tv (garble K μ') (garble K ν') := by
          rw [← Finset.mul_sum, sum_max_sub_eq_tv]
      _ ≤ A * (dobrushin K * tv μ' ν') :=
          mul_le_mul_of_nonneg_left (tv_garble_le_dobrushin_mul K μ' ν') hA0
      _ ≤ A * (dobrushin K * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tv_le_one _ _) hδ) hA0
      _ = dobrushin K * A := by ring


/-- The upper excess mass `∑ y, (μ y - γ ν y)⁺` (the hockey-stick divergence for `γ ≥ 1`). -/
noncomputable def excessHi (μ ν : FinDist Y) (γ : ℝ) : ℝ := ∑ y, max (μ y - γ * ν y) 0

/-- The lower excess mass `∑ y, (γ ν y - μ y)⁺`. -/
noncomputable def excessLo (μ ν : FinDist Y) (γ : ℝ) : ℝ := ∑ y, max (γ * ν y - μ y) 0

/-- The upper layer integrand of log regret is integrable away from zero. -/
lemma excessHi_div_intervalIntegrable (μ ν : FinDist Y) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun γ => excessHi μ ν γ / γ) volume a b := by
  have : (fun γ => excessHi μ ν γ / γ) = ∑ y, fun γ : ℝ => max (μ y - γ * ν y) 0 / γ := by
    funext γ; simp [excessHi, Finset.sum_div]
  rw [this]
  exact IntervalIntegrable.sum _ fun y _ => layerHi_intervalIntegrable _ _ ha hab

/-- The lower layer integrand of log regret is integrable on `[0, ∞)`. -/
lemma excessLo_div_intervalIntegrable (μ ν : FinDist Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun γ => excessLo μ ν γ / γ) volume a b := by
  have : (fun γ => excessLo μ ν γ / γ) = ∑ y, fun γ : ℝ => max (γ * ν y - μ y) 0 / γ := by
    funext γ; simp [excessLo, Finset.sum_div]
  rw [this]
  exact IntervalIntegrable.sum _ fun y _ =>
    layerLo_intervalIntegrable (p := μ y) (q := ν y) (μ.nonneg y) ha hab

/-- **Integral representation of log regret.** If `μ ≤ M ν` pointwise with `1 ≤ M`,
log regret is the integral of the excess masses against `dγ / γ`. -/
theorem logRegret_eq_integral (μ ν : FinDist Y) {M : ℝ} (hM : 1 ≤ M)
    (hμν : ∀ y, μ y ≤ M * ν y) :
    logRegret μ ν = (∫ γ in (1 : ℝ)..M, excessHi μ ν γ / γ)
      + ∫ γ in (0 : ℝ)..1, excessLo μ ν γ / γ := by
  have hs : ∑ y, (μ y - ν y) = 0 := by
    rw [Finset.sum_sub_distrib, show (∑ y, μ y) = 1 from μ.sum_one,
      show (∑ y, ν y) = 1 from ν.sum_one, sub_self]
  have h1 : logRegret μ ν = ∑ y, (μ y * Real.log (μ y / ν y) - (μ y - ν y)) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]; rfl
  have hhi : (fun γ => excessHi μ ν γ / γ) = fun γ => ∑ y, max (μ y - γ * ν y) 0 / γ := by
    funext γ; simp [excessHi, Finset.sum_div]
  have hlo : (fun γ => excessLo μ ν γ / γ) = fun γ => ∑ y, max (γ * ν y - μ y) 0 / γ := by
    funext γ; simp [excessLo, Finset.sum_div]
  rw [h1, hhi, hlo, intervalIntegral.integral_finsetSum
      (fun y _ => layerHi_intervalIntegrable _ _ zero_lt_one hM),
    intervalIntegral.integral_finsetSum
      (fun y _ => layerLo_intervalIntegrable (p := μ y) (q := ν y) (μ.nonneg y) le_rfl zero_le_one),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ =>
    mul_log_sub_eq_integral (μ.nonneg y) (ν.nonneg y) hM (hμν y)

/-- The upper excess mass contracts by the Dobrushin coefficient for `γ ≥ 1`. -/
lemma excessHi_garble_le [Nonempty Y] (K : Y → FinDist Z) (μ ν : FinDist Y) {γ : ℝ}
    (hγ : 1 ≤ γ) : excessHi (garble K μ) (garble K ν) γ ≤ dobrushin K * excessHi μ ν γ := by
  have h := sum_max_garble_le_dobrushin K (fun y => μ y - γ * ν y) (by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show (∑ y, μ y) = 1 from μ.sum_one,
      show (∑ y, ν y) = 1 from ν.sum_one]
    linarith)
  have e : ∀ z, garble K μ z - γ * garble K ν z = ∑ y, (μ y - γ * ν y) * K y z := by
    intro z
    simp only [garble_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold excessHi
  simp only [e]
  exact h

/-- The lower excess mass contracts by the Dobrushin coefficient for `γ ≤ 1`. -/
lemma excessLo_garble_le [Nonempty Y] (K : Y → FinDist Z) (μ ν : FinDist Y) {γ : ℝ}
    (hγ : γ ≤ 1) : excessLo (garble K μ) (garble K ν) γ ≤ dobrushin K * excessLo μ ν γ := by
  have h := sum_max_garble_le_dobrushin K (fun y => γ * ν y - μ y) (by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show (∑ y, μ y) = 1 from μ.sum_one,
      show (∑ y, ν y) = 1 from ν.sum_one]
    linarith)
  have e : ∀ z, γ * garble K ν z - garble K μ z = ∑ y, (γ * ν y - μ y) * K y z := by
    intro z
    simp only [garble_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold excessLo
  simp only [e]
  exact h

/-- **Strong data processing for log regret with the Dobrushin coefficient**
(Cohen, Kemperman and Zbăganu). Under the support condition, garbling multiplies
log regret by at most the largest total variation distance between two rows. -/
theorem logRegret_garble_le_dobrushin [Nonempty Y] (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) ≤ dobrushin K * logRegret μ ν := by
  set M : ℝ := 1 + ∑ y, μ y / ν y with hMdef
  have hratio : ∀ y, 0 ≤ μ y / ν y := fun y => div_nonneg (μ.nonneg y) (ν.nonneg y)
  have hM : 1 ≤ M := by
    have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hratio y
    linarith
  have hμν : ∀ y, μ y ≤ M * ν y := by
    intro y
    by_cases hν : ν y = 0
    · rw [hsupp y hν, hν, mul_zero]
    · have hle : μ y / ν y ≤ M := by
        have := Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => hratio y)
          (Finset.mem_univ y)
        linarith
      have hνpos : 0 < ν y := lt_of_le_of_ne (ν.nonneg y) (Ne.symm hν)
      calc μ y = μ y / ν y * ν y := by field_simp
        _ ≤ M * ν y := mul_le_mul_of_nonneg_right hle hνpos.le
  have hK : ∀ z, garble K μ z ≤ M * garble K ν z := by
    intro z
    simp only [garble_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hμν y) ((K y).nonneg z)
  have hδ := dobrushin_nonneg K
  rw [logRegret_eq_integral _ _ hM hK, logRegret_eq_integral _ _ hM hμν, mul_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine add_le_add ?_ ?_
  · refine intervalIntegral.integral_mono_on hM
      (excessHi_div_intervalIntegrable _ _ zero_lt_one hM)
      ((excessHi_div_intervalIntegrable _ _ zero_lt_one hM).const_mul _) fun γ hγ => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (excessHi_garble_le K μ ν hγ.1) (by linarith [hγ.1])
  · refine intervalIntegral.integral_mono_on zero_le_one
      (excessLo_div_intervalIntegrable _ _ le_rfl zero_le_one)
      ((excessLo_div_intervalIntegrable _ _ le_rfl zero_le_one).const_mul _) fun γ hγ => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (excessLo_garble_le K μ ν hγ.2) hγ.1


/-- **Strong data processing for mutual information with the Dobrushin coefficient.**
At every prior, with no hypotheses. -/
theorem mutualInfo_garble_le_dobrushin [Nonempty Y] (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) ≤ dobrushin K * mutualInfo π P := by
  rw [mutualInfo_eq_sum, mutualInfo_eq_sum, signalMarginal_garble, Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hπ : π θ = 0
  · simp [hπ]
  · calc π θ * logRegret (garble K (P θ)) (garble K (signalMarginal π P))
        ≤ π θ * (dobrushin K * logRegret (P θ) (signalMarginal π P)) :=
          mul_le_mul_of_nonneg_left (logRegret_garble_le_dobrushin K _ _
            (signalMarginal_support hπ)) (π.nonneg θ)
      _ = dobrushin K * (π θ * logRegret (P θ) (signalMarginal π P)) := by ring

/-- The Dobrushin coefficient of the erasure channel on a set with two points is
`1 - ε`. -/
theorem dobrushin_erasure [DecidableEq Y] [Nontrivial Y] (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    dobrushin (erasure (Y := Y) ε h0 h1) = 1 - ε := by
  refine le_antisymm ?_ ?_
  · refine (dobrushin_le_doeblinCoeff _).trans ?_
    have := doeblinCoeff_le_of_minorization (isMinorization_erasure (Y := Y) ε h0 h1)
    rwa [sum_erasure_floor] at this
  · obtain ⟨y, y', hyy'⟩ := exists_pair_ne Y
    refine le_trans (le_of_eq ?_) (tv_le_dobrushin _ y y')
    unfold tv
    rw [Fintype.sum_option]
    simp only [erasure_none, sub_self, abs_zero, zero_add, erasure_some]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyy'.symm, Finset.mem_univ y'⟩)]
    rw [Finset.sum_eq_zero]
    · simp only [hyy', hyy'.symm, ↓reduceIte, add_zero, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr h1)]
      ring
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp [hx.1, hx.2]

/-- **Sharpness of the Dobrushin factor.** For the erasure channel, the least valid
log-regret contraction factor equals its Dobrushin coefficient, so
`logRegret_garble_le_dobrushin` cannot be improved as a function of the Dobrushin
coefficient alone. -/
theorem isLeast_logRegret_contraction_erasure_dobrushin [DecidableEq Y] [Nontrivial Y]
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsLeast {η : ℝ | ∀ μ ν : FinDist Y, (∀ y, ν y = 0 → μ y = 0) →
      logRegret (garble (erasure ε h0 h1) μ) (garble (erasure ε h0 h1) ν)
        ≤ η * logRegret μ ν} (dobrushin (erasure (Y := Y) ε h0 h1)) := by
  rw [dobrushin_erasure]
  exact isLeast_logRegret_contraction_erasure ε h0 h1

end MathEconLib.Probability.GarblingKernel
