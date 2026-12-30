/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.RationalInattention.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite logit response and mixed moments

For fixed reference action weights, an affine payoff perturbation differentiates
the expectation of any fixed statistic into its covariance with the perturbing
statistic. Zero reference masses are allowed. The own- and cross-price
derivatives specialize this to the conditional logit lottery, not an equilibrium
in which the reference weights also reoptimize.

The scalar tilted-moment identities are classical; see Rémy Degenne's
Mathlib/Probability/Moments/Tilted.lean at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Compare also the finite thermal mean derivative in
Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean at b0285e50.
We use Victor H. Aguiar's existing RI partition and tilt from #1245, and
native finite sums rather than importing a measure or a physical ensemble.
-/

@[expose] public noncomputable section

open MathEconLib.Probability
open scoped BigOperators

namespace MathEconLib.Choice.RI

variable {J : Type*} [Fintype J]

private def numerator (m : FinDist J) (v f : J → ℝ) : ℝ :=
  ∑ j, m.pmf j * Real.exp (v j) * f j

private theorem numerator_deriv (m : FinDist J) (v g f : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ numerator m (fun j ↦ v j + s * g j) f)
      (numerator m (fun j ↦ v j + t * g j) (fun j ↦ f j * g j)) t := by
  unfold numerator
  apply HasDerivAt.fun_sum
  intro j _
  have h : HasDerivAt (fun s : ℝ ↦ v j + s * g j) (g j) t := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id t).mul_const (g j)).const_add (v j)
  convert (h.exp.const_mul (m.pmf j)).mul_const (f j) using 1
  ring

private theorem partition_deriv_sum (m : FinDist J) (v g : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ partition m (fun j ↦ v j + s * g j))
      (numerator m (fun j ↦ v j + t * g j) g) t := by
  simpa only [numerator, partition, mul_one, one_mul] using
    (numerator_deriv m v g (fun _ ↦ 1) t)

private theorem expect_tilt_eq_div (m : FinDist J) (v f : J → ℝ) :
    (tilt m v).expect f = numerator m v f / partition m v := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  change (∑ j, (m.pmf j * Real.exp (v j) / partition m v) * f j) = _
  unfold numerator
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The gradient of the log partition along an affine payoff perturbation
is the expected perturbing statistic under the existing finite tilt. -/
theorem hasDerivAt_log_partition (m : FinDist J) (v g : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (partition m (fun j ↦ v j + s * g j)))
      ((tilt m (fun j ↦ v j + t * g j)).expect g) t := by
  rw [expect_tilt_eq_div]
  exact (partition_deriv_sum m v g t).log (partition_pos m _).ne'

/-- Exact mixed-observable response: the derivative equals the tilted covariance.
The reference lottery and both statistics are fixed. -/
theorem hasDerivAt_expect_tilt (m : FinDist J) (v g f : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (tilt m (fun j ↦ v j + s * g j)).expect f)
      ((tilt m (fun j ↦ v j + t * g j)).expect (fun j ↦ f j * g j) -
        (tilt m (fun j ↦ v j + t * g j)).expect f *
        (tilt m (fun j ↦ v j + t * g j)).expect g) t := by
  simp only [expect_tilt_eq_div]
  convert (numerator_deriv m v g f t).div (partition_deriv_sum m v g t)
      (partition_pos m _).ne' using 1
  field_simp [(partition_pos m (fun j ↦ v j + t * g j)).ne']

private theorem expect_centered_square (d : FinDist J) (g : J → ℝ) :
    d.expect (fun j ↦ (g j - d.expect g)^2) =
      d.expect (fun j ↦ g j * g j) - d.expect g * d.expect g := by
  have he : (fun j ↦ (g j - d.expect g)^2) =
      (fun j ↦ g j * g j - (2 * d.expect g) * g j + (d.expect g)^2) := by
    funext j
    ring
  rw [he]
  change d.expect ((fun j ↦ g j * g j) - (fun j ↦ (2 * d.expect g) * g j) +
    (fun _ ↦ (d.expect g)^2)) = _
  rw [d.expect_add]
  change d.expect (fun j ↦ g j * g j - (2 * d.expect g) * g j) +
    d.expect (fun _ ↦ (d.expect g)^2) = _
  rw [d.expect_sub, d.expect_const]
  have hs : d.expect (fun j ↦ (2 * d.expect g) * g j) =
      (2 * d.expect g) * d.expect g :=
    d.expect_smul _ _
  rw [hs]
  ring

/-- The slope of the tilted mean of its own statistic is its nonnegative variance. -/
theorem hasDerivAt_tilted_mean (m : FinDist J) (v g : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (tilt m (fun j ↦ v j + s * g j)).expect g)
      ((tilt m (fun j ↦ v j + t * g j)).expect
        (fun j ↦ (g j - (tilt m (fun k ↦ v k + t * g k)).expect g)^2)) t := by
  rw [expect_centered_square]
  exact hasDerivAt_expect_tilt m v g g t

/-- Variance is zero exactly for a statistic constant on positive-mass outcomes. -/
theorem tilted_variance_zero_iff (m : FinDist J) (v g : J → ℝ) :
    (tilt m v).expect (fun j ↦ (g j - (tilt m v).expect g)^2) = 0 ↔
      ∀ j, 0 < m.pmf j → g j = (tilt m v).expect g := by
  let d := tilt m v
  change d.expect (fun j ↦ (g j - d.expect g)^2) = 0 ↔
    ∀ j, 0 < m.pmf j → g j = d.expect g
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  have hn (j : J) (_ : j ∈ Finset.univ) :
      0 ≤ d.pmf j * (g j - d.expect g)^2 :=
    mul_nonneg (d.nonneg j) (sq_nonneg _)
  constructor
  · intro hz j hj
    have hp : 0 < d.pmf j :=
      div_pos (mul_pos hj (Real.exp_pos _)) (partition_pos m v)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz j (Finset.mem_univ _)
    have hs := (mul_eq_zero.mp hzero).resolve_left hp.ne'
    have hmul : (g j - d.expect g) * (g j - d.expect g) = 0 := by
      simpa only [pow_two] using hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).elim id id)
  · intro h
    apply Finset.sum_eq_zero
    intro j _
    by_cases hp : 0 < m.pmf j
    · simp only [h j hp, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    · have hz : m.pmf j = 0 := le_antisymm (le_of_not_gt hp) (m.nonneg j)
      have hd : d.pmf j = 0 := by
        change m.pmf j * Real.exp (v j) / partition m v = 0
        rw [hz, zero_mul, zero_div]
      rw [hd, zero_mul]

section Price

variable [DecidableEq J]

private theorem expect_indicator (d : FinDist J) (i : J) (c : ℝ) :
    d.expect (fun j ↦ if j = i then c else 0) = d.pmf i * c := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq J] in
/-- The derivative of an action share is its current share times the perturbation
of that action relative to the current mean perturbation. -/
theorem hasDerivAt_tilt_pmf (m : FinDist J) (v g : J → ℝ) (i : J) (t : ℝ) :
    HasDerivAt (fun s ↦ (tilt m (fun j ↦ v j + s * g j)).pmf i)
      ((tilt m (fun j ↦ v j + t * g j)).pmf i *
        (g i - (tilt m (fun j ↦ v j + t * g j)).expect g)) t := by
  classical
  have h := hasDerivAt_expect_tilt m v g (fun j ↦ if j = i then 1 else 0) t
  have he (d : FinDist J) :
      d.expect (fun j ↦ (if j = i then 1 else 0) * g j) = d.pmf i * g i := by
    rw [show (fun j ↦ (if j = i then 1 else 0) * g j) =
      (fun j ↦ if j = i then g i else 0) by
        funext j
        by_cases hj : j = i <;> simp [hj]]
    exact expect_indicator d i (g i)
  simp only [he, expect_indicator, mul_one] at h
  convert h using 1
  ring

/-- Raising the normalized price of action i reduces its own conditional share:
the slope is -p_i(1-p_i), strictly negative on the interior. -/
theorem hasDerivAt_own_price (m : FinDist J) (v : J → ℝ) (i : J) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (tilt m (fun j ↦ v j + s * (if j = i then -1 else 0))).pmf i)
      (-(tilt m (fun j ↦ v j + t * (if j = i then -1 else 0))).pmf i *
        (1 - (tilt m (fun j ↦ v j + t * (if j = i then -1 else 0))).pmf i)) t := by
  let g : J → ℝ := fun j ↦ if j = i then -1 else 0
  have h := hasDerivAt_tilt_pmf m v g i t
  have hgi : g i = -1 := by simp [g]
  have hg (d : FinDist J) : d.expect g = -d.pmf i := by
    simpa only [g, mul_neg, mul_one] using expect_indicator d i (-1)
  rw [hgi, hg] at h
  change HasDerivAt (fun s ↦ (tilt m (fun j ↦ v j + s * g j)).pmf i)
    (-(tilt m (fun j ↦ v j + t * g j)).pmf i *
      (1 - (tilt m (fun j ↦ v j + t * g j)).pmf i)) t
  convert h using 1
  ring

/-- Raising a different action's normalized price increases this conditional share
by the product of the two shares (zero if either action has zero mass). -/
theorem hasDerivAt_cross_price (m : FinDist J) (v : J → ℝ) {i j : J} (hij : i ≠ j)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (tilt m (fun k ↦ v k + s * (if k = j then -1 else 0))).pmf i)
      ((tilt m (fun k ↦ v k + t * (if k = j then -1 else 0))).pmf i *
        (tilt m (fun k ↦ v k + t * (if k = j then -1 else 0))).pmf j) t := by
  have h := hasDerivAt_tilt_pmf m v (fun k ↦ if k = j then -1 else 0) i t
  simpa only [ite_eq_right hij, expect_indicator, mul_neg, mul_one, zero_sub, neg_neg] using h

/-- A conditional share has strictly negative own-price derivative whenever
it is strictly between zero and one. This is a cross-observable negative
covariance example, contrasting with the nonnegative own-statistic response. -/
theorem own_price_deriv_neg (m : FinDist J) (v : J → ℝ) (i : J) (t : ℝ)
    (hp : 0 < (tilt m (fun j ↦ v j + t * (if j = i then -1 else 0))).pmf i)
    (h1 : (tilt m (fun j ↦ v j + t * (if j = i then -1 else 0))).pmf i < 1) :
    deriv (fun s ↦ (tilt m (fun j ↦ v j + s * (if j = i then -1 else 0))).pmf i) t < 0 := by
  rw [(hasDerivAt_own_price m v i t).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (sub_pos.mpr h1)

end Price

end MathEconLib.Choice.RI
