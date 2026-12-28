/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.CausalInference.ResponseMomentBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# Binary response-law sharpness

Both assigned regimes occur with probability one-half, and every recorded
outcome is zero. The missing potential response can be zero or one.
Without an assignment restriction the mean effect can be either -1/2 or +1/2.
-/

set_option linter.privateModule false

open MathEconLib.CausalInference MathEconLib.Probability

namespace MathEconLibTest.ResponseMomentBounds

private def a (i : Fin 4) : Bool := i < 2
private def Y : PotentialResponse Bool (Fin 4) ℝ :=
  fun t i => if t then (if i = 3 then 1 else 0) else (if i = 1 then 1 else 0)

private def m (i : Fin 4) : ℝ := if a i then 1 else 0
private def c (i : Fin 4) : ℝ := Y true i - Y false i

private noncomputable def dmax : FinDist (Fin 4) :=
  ⟨![(1 : ℝ) / 2, 0, 0, 1 / 2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

private noncomputable def dmin : FinDist (Fin 4) :=
  ⟨![(0 : ℝ), 1 / 2, 1 / 2, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

/-- Actual recorded responses vanish in both assigned regimes for every type. -/
theorem recorded_zero (i : Fin 4) : Y.select a i = 0 := by
  fin_cases i <;> norm_num [PotentialResponse.select, Y, a]

/-- Attaining response laws share the treatment margin and every observed
outcome is zero, but the mean treatment effects are opposite. -/
theorem endpoint_laws :
    dmin.expect m = 1 / 2 ∧ dmax.expect m = 1 / 2 ∧
      dmin.expect c = -(1 / 2) ∧ dmax.expect c = 1 / 2 := by
  have hmin (i : Fin 4) : dmin.pmf i = (![0, 1 / 2, 1 / 2, 0] : Fin 4 → ℝ) i := rfl
  have hmax (i : Fin 4) : dmax.pmf i = (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) i := rfl
  simp only [FinDist.expect, hmin, hmax, smul_eq_mul]
  norm_num [m, c, a, Y, Fin.sum_univ_succ]

/-- The lower and upper affine moment certificates are exact: no other
law with the same treatment margin achieves a value outside these endpoints. -/
theorem sharp_binary_interval (e : FinDist (Fin 4)) (he : e.expect m = 1 / 2) :
    -(1 / 2) ≤ e.expect c ∧ e.expect c ≤ 1 / 2 := by
  have hl := e.expect_mono (fun i => 0 - m i) c (by
    intro i
    fin_cases i <;> norm_num [c, Y, m, a])
  have hu := e.expect_mono c (fun i => 1 - m i) (by
    intro i
    fin_cases i <;> norm_num [c, Y, m, a])
  rw [FinDist.expect_sub, FinDist.expect_const, he] at hl hu
  exact ⟨by linarith, by linarith⟩

end MathEconLibTest.ResponseMomentBounds

#print axioms MathEconLib.CausalInference.exists_sharp_moment_upper
#print axioms MathEconLib.CausalInference.exists_sharp_moment_lower
#print axioms MathEconLib.CausalInference.exists_sharp_treatment_effect_upper
#print axioms MathEconLibTest.ResponseMomentBounds.recorded_zero
#print axioms MathEconLibTest.ResponseMomentBounds.endpoint_laws
#print axioms MathEconLibTest.ResponseMomentBounds.sharp_binary_interval
