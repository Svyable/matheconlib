/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.CenteredPoisson
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Periodic chain sharpness and dropped-assumption controls. -/

open MathEconLib.Probability FinDist

namespace MathEconLibTest.CenteredPoisson

public noncomputable def fair : FinDist Bool :=
  ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, by norm_num [Fintype.sum_bool]⟩

private theorem fair_pmf (i : Bool) : fair.pmf i = 1/2 := rfl

public noncomputable def flip (i : Bool) : FinDist Bool := FinDist.pure (!i)

private theorem fair_expect (f : Bool → ℝ) : fair.expect f = (f false + f true)/2 := by
  rw [expect_eq_sum, Fintype.sum_bool]
  simp only [fair_pmf, smul_eq_mul]
  ring

public theorem periodic_coercive : CenteredCoercive fair flip 2 := by
  intro f hf
  rw [fair_expect] at hf
  rw [fair_expect, fair_expect]
  simp only [flip, expect_pure, Bool.not_false, Bool.not_true]
  have he : f true = -f false := by linarith
  rw [he]
  ring_nf
  exact le_rfl

public theorem periodic_stationary : finMixture fair flip = fair := by
  apply FinDist.ext
  intro i
  rw [finMixture_pmf, Fintype.sum_bool]
  cases i <;> simp [fair_pmf, flip] <;> norm_num

public theorem periodic_reversible :
    ∀ i j, fair.pmf i * (flip i).pmf j = fair.pmf j * (flip j).pmf i := by
  intro i j
  cases i <;> cases j <;> simp [fair, flip, pure_pmf]

public theorem periodic_unique_gain (r : Bool → ℝ) :
    ∃ v : Bool → ℝ, fair.expect v = 0 ∧
      ∀ i, r i + ((flip i).expect v - v i) = fair.expect r := by
  exact exists_centered_poisson_of_coercive periodic_stationary (fun i ↦ by rw [fair_pmf]; norm_num)
    (by norm_num) periodic_coercive periodic_reversible r

public def signed (i : Bool) : ℝ := if i then 1 else -1

/-- Unit centered error has residual magnitude two in the period-two chain. -/
public theorem periodic_sharp :
    fair.expect (fun i ↦ signed i ^ 2) = 1 ∧
      fair.expect (fun i ↦ ((flip i).expect signed - signed i) ^ 2) = 4 ∧
      fair.expect signed = 0 := by
  simp [fair_expect, signed, flip, expect_pure] <;> norm_num

/-- The same centered value has zero residual for the identity chain. -/
public theorem zero_coercivity_control :
    fair.expect signed = 0 ∧ fair.expect (fun i ↦ signed i ^ 2) = 1 ∧
      fair.expect (fun i ↦ ((FinDist.pure i).expect signed - signed i) ^ 2) = 0 := by
  simp [fair_expect, signed, expect_pure] <;> norm_num

/-- Without centering, even the coercive periodic chain leaves constants invisible. -/
public theorem noncentered_control :
    fair.expect (fun _ ↦ (1:ℝ)^2) = 1 ∧
      fair.expect (fun i ↦ ( (flip i).expect (fun _ ↦ (1:ℝ)) - 1)^2) = 0 := by
  norm_num [expect_const]

/-- A point law alternates between distinct states instead of mixing. -/
public theorem periodic_law_control :
    finMixture (FinDist.pure false) flip = FinDist.pure true ∧
      finMixture (FinDist.pure true) flip = FinDist.pure false ∧
      (FinDist.pure true : FinDist Bool) ≠ FinDist.pure false := by
  constructor
  · apply FinDist.ext
    intro i
    rw [finMixture_pmf, Fintype.sum_bool]
    cases i <;> simp [flip]
  constructor
  · apply FinDist.ext
    intro i
    rw [finMixture_pmf, Fintype.sum_bool]
    cases i <;> simp [flip]
  · intro h
    have hh := congrArg (fun d : FinDist Bool ↦ d.pmf true) h
    simp at hh

end MathEconLibTest.CenteredPoisson
