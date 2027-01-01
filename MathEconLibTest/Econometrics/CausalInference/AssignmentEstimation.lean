/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.CausalInference.AssignmentEstimation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum

/-! # Three-arm paired employment and earnings control

Two assignment arms share the designated exposure and a third does not.
Employment and earnings are encoded as an element of the real product module.
Without exposure sufficiency, concentrating on either of the two eligible arms
changes the design-conditional estimand. This example is entirely synthetic.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.CausalInference
open MathEconLib.CausalInference.AssignmentEstimation

namespace MathEconLibTest.AssignmentEstimation

def exposure (a : Fin 3) (_ : Unit) : Bool := decide (a ≠ 2)

def paired (r : Bool) (_ : Unit) : ℝ × ℝ :=
  if r then (1, 12) else (0, 4)

def varying (a : Fin 3) (_ : Unit) : ℝ × ℝ :=
  if a = 0 then (1, 12) else if a = 1 then (0, 4) else (1, 20)

private theorem uniform_positive (i : Unit) :
    0 < (FinDist.uniform (α := Fin 3)).probEvent {a | exposure a i = true} := by
  norm_num [FinDist.probEvent_eq_sum_ite, FinDist.uniform_apply, exposure, Fin.sum_univ_succ]

/-- Native module-valued HT yields the fixed exposure response under a three-arm design. -/
theorem paired_uniform :
    (FinDist.uniform (α := Fin 3)).expect
      (eventHT FinDist.uniform (fun i : Unit ↦ {a | exposure a i = true})
        (PotentialResponse.comp paired exposure)) = ((1 : ℝ), (12 : ℝ)) := by
  have h := expect_exposureHT_fixed (FinDist.uniform (α := Fin 3)) exposure
    (fun _ ↦ true) (PotentialResponse.comp paired exposure)
    (PotentialResponse.comp paired exposure) paired uniform_positive
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  simpa [paired] using h

private theorem pure_zero_event (i : Unit) :
    (FinDist.pure (0 : Fin 3)).probEvent {a | exposure a i = true} = 1 := by
  norm_num [FinDist.probEvent_eq_sum_ite, ← FinDist.pmf_eq_coe, FinDist.pure_pmf,
    exposure, Fin.sum_univ_succ]

private theorem pure_one_event (i : Unit) :
    (FinDist.pure (1 : Fin 3)).probEvent {a | exposure a i = true} = 1 := by
  norm_num [FinDist.probEvent_eq_sum_ite, ← FinDist.pmf_eq_coe, FinDist.pure_pmf,
    exposure, Fin.sum_univ_succ]

/-- Without exposure sufficiency the same event has different target means under two
valid designs. The actual event-weighted recorded totals differ. -/
theorem design_dependence :
    (FinDist.pure (0 : Fin 3)).expect
      (eventHT (FinDist.pure 0) (fun i : Unit ↦ {a | exposure a i = true}) varying) =
        ((1 : ℝ), (12 : ℝ)) ∧
    (FinDist.pure (1 : Fin 3)).expect
      (eventHT (FinDist.pure 1) (fun i : Unit ↦ {a | exposure a i = true}) varying) =
        ((0 : ℝ), (4 : ℝ)) := by
  constructor
  · rw [FinDist.expect_pure]
    norm_num [eventHT, pure_zero_event, exposure, varying]
  · rw [FinDist.expect_pure]
    norm_num [eventHT, pure_one_event, exposure, varying]

/-- The common exposure label fails to preserve the two eligible responses. -/
theorem exposure_not_sufficient :
    exposure 0 () = exposure 1 () ∧ varying 0 () ≠ varying 1 () := by
  norm_num [exposure, varying]

end MathEconLibTest.AssignmentEstimation
