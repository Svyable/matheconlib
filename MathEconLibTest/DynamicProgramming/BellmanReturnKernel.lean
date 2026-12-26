/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.BellmanReturnKernel

private def destination (feedback : Bool) (s a : Fin 3) : Fin 3 :=
  if s = 2 ∨ a = 0 ∨ feedback = false then 2 else if s = 0 then 1 else 0

private def reward (s a : Fin 3) : ℝ :=
  if s = 2 ∨ a = 0 then 0 else 1

private def model (feedback : Bool) : FiniteMarkovDecisionProblem (Fin 3) (Fin 3) where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨0, Finset.mem_univ _⟩
  reward := reward
  transitionProb := fun s a t ↦ if t = destination feedback s a then 1 else 0
  transitionProb_nonneg := by
    intro s a t
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    simp

private noncomputable def half : ℝ≥0 := 1 / 2
private theorem half_lt_one : half < 1 := by norm_num [half]
private def baseline (_ : Fin 3) : Fin 3 := 0
private def joint (_ : Fin 3) : Fin 3 := 1
private def singletonValue (s a t : Fin 3) : ℝ := if t = s then reward s a else 0
private def jointValue (feedback : Bool) (s : Fin 3) : ℝ :=
  if s = 2 then 0 else if feedback then 2 else 1

private theorem baseline_zero (feedback : Bool) :
    (model feedback).policyValue baseline half half_lt_one = 0 := by
  symm
  apply (model feedback).eq_policyValue _ half half_lt_one
  funext t
  simp [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
    FiniteMarkovDecisionProblem.expectedContinuation, model, reward, baseline]

private theorem singleton_exact (feedback : Bool) (s a : Fin 3) :
    (model feedback).policyValue (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a)
      half half_lt_one = singletonValue s a := by
  symm
  apply (model feedback).eq_policyValue _ half half_lt_one
  funext t
  cases feedback <;> fin_cases s <;> fin_cases a <;> fin_cases t <;>
    norm_num [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.singleStatePolicy,
      model, reward, baseline, singletonValue, destination, half, Fin.sum_univ_three]

private theorem response_exact (feedback : Bool) (s a : Fin 3) :
    (model feedback).singleStateResponse half half_lt_one baseline s a s =
      if s = 2 then 2 else 1 := by
  classical
  let z : Fin 3 → ℝ := fun t ↦ if s = 2 then 2 else if t = s then 1 else 0
  have he : z = ((model feedback).replaceReward (fun t _ ↦ if t = s then 1 else 0)).policyValue
      (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a) half half_lt_one := by
    apply ((model feedback).replaceReward _).eq_policyValue _ half half_lt_one
    funext t
    cases feedback <;> fin_cases s <;> fin_cases a <;> fin_cases t <;>
      norm_num [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
        FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.singleStatePolicy,
        FiniteMarkovDecisionProblem.replaceReward, model, baseline, destination, half, Fin.sum_univ_three, z]
  change _ = _
  rw [FiniteMarkovDecisionProblem.singleStateResponse, ← he]
  by_cases hs : s = 2 <;> simp [z, hs]

private theorem joint_exact (feedback : Bool) :
    (model feedback).policyValue joint half half_lt_one = jointValue feedback := by
  symm
  apply (model feedback).eq_policyValue _ half half_lt_one
  funext t
  cases feedback <;> fin_cases t <;>
    norm_num [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
      FiniteMarkovDecisionProblem.expectedContinuation, model, reward, joint, jointValue,
      destination, half, Fin.sum_univ_three]

/-- Even observing all starting states of every singleton experiment does
not identify the value of simultaneous overrides when dynamics may differ. -/
private theorem full_singleton_readouts_equal :
    ∀ s a : Fin 3, (fun t ↦
      (model false).policyValue (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a)
        half half_lt_one t - (model false).policyValue baseline half half_lt_one t) =
      (fun t ↦
      (model true).policyValue (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a)
        half half_lt_one t - (model true).policyValue baseline half half_lt_one t) := by
  intro s a
  rw [singleton_exact, singleton_exact, baseline_zero, baseline_zero]

/-- The loop doubles value at discount 1/2. -/
private theorem joint_readouts_differ :
    (model false).policyValue joint half half_lt_one 0 = 1 ∧
      (model true).policyValue joint half half_lt_one 0 = 2 := by
  rw [joint_exact, joint_exact]
  norm_num [jointValue]

#print axioms FiniteMarkovDecisionProblem.entryValue_eq_sum
#print axioms FiniteMarkovDecisionProblem.returnKernel_sum_le_discount
#print axioms FiniteMarkovDecisionProblem.returnKernel_nonneg
#print axioms FiniteMarkovDecisionProblem.returnKernel_zero_of_not_mem
#print axioms FiniteMarkovDecisionProblem.relativeValue_eq_entryValue_iff
#print axioms FiniteMarkovDecisionProblem.relativeValue_eq_entryValue
#print axioms full_singleton_readouts_equal
#print axioms joint_readouts_differ
#print axioms response_exact

end MathEconLibTest.BellmanReturnKernel
