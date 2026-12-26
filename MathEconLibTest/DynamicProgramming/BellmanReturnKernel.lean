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
  let z : Fin 3 → ℝ := fun t ↦ if s = 2 then (if t = 2 then 2 else 1) else if t = s then 1 else 0
  have he : z = ((model feedback).replaceReward (fun t _ ↦ if t = s then 1 else 0)).policyValue
      (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a) half half_lt_one := by
    apply ((model feedback).replaceReward _).eq_policyValue _ half half_lt_one
    funext t
    cases feedback <;> fin_cases s <;> fin_cases a <;> fin_cases t <;>
      norm_num [FiniteMarkovDecisionProblem.policyOperator, FiniteMarkovDecisionProblem.objective,
        FiniteMarkovDecisionProblem.expectedContinuation, FiniteMarkovDecisionProblem.singleStatePolicy,
        FiniteMarkovDecisionProblem.replaceReward, model, baseline, destination, half, Fin.sum_univ_three, z]
  have hs := congrFun he s
  unfold FiniteMarkovDecisionProblem.singleStateResponse
  calc
    _ = z s := by
      convert hs.symm using 1
      apply congrArg (fun r : Fin 3 → Fin 3 → ℝ ↦ ((model feedback).replaceReward r).policyValue
        (FiniteMarkovDecisionProblem.singleStatePolicy baseline s a) half half_lt_one s)
      funext t _
      by_cases ht : t = s <;> simp [ht]
    _ = _ := by
      by_cases ht : s = 2 <;> simp [z, ht]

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

private def active : Finset (Fin 3) := {0, 1}

/-- In the feedback model, the reduced kernel has the exact off-diagonal
return discount: the very next state is the other working state. -/
private theorem feedback_return_half :
    (model true).returnKernel active half half_lt_one baseline 0 1 1 = (1 : ℝ) / 2 := by
  have hb : (model true).entryKernel active half half_lt_one baseline 1 1 = 1 := by
    classical
    unfold FiniteMarkovDecisionProblem.entryKernel
    rw [(model true).entryValue_boundary active half half_lt_one baseline _ (by decide)]
    simp
  have hc : (model true).expectedContinuation
      (fun x ↦ (model true).entryKernel active half half_lt_one baseline x 1) 0 1 =
      (model true).entryKernel active half half_lt_one baseline 1 1 := by
    unfold FiniteMarkovDecisionProblem.expectedContinuation
    change (∑ x : Fin 3, (if x = destination true 0 1 then 1 else 0) *
      (model true).entryKernel active half half_lt_one baseline x 1) = _
    norm_num [destination, Fin.sum_univ_three]
  rw [FiniteMarkovDecisionProblem.returnKernel, hc, hb]
  norm_num [half]

/-- The actual joint policy is represented by the compressed equations. -/
private theorem joint_compressed :
    ∀ s ∈ active, jointValue true s =
      (model true).singleStateImprovement half half_lt_one baseline s (joint s) /
      (model true).singleStateResponse half half_lt_one baseline s (joint s) s +
      ∑ t, (model true).returnKernel active half half_lt_one baseline s (joint s) t *
        jointValue true t := by
  -- Use an intervention whose action at the background exit is unchanged.
  let σ : Fin 3 → Fin 3 := fun s ↦ if s ∈ active then 1 else baseline s
  -- The joint value is unaffected by the action at that absorbing exit.
  have hv : (model true).policyValue σ half half_lt_one = jointValue true := by
    symm
    apply (model true).eq_policyValue σ half half_lt_one
    funext t
    fin_cases t <;> norm_num [FiniteMarkovDecisionProblem.policyOperator,
      FiniteMarkovDecisionProblem.objective, FiniteMarkovDecisionProblem.expectedContinuation,
      model, reward, destination, half, Fin.sum_univ_three, σ, active, baseline, jointValue]
  have hσ : ∀ s ∉ active, σ s = baseline s := by
    intro s hs
    simp [σ, hs]
  have hf := ((model true).relativeValue_eq_entryValue_iff active half half_lt_one
      baseline σ hσ _).mp
    ((model true).relativeValue_eq_entryValue active half half_lt_one baseline σ hσ)
  rw [hv, baseline_zero] at hf
  intro s hs
  have h := hf s hs
  simpa [σ, hs, joint] using h

#print axioms feedback_return_half
#print axioms joint_compressed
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
