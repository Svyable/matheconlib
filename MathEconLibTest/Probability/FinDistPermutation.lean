/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! # Public-import pins for the shared permutation design

The finite population (0,1,2) and one treated slot are the same first EC3/PO5
experiment used in Tetsuya's review sketch. The estimator and test inversion
will be separate causal and statistical clients.
-/

set_option linter.privateModule false

open Finset MathEconLib.Probability.FinDist MathEconLib.Probability.FinDist.Permutation

section Interface

variable {I : Type*} [Fintype I] [DecidableEq I]

example [Nonempty I] (i : I) :
    (uniform (α := Equiv.Perm I)).map (fun π ↦ π i) = (uniform (α := I)) :=
  slot_marginal i

example [Nonempty I] (s : Finset I) (i : I) :
    (uniform (α := Equiv.Perm I)).probEvent {π | decide (π.symm i ∈ s) = true} =
      s.card / Fintype.card I :=
  prob_slot s i

example [Nonempty I] {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : I → V) (i : I) :
    (uniform (α := Equiv.Perm I)).expect (fun π ↦ f (π i)) =
      (uniform (α := I)).expect f :=
  expect_slot f i

example [Nonempty I] (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) :
    uniform.expect (sampleMean s x) = (∑ i, x i) / Fintype.card I :=
  sampleMean_unbiased s hs x

-- No new Nonempty hypothesis on the reviewed moment interfaces.
example (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty)
    (x y : I → ℝ) (hn : 1 < Fintype.card I) :
    uniform.expect (fun π ↦ meanError s x π * meanError t y π) =
      ((s ∩ t).card / ((s.card : ℝ) * t.card) - 1 / (Fintype.card I : ℝ)) * popCov x y :=
  covariance_means s t hs ht x y hn

example (s : Finset I) (hs : 1 < s.card) (x : I → ℝ) :
    uniform.expect (sampleVariance s x) = popCov x x :=
  sampleVariance_unbiased s hs x

end Interface

private def gain (i : Fin 3) : ℝ := i.val

example : (uniform (α := Equiv.Perm (Fin 3))).probEvent
    {π | decide (π.symm 2 ∈ ({0} : Finset (Fin 3))) = true} = 1 / 3 := by
  rw [prob_slot]
  norm_num

example : uniform.expect (sampleMean ({0} : Finset (Fin 3)) gain) = 1 := by
  rw [sampleMean_unbiased _ (by decide)]
  norm_num [gain, Fin.sum_univ_succ]

example : uniform.expect (fun π ↦ meanError ({0} : Finset (Fin 3)) gain π ^ 2) = 2 / 3 := by
  rw [variance_mean _ (by decide) _ (by decide)]
  norm_num [popCov, centered, gain, Fin.sum_univ_succ]

-- Empty slots have probability zero; a one-slot variance estimator cannot be
-- declared unbiased in this nonconstant population.
example : (uniform (α := Equiv.Perm (Fin 3))).probEvent
    {π | decide (π.symm 2 ∈ (∅ : Finset (Fin 3))) = true} = 0 := by
  rw [prob_slot]
  norm_num

example : sampleVariance ({0} : Finset (Fin 3)) gain 1 = 0 := by
  simp [sampleVariance]

example : popCov gain gain = 1 := by
  norm_num [popCov, centered, gain, Fin.sum_univ_succ]

-- A two-slot sample does use the Bessel-corrected theorem.
example : uniform.expect (sampleVariance ({0, 1} : Finset (Fin 3)) gain) = 1 := by
  rw [sampleVariance_unbiased _ (by decide)]
  norm_num [popCov, centered, gain, Fin.sum_univ_succ]
