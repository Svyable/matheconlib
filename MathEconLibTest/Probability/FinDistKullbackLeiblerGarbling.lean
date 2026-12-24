/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.KullbackLeiblerGarbling
import Mathlib.Tactic.NormNum

/-!
# Exact finite garbling loss regressions

A constant kernel erases even infinite divergence; support failure is not charged as zero at
the input. The public theorem still gives a correct divergence inequality.
-/

open MathEconLib.Probability
open scoped ENNReal

example (p q : FinDist Bool) (K : Bool → FinDist Bool) :
    FinDist.klDiv (FinDist.finMixture p K) (FinDist.finMixture q K) ≤
      FinDist.klDiv p q :=
  FinDist.klDiv_finMixture_le p q K

example :
    FinDist.klDiv (FinDist.finMixture (FinDist.pure true) (fun _ ↦ FinDist.pure false))
      (FinDist.finMixture (FinDist.pure false) (fun _ ↦ FinDist.pure false)) = 0 := by
  rw [FinDist.finMixture_pure_left, FinDist.finMixture_pure_left, FinDist.klDiv_self]

example : FinDist.klDiv (FinDist.pure true) (FinDist.pure false) = ⊤ := by
  apply FinDist.klDiv_of_not_support_subset
  intro h
  have hc : true ∈ (FinDist.pure false : FinDist Bool).support :=
    h (by rw [FinDist.support_pure]; exact Finset.mem_singleton_self _)
  rw [FinDist.support_pure, Finset.mem_singleton] at hc
  cases hc

#print axioms FinDist.garblingPosterior_pmf_of_pos
#print axioms FinDist.garblingPosterior_mass
#print axioms FinDist.support_subset_swap_iff
#print axioms FinDist.klDiv_swap
#print axioms FinDist.klDiv_garbling_decomposition
#print axioms FinDist.klDiv_finMixture_le

/-- Constant garbling strictly loses finite information when the two priors differ. -/
example :
    FinDist.klDiv (FinDist.finMixture (FinDist.pure true) (fun _ ↦ FinDist.pure false))
      (FinDist.finMixture (FinDist.uniform : FinDist Bool) (fun _ ↦ FinDist.pure false)) <
        FinDist.klDiv (FinDist.pure true) (FinDist.uniform : FinDist Bool) := by
  have hconst : FinDist.finMixture (FinDist.uniform : FinDist Bool)
      (fun _ ↦ FinDist.pure false) = FinDist.pure false := by
    apply FinDist.ext
    intro a
    rw [FinDist.finMixture_pmf, ← Finset.sum_mul, FinDist.sum_one, one_mul]
  rw [FinDist.finMixture_pure_left, hconst, FinDist.klDiv_self]
  apply lt_of_le_of_ne bot_le
  intro he
  have h' := (FinDist.klDiv_eq_zero_iff _ _).1 he.symm
  have hh := congrArg (fun d : FinDist Bool ↦ d.pmf false) h'
  rw [FinDist.pure_pmf_of_ne (by decide : true ≠ false), FinDist.uniform_pmf] at hh
  norm_num at hh

example (p q : FinDist Bool) (K : Bool → FinDist Bool)
    (h : p.support ⊆ q.support) :
    FinDist.klDiv (FinDist.finMixture p K) (FinDist.finMixture q K) = FinDist.klDiv p q ↔
      ∀ b ∈ (FinDist.finMixture p K).support,
        FinDist.garblingPosterior p K b = FinDist.garblingPosterior q K b :=
  FinDist.klDiv_finMixture_eq_iff p q K h

#print axioms FinDist.garbling_support
#print axioms FinDist.klDivReal_garbling_decomposition
#print axioms FinDist.klDiv_finMixture_eq_iff
