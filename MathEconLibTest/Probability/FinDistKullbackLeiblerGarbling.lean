/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.KullbackLeiblerGarbling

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
