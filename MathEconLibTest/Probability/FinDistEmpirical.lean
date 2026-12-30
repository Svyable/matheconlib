/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.DemandSignals
import Mathlib.Algebra.BigOperators.Fin

/-!
# Public interface and boundary checks for empirical reports
-/

open MathEconLib.Probability FinDist.Empirical
open MathEconLibExamples.Decision.DemandSignals

namespace MathEconLibTest.Probability.FinDistEmpirical

variable {α : Type*} [Fintype α] [DecidableEq α]

example (n : ℕ) (p : FinDist α) :
    FinDist.finMixture (compress (iid n p)) reconstruct = iid n p :=
  reconstruct_iid n p

example (p : FinDist α) : FinDist.finMixture (compress (iid 0 p)) reconstruct = iid 0 p :=
  reconstruct_iid 0 p

example : Fintype.card (Sym (Fin 3) 4) = 15 := by
  rw [card_histogram, Fintype.card_fin]
  decide

/-- A zero-probability letter keeps zero probability under the round trip. -/
public theorem impossible_sale :
    (FinDist.finMixture (compress (iid 2 (FinDist.pure false))) reconstruct).pmf
      (salesPath true) = 0 := by
  rw [reconstruct_iid, iid_pmf, Fin.prod_univ_two]
  rw [FinDist.pure_pmf_of_ne (by decide), zero_mul]

/-- Even at a null report the reverse row has mass one, supported on its own fiber. -/
public theorem null_report :
    (compress (iid 2 (FinDist.pure false))).pmf (histogram (salesPath true)) = 0 ∧
      (∑ w ∈ fiber (histogram (salesPath true)),
        (reconstruct (histogram (salesPath true))).pmf w) = 1 := by
  constructor
  · have h := impossible_sale
    rw [reconstructed_pmf] at h
    have hc : ((fiber (histogram (salesPath true))).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (fiber_nonempty _)).ne'
    exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero hc)
  · rw [← (reconstruct (histogram (salesPath true))).sum_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [reconstruct_pmf, ite_eq_right hw]

end MathEconLibTest.Probability.FinDistEmpirical
