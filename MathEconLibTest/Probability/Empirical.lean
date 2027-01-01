/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.EmpiricalSharp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Histogram compression of finite samples
-/

open MathEconLib.Probability FinDist.Empirical

namespace MathEconLibTest.Probability.Empirical

variable {α : Type*} [Fintype α] [DecidableEq α]

example (n : ℕ) (p : FinDist α) :
    FinDist.finMixture (compress (iid n p)) reconstruct = iid n p :=
  reconstruct_iid n p

example (p : FinDist α) : FinDist.finMixture (compress (iid 0 p)) reconstruct = iid 0 p :=
  reconstruct_iid 0 p

example : Fintype.card (Sym (Fin 3) 4) = 15 := by
  rw [card_histogram, Fintype.card_fin]
  decide

example [Nonempty α] {n : ℕ} {M : Type*} [Fintype M]
    (E : (Fin n → α) → FinDist M) (D : M → FinDist (Fin n → α))
    (h : ∀ p : FinDist α, (∀ a, 0 < p.pmf a) →
      FinDist.finMixture (FinDist.finMixture (iid n p) E) D = iid n p) :
    (n + Fintype.card α - 1).choose (Fintype.card α - 1) ≤ Fintype.card M :=
  card_le_of_fullSupport_reconstruction E D h

/-- Two markets have one certain sale each, at opposite dates. -/
public def salesPath (early : Bool) (i : Fin 2) : Bool := if i = 0 then early else !early

/-- Both states give exactly the same report. -/
public theorem salesPath_same_counts :
    histogram (salesPath false) = histogram (salesPath true) := by
  apply histogram_eq_iff.mpr
  have h : salesPath false = salesPath true ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [salesPath]
  rw [h, letterCount_comp_perm]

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

/-- No fixed reverse channel recovers both orders of a certain sale on opposite dates. -/
public theorem timing_not_recoverable :
    ¬ ∃ D : Sym Bool 2 → FinDist (Fin 2 → Bool), ∀ θ : Bool,
      FinDist.finMixture (compress (FinDist.pure (salesPath θ))) D =
        FinDist.pure (salesPath θ) := by
  rintro ⟨D, h⟩
  have he : compress (FinDist.pure (salesPath false)) =
      compress (FinDist.pure (salesPath true)) := by
    simp only [compress, FinDist.finMixture_pure_left, salesPath_same_counts]
  have hf := h false
  rw [he, h true] at hf
  have hn : salesPath true ≠ salesPath false := by
    intro hs
    have h0 := congrFun hs 0
    simp [salesPath] at h0
  have heq := congrArg (fun d : FinDist (Fin 2 → Bool) ↦ d.pmf (salesPath false)) hf
  change (FinDist.pure (salesPath true)).pmf (salesPath false) =
    (FinDist.pure (salesPath false)).pmf (salesPath false) at heq
  rw [FinDist.pure_pmf_of_ne hn, FinDist.pure_pmf_self] at heq
  exact zero_ne_one heq

end MathEconLibTest.Probability.Empirical
