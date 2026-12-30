/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.EmpiricalExperiment
public import MathEconLib.Probability.FinDist.EmpiricalSharp

/-!
# Stocking a single unit after observing purchase signals

A retailer observes `n` conditionally IID sale indicators before deciding whether to stock one
unit for the next customer. In state `θ` the next purchase has the same probability as a pilot
sale. Stocking incurs the cost even on a missed sale. The count of pilot purchases preserves
optimal expected profit for every prior and price. For contrast, when a sale in the first
period and a sale in the second identify different markets, counts lose that distinction.
-/

@[expose] public section

namespace MathEconLibExamples.Decision.DemandSignals

open MathEconLib.Decision MathEconLib.Probability FinDist.Empirical

variable {Θ : Type*}

/-- Expected profit conditional on the market state, with zero salvage value. -/
noncomputable def profit (q : Θ → FinDist Bool) (price cost : ℝ) (θ : Θ) (stock : Bool) : ℝ :=
  if stock then price * (q θ).pmf true - cost else 0

/-- A retailer can discard the order of the pilot sales without reducing the value of stocking. -/
theorem sales_count_value [Fintype Θ] (n : ℕ) (q : Θ → FinDist Bool)
    (prior : FinDist Θ) (price cost : ℝ) :
    experimentValue prior.pmf (empiricalExperiment n q) (profit q price cost) =
      experimentValue prior.pmf (orderedExperiment n q) (profit q price cost) :=
  empirical_value_eq n q prior.pmf _

/-- The sales-count report has exactly `n + 1` possible messages. -/
theorem sales_count_card (n : ℕ) : Fintype.card (Sym Bool n) = n + 1 := by
  rw [card_histogram, Fintype.card_bool]
  simp

/-- If every strictly positive sale law must be reconstructed, this message count is optimal. -/
theorem sales_count_minimal {n : ℕ} {M : Type*} [Fintype M] (E : (Fin n → Bool) → FinDist M)
    (D : M → FinDist (Fin n → Bool))
    (h : ∀ p : FinDist Bool, (∀ a, 0 < p.pmf a) →
      FinDist.finMixture (FinDist.finMixture (iid n p) E) D = iid n p) :
    n + 1 ≤ Fintype.card M := by
  rw [← sales_count_card n, card_histogram]
  exact card_le_of_fullSupport_reconstruction E D h

/-- Two markets have one certain sale each, at opposite dates. -/
def salesPath (early : Bool) (i : Fin 2) : Bool := if i = 0 then early else !early

/-- Both states give exactly the same report. -/
theorem salesPath_same_counts : histogram (salesPath false) = histogram (salesPath true) := by
  apply histogram_eq_iff.mpr
  have h : salesPath false = salesPath true ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [salesPath]
  rw [h, letterCount_comp_perm]

/-- These two independent but non-identically distributed observations cannot be recovered
by *any* common decoder. The ordered signal identifies the state and the report is constant. -/
theorem timing_not_recoverable :
    ¬ IsGarbling
      (FiniteExperiment.ofFinDist (fun θ ↦ compress (FinDist.pure (salesPath θ))))
      (FiniteExperiment.ofFinDist (fun θ ↦ FinDist.pure (salesPath θ))) := by
  rintro ⟨K, _, _, h⟩
  have he : compress (FinDist.pure (salesPath false)) =
      compress (FinDist.pure (salesPath true)) := by
    simp only [compress, FinDist.finMixture_pure_left, salesPath_same_counts]
  have hf := h false (salesPath false)
  have ht := h true (salesPath false)
  simp only [FiniteExperiment.ofFinDist, he] at hf ht
  have hn : salesPath true ≠ salesPath false := by
    intro hs
    have h0 := congrFun hs 0
    simp [salesPath] at h0
  have heq := hf.trans ht.symm
  rw [FinDist.pure_pmf_self, FinDist.pure_pmf_of_ne hn] at heq
  exact one_ne_zero heq

end MathEconLibExamples.Decision.DemandSignals
