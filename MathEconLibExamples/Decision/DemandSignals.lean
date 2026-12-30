/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.EmpiricalSharp
public import MathEconLib.Probability.FinDist.Expect

/-!
# Stocking a single unit after observing purchase signals

A retailer observes `n` conditionally IID sale indicators before deciding whether to stock one
unit for the next customer. The next purchase has the same probability as a pilot sale. Stocking
incurs the cost even on a missed sale. Any randomized stocking rule based on the ordered pilot
sales can be replaced by one that sees only their count, with the same action law and the same
expected profit at every sale probability. The replacement does not depend on that probability.

For contrast, when a sale in the first period and a sale in the second identify different markets,
counts lose the distinction and no common decoder restores it.
-/

@[expose] public section

namespace MathEconLibExamples.Decision.DemandSignals

open MathEconLib.Probability FinDist.Empirical

/-- Read the count, sample an order consistent with it and apply the original rule. The action law
is unchanged for every distribution of the signals. -/
theorem counts_replicate {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] (n : ℕ)
    (p : FinDist α) (rule : (Fin n → α) → FinDist A) :
    FinDist.finMixture (compress (iid n p))
        (fun t ↦ FinDist.finMixture (reconstruct t) rule) =
      FinDist.finMixture (iid n p) rule := by
  rw [← FinDist.finMixture_assoc, reconstruct_iid]

/-- Expected profit at a given purchase probability, with zero salvage value. -/
noncomputable def profit (p : FinDist Bool) (price cost : ℝ) (stock : Bool) : ℝ :=
  if stock then price * p.pmf true - cost else 0

/-- One rule based on sales counts matches the profit of a given rule at every sale probability,
price and cost. -/
theorem sales_count_profit (n : ℕ) (rule : (Fin n → Bool) → FinDist Bool) :
    ∃ rule' : Sym Bool n → FinDist Bool, ∀ (p : FinDist Bool) (price cost : ℝ),
      (FinDist.finMixture (compress (iid n p)) rule').expect (profit p price cost) =
        (FinDist.finMixture (iid n p) rule).expect (profit p price cost) :=
  ⟨fun t ↦ FinDist.finMixture (reconstruct t) rule,
    fun p _ _ ↦ by rw [counts_replicate n p rule]⟩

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
    ¬ ∃ D : Sym Bool 2 → FinDist (Fin 2 → Bool), ∀ early,
      FinDist.finMixture (compress (FinDist.pure (salesPath early))) D =
        FinDist.pure (salesPath early) := by
  rintro ⟨D, h⟩
  have hf := h false
  have ht := h true
  simp only [compress, FinDist.finMixture_pure_left] at hf ht
  rw [salesPath_same_counts] at hf
  have hn : salesPath true ≠ salesPath false := by
    intro hs
    have h0 := congrFun hs 0
    simp [salesPath] at h0
  have heq := congrArg (fun d : FinDist (Fin 2 → Bool) ↦ d.pmf (salesPath false))
    (hf.symm.trans ht)
  rw [FinDist.pure_pmf_self, FinDist.pure_pmf_of_ne hn] at heq
  exact one_ne_zero heq

end MathEconLibExamples.Decision.DemandSignals
