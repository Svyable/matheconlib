/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Two clients of one global entropy budget through the public import

Compile-time pins for `MathEconLib.Decision.EntropyBudgetClients`, reached only through the
public root `MathEconLib`, and premise-removal controls: the sharp event-risk certificate fails
for a negative budget, and the factor `2` in the row-to-global inclusion cannot be dropped.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.Decision

/-! ### Public-import pins -/

section Pins

variable {α : Type} [Fintype α]

example {d : FinDist α} {E : Set α} [DecidablePred (· ∈ E)] {K q : ℝ} (hK : 0 ≤ K)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < d.probEvent E) (hp1 : d.probEvent E < 1) :
    (∃ Q ∈ klBudgetSet d K, Q.probEvent E = q) ↔ binaryKL q (d.probEvent E) ≤ K :=
  exists_mem_klBudgetSet_probEvent_eq_iff hK hq0 hq1 hp0 hp1

example {d : FinDist α} {E : Set α} [DecidablePred (· ∈ E)] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < d.probEvent E) (hp1 : d.probEvent E < 1) :
    IsLeast {k : ℝ | ∃ (Q : FinDist α) (h : Q.support ⊆ d.support),
        Q.probEvent E = q ∧ k = klDivReal Q d h}
      (binaryKL q (d.probEvent E)) :=
  isLeast_klDivReal_probEvent hq0 hq1 hp0 hp1

example {d : FinDist α} {E : Set α} [DecidablePred (· ∈ E)] {q : ℝ} {hq0 : 0 ≤ q}
    {hq1 : q ≤ 1} {hp0 : 0 < d.probEvent E} {hp1 : d.probEvent E < 1} :
    (eventReweight q hq0 hq1 hp0 hp1).probEvent E = q ∧
      klDivReal (eventReweight q hq0 hq1 hp0 hp1) d support_eventReweight_subset =
        binaryKL q (d.probEvent E) :=
  ⟨probEvent_eventReweight, klDivReal_eventReweight⟩

example {β : Type} [Fintype β] (μ₀ : FinDist α) (κ₀ : α → FinDist β) {K : ℝ} (hK : 0 ≤ K) :
    rowBudgetSet μ₀ κ₀ K ⊆ globalBudgetSet μ₀ κ₀ (2 * K) :=
  rowBudgetSet_subset_globalBudgetSet μ₀ κ₀ hK

end Pins

example : (loanPrior, stressKernel) ∈ globalBudgetSet loanPrior loanKernel loanBudget ∧
    (loanPrior, stressKernel) ∉ rowBudgetSet loanPrior loanKernel loanBudget :=
  ⟨stress_mem_globalBudgetSet, stress_not_mem_rowBudgetSet⟩

example : (FinDist.pure false, currentKernel) ∈ rowBudgetSet loanPrior loanKernel loanBudget ∧
    (FinDist.pure false, currentKernel) ∉ globalBudgetSet loanPrior loanKernel loanBudget :=
  ⟨current_mem_rowBudgetSet, current_not_mem_globalBudgetSet⟩

example : ¬ globalBudgetSet loanPrior loanKernel loanBudget ⊆
      rowBudgetSet loanPrior loanKernel loanBudget ∧
    ¬ rowBudgetSet loanPrior loanKernel loanBudget ⊆
      globalBudgetSet loanPrior loanKernel loanBudget :=
  loan_globalBudget_rowBudget_incomparable

/-! ### Premise-removal controls -/

/-- **The event-risk certificate needs `K ≥ 0`.** At `K = -1` the reference law still gives the
event its own probability, while `binaryKL p p = 0` exceeds the budget. -/
example (d : FinDist Bool) : ¬ ∀ K : ℝ,
    ((∃ Q ∈ klBudgetSet d K, Q.probEvent {b | b = true} = d.probEvent {b | b = true}) ↔
      binaryKL (d.probEvent {b | b = true}) (d.probEvent {b | b = true}) ≤ K) := by
  intro h
  have hR := (h (-1)).1 ⟨d, self_mem_klBudgetSet _ _, rfl⟩
  rw [binaryKL_self] at hR
  norm_num at hR

/-- **Row caps `K` do not give the global budget `K`.** The factor `2` in
`rowBudgetSet_subset_globalBudgetSet` cannot be dropped: the always-current loan law meets
every row cap `log (10/9)` but not the global budget `log (10/9)`. -/
example : ¬ rowBudgetSet loanPrior loanKernel loanBudget ⊆
    globalBudgetSet loanPrior loanKernel (1 * loanBudget) := by
  rw [one_mul]
  exact fun h ↦ current_not_mem_globalBudgetSet (h current_mem_rowBudgetSet)
