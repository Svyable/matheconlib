/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairSupports

/-!
# The six-report lower bound

If a budget unit must cover strictly more than two nodes on average,
three incidences per node exceed the total capacity of six reports.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I : Type*} [Fintype I] {K : ℕ}

/-- Six reports can protect at most twice the budget in nodes, and the
budget must cover a largest possible shock even in tiny networks. -/
theorem six_report_bound (O : Fin 6 → Finset I)
    (ho : ∀ l, Fintype.card I - K ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l)) :
    Fintype.card I ≤ 2 * K ∧ min 2 (Fintype.card I) ≤ K := by
  obtain ⟨pair, X, load, share⟩ := pair_supports O ho cover
  refine ⟨?_, pair⟩
  by_contra! hn
  have := (report_triples X load share hn).2
  omega

end MathEconLib.Examples.Choice.InterbankClearing
