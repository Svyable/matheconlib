/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.BrierMarket
import Mathlib.Tactic.NormNum

/-!
# A binary prediction market

The quote starts at 50/50. A trader whose belief is 70/30 can earn an expected
2/25 by reporting it. Regardless of intermediate updates, the market's total
payout cannot exceed 1/2. A terminal point mass shows that the cap is attained.
-/

open scoped BigOperators
open MathEconLib.Probability MathEconLib.BrierMarket

namespace MathEconLibTest.BrierMarket

private noncomputable def belief : FinDist (Fin 2) :=
  ⟨fun i => if i = 0 then 7 / 10 else 3 / 10,
    fun i => by dsimp; split <;> norm_num,
    by norm_num [Fin.sum_univ_two]⟩

private theorem belief_apply (i : Fin 2) :
    belief i = if i = 0 then 7 / 10 else 3 / 10 := rfl

private noncomputable def quotes (t : ℕ) : FinDist (Fin 2) :=
  if t = 0 then FinDist.uniform else if t = 1 then belief else FinDist.pure 0

example : belief.expect (payout FinDist.uniform belief) = 2 / 25 := by
  rw [expected_payout]
  norm_num [sqNorm, Fin.sum_univ_two, belief_apply, FinDist.uniform_apply]

example (q : FinDist (Fin 2)) (hne : q ≠ belief) :
    belief.expect (payout FinDist.uniform q) < 2 / 25 := by
  calc
    _ < belief.expect (payout FinDist.uniform belief) :=
      expected_payout_lt_truthful belief FinDist.uniform q hne
    _ = _ := by
      rw [expected_payout]
      norm_num [sqNorm, Fin.sum_univ_two, belief_apply, FinDist.uniform_apply]

example (t : ℕ) (i : Fin 2) :
    ∑ s ∈ Finset.range t, payout (quotes s) (quotes (s + 1)) i ≤ 1 / 2 := by
  apply history_budget
  have h := uniform_budget (Ω := Fin 2)
  norm_num at h
  simpa [quotes] using h

example : (∑ s ∈ Finset.range 2, payout (quotes s) (quotes (s + 1)) 0) = 1 / 2 := by
  rw [sum_payout]
  norm_num [quotes, payout, score_pure, score, sqNorm, Fin.sum_univ_two,
    FinDist.uniform_apply]

example : IsBudget (FinDist.uniform : FinDist (Fin 1)) 0 := by
  simpa using (uniform_budget (Ω := Fin 1))

end MathEconLibTest.BrierMarket
