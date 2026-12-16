/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.SizeBound

/-!
# A stable marriage attaining the size bound

Two men and two women. On both sides, agent `0` ranks the partner with index `0`
first, then the partner with index `1`, then staying single. Agent `1` ranks the
partner with index `0` first, then staying single, and finds partner `1`
unacceptable.

The only stable matching marries man `0` to woman `0`. Crossing the pairs
marries every agent to an acceptable partner, so it is individually rational, and
it shares no couple with the stable matching. The stable matching has one couple,
the crossed matching has two, and the bound `|ν| + |μ ∩ ν| ≤ 2 * |μ|` holds with
equality. The contracts form of the bound is applied through the embedding of
marriage markets into the contracts model.
-/

@[expose] public section

namespace MathEconLib.Examples.Matching.StableSizeBound

open MathEconLib.Matching MarriageMarket

/-- Ranks of potential partners; higher is better. Partner `0` is best for
everyone; agent `1` prefers staying single to partner `1`. -/
def rank (i : Fin 2) : Option (Fin 2) → Fin 3
  | none => if i = 0 then 0 else 1
  | some j => if j = 0 then 2 else if i = 0 then 1 else 0

theorem rank_injective : ∀ i, Function.Injective (rank i) := by
  decide

/-- Agent `i`'s preference over partners and staying single. -/
@[instance_reducible] def preference (i : Fin 2) : LinearOrder (Option (Fin 2)) :=
  LinearOrder.lift' (rank i) (rank_injective i)

/-- The same ranking on both sides of the market. -/
def market : MarriageMarket (Fin 2) (Fin 2) where
  prefM := preference
  prefW := preference

/-- Man `0` marries woman `0`; the other two stay single. -/
def couple : Fin 2 ≃. Fin 2 where
  toFun i := if i = 0 then some 0 else none
  invFun j := if j = 0 then some 0 else none
  inv := by decide

/-- Man `0` marries woman `1` and man `1` marries woman `0`. -/
def crossed : Fin 2 ≃. Fin 2 where
  toFun i := if i = 0 then some 1 else some 0
  invFun j := if j = 0 then some 1 else some 0
  inv := by decide

theorem couple_stable : market.IsStableMatching couple := by
  decide

theorem crossed_individuallyRational : market.IndividuallyRational crossed := by
  unfold IndividuallyRational IndividuallyRationalM IndividuallyRationalW
    IndividuallyRationalForM IndividuallyRationalForW leM leW
  decide

/-- Man `0` and woman `0` prefer each other to their crossed partners. -/
theorem crossed_not_stable : ¬ market.IsStableMatching crossed := by
  decide

theorem graphOf_couple : market.graphOf couple = {(0, 0)} := by
  ext ⟨m, w⟩
  simp only [mem_graphOf, Set.mem_singleton_iff, Prod.mk.injEq]
  revert m w
  decide

theorem graphOf_crossed : market.graphOf crossed = {(0, 1), (1, 0)} := by
  ext ⟨m, w⟩
  simp only [mem_graphOf, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  revert m w
  decide

/-- Apply the stable marriage size bound to the two matchings. -/
theorem size_bound :
    (market.graphOf crossed).ncard + (market.graphOf couple ∩ market.graphOf crossed).ncard ≤
      2 * (market.graphOf couple).ncard :=
  market.ncard_graphOf_add_ncard_inter_le_two_mul_of_stable couple_stable
    crossed_individuallyRational

/-- The bound is attained: two crossed couples, none shared, one stable couple. -/
theorem size_bound_eq :
    (market.graphOf crossed).ncard + (market.graphOf couple ∩ market.graphOf crossed).ncard =
      2 * (market.graphOf couple).ncard := by
  have hdisj : market.graphOf couple ∩ market.graphOf crossed = ∅ := by
    rw [graphOf_couple, graphOf_crossed, Set.singleton_inter_eq_empty]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  rw [hdisj, graphOf_couple, graphOf_crossed, Set.ncard_empty, Set.ncard_singleton,
    Set.ncard_pair (by decide)]

end MathEconLib.Examples.Matching.StableSizeBound
