/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.Hall
public import MathEconLib.Matching.Classical.Marriage.LoneWolf

/-!
# Hall feasibility without stable coverage

Both sides have two agents. Agent zero on each side ranks zero first and one
second, while agent one only accepts zero. The crossed matching is individually
rational and covers everyone, so the original acceptable graph satisfies Hall.
But pair (0,0) blocks the crossed matching, and the stable matching consisting
only of pair (0,0) leaves both remaining agents unmatched. The native Lone Wolf
theorem shows that no stable matching can cover everyone. The terminal
Gale–Shapley graph has an empty neighborhood for man one.

This falsifier distinguishes combinatorial feasibility from stability.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.Hall

open MathEconLib.Matching MarriageMarket

/-- Rank over the outside option and two partners; higher is better. -/
def rank (i : Fin 2) : Option (Fin 2) → Fin 3
  | none => if i = 0 then 0 else 1
  | some j => if j = 0 then 2 else if i = 0 then 1 else 0

/-- The ranks distinguish the three available options. -/
theorem rank_injective : ∀ i, Function.Injective (rank i) := by decide

/-- The same preference pattern is used on both sides. -/
@[instance_reducible] def preference (i : Fin 2) : LinearOrder (Option (Fin 2)) :=
  LinearOrder.lift' (rank i) (rank_injective i)

/-- A balanced market with a mutually favored pair and incomplete lists. -/
def market : MarriageMarket (Fin 2) (Fin 2) where
  prefM := preference
  prefW := preference

/-- The crossed graph covers all agents with acceptable partners. -/
def crossed : Fin 2 ≃. Fin 2 where
  toFun i := if i = 0 then some 1 else some 0
  invFun i := if i = 0 then some 1 else some 0
  inv := by decide

/-- Only the mutually preferred pair (0,0) is matched. -/
def singlePair : Fin 2 ≃. Fin 2 where
  toFun i := if i = 0 then some 0 else none
  invFun i := if i = 0 then some 0 else none
  inv := by decide

theorem crossed_ir : market.IndividuallyRational crossed := by
  constructor
  · change ∀ m, rank m none ≤ rank m (crossed m)
    decide
  · change ∀ w, rank w none ≤ rank w (crossed.symm w)
    decide

theorem crossed_covers : ∀ m, (crossed m).isSome := by decide

theorem crossed_blocked : market.IsBlockingPair crossed 0 0 := by
  change rank 0 (crossed 0) < rank 0 (some 0) ∧
    rank 0 (crossed.symm 0) < rank 0 (some 0)
  decide

theorem singlePair_stable : market.IsStableMatching singlePair := by decide

/-- Ordinary Hall feasibility follows from the actual finite acceptable full matching. -/
theorem initial_hall : market.HallAfter ∅ :=
  market.hall_initial_iff_ir_cover.mpr ⟨crossed, crossed_ir, crossed_covers⟩

/-- No stable matching covers the proposing side, by the shared native Lone Wolf theorem. -/
theorem no_stable_cover :
    ¬ ∃ μ : Fin 2 ≃. Fin 2, market.IsStableMatching μ ∧ ∀ m, (μ m).isSome := by
  rintro ⟨μ, hμ, hc⟩
  have hnone : μ 1 = none :=
    (market.eq_none_iff_of_stable hμ singlePair_stable 1).mpr rfl
  simpa only [hnone, Option.isSome_none, Bool.false_eq_true] using hc 1

/-- Thus the initial Hall criterion is insufficient for stable coverage, whereas the
terminal rejection-history criterion correctly detects the obstruction. -/
theorem terminal_hall_fails :
    ¬ market.HallAfter (market.gsRejected market.galeShapleyRoundBound) :=
  fun h ↦ no_stable_cover (market.hall_terminal_iff_stable_cover.mp h)

/-- Actual native Gale–Shapley leaves man one unmatched. -/
theorem man_one_unmatched : market.galeShapley 1 = none :=
  (market.eq_none_iff_of_stable market.stable_galeShapley singlePair_stable 1).mpr rfl

/-- The terminal Hall failure has a singleton witness, not just an abstract existence proof. -/
theorem singleton_obstruction :
    market.hallNeighbors (market.gsRejected market.galeShapleyRoundBound) {1} = ∅ :=
  market.galeShapley_none_iff_empty_survivors 1 |>.mp man_one_unmatched

end MathEconLibExamples.Matching.Hall
