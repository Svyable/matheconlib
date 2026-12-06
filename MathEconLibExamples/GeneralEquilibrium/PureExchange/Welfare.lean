/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.GeneralEquilibrium.PureExchange.Linear

import Mathlib.Tactic.FinCases

/-!
# First Welfare Theorem examples for pure exchange

Four economies exercise the welfare theorems in `PureExchange/Welfare.lean`.

* **Linear economy.** The equilibrium of the two-household linear economy, supplied by
  `exists_walrasianEquilibrium`, is Pareto efficient: no feasible reallocation raises one
  household's coordinate sum without lowering the other's.
* **Zero price.** One household ranks bundles by the first good alone, owns one unit of each
  good, and faces prices `(1, 0)`. Keeping the endowment is an equilibrium with a zero-priced
  good. The preference is locally nonsatiated though not strongly monotone, so the theorem
  still gives Pareto efficiency.
* **Indifference.** Household 0 is indifferent between all bundles and household 1 ranks by
  the coordinate sum. Both own `(1, 1)` and prices are `(1, 1)`. The endowment allocation is an
  equilibrium and is weakly efficient, but giving everything to household 1 is a Pareto
  improvement. Local nonsatiation cannot be dropped from the full theorem.
* **No households.** With an empty household type and positive prices, the empty allocation is
  an equilibrium. It is Pareto efficient but not weakly Pareto efficient, under the convention
  of `MathEconLib.Welfare`, so the weak theorem needs a nonempty household type.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare

namespace MathEconLib.GeneralEquilibrium.PureExchange.Examples.Welfare

section Linear

open Examples.Linear

/-- The equilibrium supplied by the existence theorem is Pareto efficient. -/
theorem linear_exists_paretoEfficient_equilibrium :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x ∧
      IsParetoEfficient (householdPreferences fun _ => sumPreference)
        (feasibleAllocations endowment) x := by
  obtain ⟨p, x, h, -⟩ := exists_equilibrium
  exact ⟨p, x, h, h.isParetoEfficient_of_regularity (by norm_num)
    fun _ => sumPreference_regularity⟩

/-- In any equilibrium of the linear economy, a feasible reallocation that leaves neither
household's coordinate sum lower leaves both unchanged. -/
theorem linear_no_reallocation_gain {p : Bundle 2} {x : Fin 2 → Orthant 2}
    (h : IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x)
    (y : Fin 2 → Orthant 2) (hy : (∑ i, (y i).val) ≤ ∑ i, endowment i)
    (hle : ∀ i, dot 1 (x i).val ≤ dot 1 (y i).val) (i : Fin 2) :
    dot 1 (y i).val = dot 1 (x i).val := by
  have hE := (isParetoEfficient_iff _ _ _).mp
    (h.isParetoEfficient_of_regularity (by norm_num) fun _ => sumPreference_regularity)
  refine le_antisymm (le_of_not_gt fun hi => hE.2 y hy ⟨hle, i, hle i, ?_⟩) (hle i)
  exact not_le_of_gt hi

end Linear

namespace ZeroPrice

/-- Rank bundles by the amount of the first good. -/
noncomputable def firstGoodPreference : CompletePreference (Orthant 2) :=
  CompletePreference.ofUtility fun x => x.val 0

@[simp]
theorem firstGoodPreference_le (x y : Orthant 2) :
    firstGoodPreference.le x y ↔ x.val 0 ≤ y.val 0 := Iff.rfl

/-- The single household owns one unit of each good. -/
def endowment : Fin 1 → Bundle 2 := fun _ => 1

/-- The second good is free. -/
def price : Bundle 2 := ![1, 0]

/-- The household keeps its endowment. -/
def allocation : Fin 1 → Orthant 2 := fun _ => ⟨1, zero_le_one⟩

theorem price_one : price 1 = 0 := rfl

/-- Keeping the endowment is an equilibrium, with a zero price for the second good. -/
theorem isWalrasianEquilibrium :
    IsWalrasianEquilibrium endowment (fun _ => firstGoodPreference) price allocation where
  endowment_nonneg _ := zero_le_one
  price_nonneg k := by fin_cases k <;> norm_num [price]
  price_ne_zero h := by simpa [price] using congrFun h 0
  budget_feasible _ := show dot price 1 ≤ dot price 1 from le_rfl
  optimal i y hy := by
    change dot price y.val ≤ dot price (endowment i) at hy
    change y.val 0 ≤ 1
    simpa [price, endowment, dot, dotProduct, Fin.sum_univ_succ] using hy
  clearing := rfl

/-- Raising the first good strictly improves, so the preference is locally nonsatiated. -/
theorem locallyNonsatiated : LocallyNonsatiated firstGoodPreference := by
  refine locallyNonsatiated_of_lt_add_smul _ (Pi.single 0 1)
    (fun k => by fin_cases k <;> simp) fun x t ht => ?_
  change x.val 0 ≤ (x.val + t • Pi.single 0 1 : Bundle 2) 0 ∧
    ¬ (x.val + t • Pi.single 0 1 : Bundle 2) 0 ≤ x.val 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact ⟨by linarith, not_le_of_gt (by linarith)⟩

/-- The zero-priced equilibrium is Pareto efficient. -/
theorem isParetoEfficient :
    IsParetoEfficient (householdPreferences fun _ => firstGoodPreference)
      (feasibleAllocations endowment) allocation :=
  isWalrasianEquilibrium.isParetoEfficient fun _ => locallyNonsatiated

end ZeroPrice

namespace Indifference

/-- Every bundle is as good as every other. -/
noncomputable def indifferent : CompletePreference (Orthant 2) :=
  CompletePreference.ofUtility fun _ => (0 : ℝ)

/-- Household 0 is indifferent and household 1 ranks bundles by the coordinate sum. -/
noncomputable def preferences : Fin 2 → CompletePreference (Orthant 2) :=
  ![indifferent, Examples.Linear.sumPreference]

/-- Each household keeps its endowment `(1, 1)`. -/
def allocation : Fin 2 → Orthant 2 := fun _ => ⟨1, zero_le_one⟩

/-- Household 1 receives everything. -/
def improvement : Fin 2 → Orthant 2 := ![⟨0, le_rfl⟩, ⟨2, fun _ => by norm_num⟩]

/-- Keeping endowments at prices `(1, 1)` is an equilibrium. -/
theorem isWalrasianEquilibrium :
    IsWalrasianEquilibrium Examples.Linear.endowment preferences 1 allocation where
  endowment_nonneg _ := zero_le_one
  price_nonneg := zero_le_one
  price_ne_zero h := by simpa using congrFun h 0
  budget_feasible _ := show dot 1 1 ≤ dot 1 1 from le_rfl
  optimal i y hy := by
    fin_cases i
    · exact le_rfl
    · exact hy
  clearing := rfl

/-- The equilibrium is weakly Pareto efficient. -/
theorem isWeaklyParetoEfficient :
    IsWeaklyParetoEfficient (householdPreferences preferences)
      (feasibleAllocations Examples.Linear.endowment) allocation :=
  isWalrasianEquilibrium.isWeaklyParetoEfficient

/-- Giving everything to household 1 is a feasible Pareto improvement. -/
theorem paretoImprovement :
    improvement ∈ feasibleAllocations Examples.Linear.endowment ∧
      ParetoImprovement (householdPreferences preferences) allocation improvement := by
  refine ⟨fun k => ?_, fun i => ?_, 1, ?_, ?_⟩
  · simp [improvement, Examples.Linear.endowment, Fin.sum_univ_two]
  · fin_cases i
    · exact le_rfl
    · change dot (1 : Bundle 2) 1 ≤ dot 1 2
      norm_num [dot, dotProduct, Fin.sum_univ_two]
  · change dot (1 : Bundle 2) 1 ≤ dot 1 2
    norm_num [dot, dotProduct, Fin.sum_univ_two]
  · change ¬ dot (1 : Bundle 2) 2 ≤ dot 1 1
    norm_num [dot, dotProduct, Fin.sum_univ_two]

/-- Without local nonsatiation, an equilibrium need not be Pareto efficient. -/
theorem not_isParetoEfficient :
    ¬ IsParetoEfficient (householdPreferences preferences)
      (feasibleAllocations Examples.Linear.endowment) allocation := fun h =>
  ((isParetoEfficient_iff _ _ _).mp h).2 improvement paretoImprovement.1 paretoImprovement.2

end Indifference

namespace NoHouseholds

variable (e : Fin 0 → Bundle 2) (P : Fin 0 → CompletePreference (Orthant 2))

/-- The empty allocation. -/
def allocation : Fin 0 → Orthant 2 := Fin.elim0

/-- With no households, positive prices support the empty allocation. -/
theorem isWalrasianEquilibrium : IsWalrasianEquilibrium e P 1 allocation where
  endowment_nonneg i := i.elim0
  price_nonneg := zero_le_one
  price_ne_zero h := by simpa using congrFun h 0
  budget_feasible i := i.elim0
  optimal i := i.elim0
  clearing := by simp

/-- The empty allocation is Pareto efficient, by the full theorem. -/
theorem isParetoEfficient :
    IsParetoEfficient (householdPreferences P) (feasibleAllocations e) allocation :=
  (isWalrasianEquilibrium e P).isParetoEfficient fun i => i.elim0

/-- The empty allocation is not weakly Pareto efficient. -/
theorem not_isWeaklyParetoEfficient :
    ¬ IsWeaklyParetoEfficient (householdPreferences P) (feasibleAllocations e) allocation :=
  not_isWeaklyParetoEfficient_of_isEmpty _ _ _

end NoHouseholds

end MathEconLib.GeneralEquilibrium.PureExchange.Examples.Welfare
