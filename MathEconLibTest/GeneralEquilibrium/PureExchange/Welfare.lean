/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLibExamples.GeneralEquilibrium.PureExchange.Welfare

/-!
# Pure-exchange welfare regressions

The example economies supply equilibria and preference facts. These checks apply the exported
welfare theorems to them directly: efficiency of the linear and zero-price equilibria, the
indifference economy that separates weak from full efficiency, and the empty household type.
-/

set_option linter.privateModule false

open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare
open MathEconLib.GeneralEquilibrium.PureExchange
open MathEconLib.GeneralEquilibrium.PureExchange.Examples

-- Linear economy: the existence theorem's equilibrium is Pareto efficient.
example :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium Linear.endowment (fun _ => Linear.sumPreference) p x ∧
      IsParetoEfficient (householdPreferences fun _ => Linear.sumPreference)
        (feasibleAllocations Linear.endowment) x := by
  obtain ⟨p, x, h, -⟩ := Linear.exists_equilibrium
  exact ⟨p, x, h, h.isParetoEfficient fun _ =>
    Linear.sumPreference_regularity.locallyNonsatiated (by norm_num)⟩

-- Zero price: a locally nonsatiated preference that is not strongly monotone.
example : Welfare.ZeroPrice.price 1 = 0 := Welfare.ZeroPrice.price_one

example :
    IsParetoEfficient (householdPreferences fun _ => Welfare.ZeroPrice.firstGoodPreference)
      (feasibleAllocations Welfare.ZeroPrice.endowment) Welfare.ZeroPrice.allocation :=
  Welfare.ZeroPrice.isWalrasianEquilibrium.isParetoEfficient
    fun _ => Welfare.ZeroPrice.locallyNonsatiated

-- Indifference: weakly efficient by the weak theorem, yet Pareto dominated.
example :
    IsWeaklyParetoEfficient (householdPreferences Welfare.Indifference.preferences)
      (feasibleAllocations Linear.endowment) Welfare.Indifference.allocation ∧
    ¬ IsParetoEfficient (householdPreferences Welfare.Indifference.preferences)
      (feasibleAllocations Linear.endowment) Welfare.Indifference.allocation :=
  ⟨Welfare.Indifference.isWalrasianEquilibrium.isWeaklyParetoEfficient,
    Welfare.Indifference.not_isParetoEfficient⟩

-- No households: positive prices support the empty allocation, which is Pareto efficient
-- by the full theorem but not weakly Pareto efficient.
example (e : Fin 0 → Bundle 2) (P : Fin 0 → CompletePreference (Orthant 2)) :
    (∀ k, 0 < (1 : Bundle 2) k) ∧
    IsParetoEfficient (householdPreferences P) (feasibleAllocations e)
      Welfare.NoHouseholds.allocation ∧
    ¬ IsWeaklyParetoEfficient (householdPreferences P) (feasibleAllocations e)
      Welfare.NoHouseholds.allocation :=
  ⟨fun _ => one_pos,
    (Welfare.NoHouseholds.isWalrasianEquilibrium e P).isParetoEfficient fun i => i.elim0,
    not_isWeaklyParetoEfficient_of_isEmpty _ _ _⟩
