/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.GeneralEquilibrium.PureExchange

/-!
# Pure-exchange welfare API contracts

These checks import only the public topic umbrella. They pin free-disposal feasibility,
own-bundle household preferences, local nonsatiation on the orthant, and the two welfare
theorems with their exact hypotheses.
-/

set_option linter.privateModule false

open scoped BigOperators Topology
open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare
open MathEconLib.GeneralEquilibrium.PureExchange

-- Feasibility allows free disposal.
example {L : ℕ} {I : Type*} [Fintype I] (e : I → Bundle L) (x : I → Orthant L) :
    x ∈ feasibleAllocations e ↔ (∑ i, (x i).val) ≤ ∑ i, e i := Iff.rfl

-- Households rank allocation profiles by their own bundles.
example {L : ℕ} {I : Type*} (P : I → CompletePreference (Orthant L)) (i : I)
    (x y : I → Orthant L) :
    (householdPreferences P i).le x y ↔ (P i).le (x i) (y i) := Iff.rfl

-- Local nonsatiation uses neighbourhoods in the relative topology of the orthant.
example {L : ℕ} (P : CompletePreference (Orthant L)) :
    LocallyNonsatiated P ↔ ∀ x : Orthant L, ∀ U ∈ 𝓝 x, ∃ y ∈ U, P.lt x y := Iff.rfl

-- Exact clearing supplies feasibility of the equilibrium allocation.
example {L : ℕ} {I : Type*} [Fintype I] {e : I → Bundle L}
    {P : I → CompletePreference (Orthant L)} {p : Bundle L} {x : I → Orthant L}
    (h : IsWalrasianEquilibrium e P p x) : x ∈ feasibleAllocations e :=
  h.mem_feasibleAllocations

-- Weak efficiency needs a nonempty household type and no preference assumption.
example {L : ℕ} {I : Type*} [Fintype I] [Nonempty I] {e : I → Bundle L}
    {P : I → CompletePreference (Orthant L)} {p : Bundle L} {x : I → Orthant L}
    (h : IsWalrasianEquilibrium e P p x) :
    IsWeaklyParetoEfficient (householdPreferences P) (feasibleAllocations e) x :=
  h.isWeaklyParetoEfficient

-- Full efficiency needs local nonsatiation only: no regularity, positive prices or households.
example {L : ℕ} {I : Type*} [Fintype I] {e : I → Bundle L}
    {P : I → CompletePreference (Orthant L)} {p : Bundle L} {x : I → Orthant L}
    (h : IsWalrasianEquilibrium e P p x) (hP : ∀ i, LocallyNonsatiated (P i)) :
    IsParetoEfficient (householdPreferences P) (feasibleAllocations e) x :=
  h.isParetoEfficient hP

-- Strong monotonicity gives local nonsatiation when there is at least one good.
example {L : ℕ} (hL : 0 < L) {P : CompletePreference (Orthant L)}
    (hP : PreferenceRegularity P) : LocallyNonsatiated P :=
  hP.locallyNonsatiated hL

-- The existence theorem's equilibria are Pareto efficient, through the public umbrella alone.
example {L : ℕ} (hL : 0 < L) {I : Type*} [Fintype I]
    (e : I → Bundle L) (P : I → CompletePreference (Orthant L))
    (he : ∀ i k, 0 < e i k) (hP : ∀ i, PreferenceRegularity (P i)) :
    ∃ (p : Bundle L) (x : I → Orthant L),
      IsWalrasianEquilibrium e P p x ∧
      IsParetoEfficient (householdPreferences P) (feasibleAllocations e) x := by
  obtain ⟨p, x, h, -⟩ := exists_walrasianEquilibrium hL e P he hP
  exact ⟨p, x, h, h.isParetoEfficient_of_regularity hL hP⟩
