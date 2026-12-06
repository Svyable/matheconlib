/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic
public import MathEconLib.Welfare.Pareto

/-!
# The First Welfare Theorem for finite pure exchange

Households rank allocation profiles by their own bundles, through `Preference.comap`. An
allocation is feasible when aggregate consumption does not exceed aggregate endowment
coordinatewise (free disposal). Exact market clearing makes every Walrasian equilibrium
allocation feasible in this sense.

Two results are kept separate.

* `IsWalrasianEquilibrium.isWeaklyParetoEfficient`: with at least one household, every
  Walrasian equilibrium is weakly Pareto efficient. No preference assumption is used.
* `IsWalrasianEquilibrium.isParetoEfficient`: if every household's preference is locally
  nonsatiated in the relative topology of `Orthant L`, every Walrasian equilibrium is Pareto
  efficient. No continuity, convexity, strictly positive price, or nonempty-household
  assumption is used.

Both proofs use only the equilibrium fields: nonnegative prices, affordability, optimality and
exact clearing. Zero-priced goods are allowed. A strictly preferred bundle costs more than the
household's income by optimality. Under local nonsatiation, a weakly preferred bundle costs at
least that income, because a cheaper one would have an affordable neighbourhood containing a
strictly better bundle. Summing over households contradicts free-disposal feasibility.

With no households, a Pareto improvement is impossible, so every feasible allocation is Pareto
efficient, while `MathEconLib.Welfare`'s convention makes weak efficiency fail. The weak theorem
therefore needs `Nonempty I` and the strong one does not.

`PreferenceRegularity.locallyNonsatiated` connects the result to `exists_walrasianEquilibrium`:
strong monotonicity implies local nonsatiation when there is at least one good.

The income comparison is the expenditure argument of the classical proof (Mas-Colell, Whinston
and Green 1995, Proposition 16.C.1). Daniel Lyng's `Econlib.Equilibrium.Welfare` proves the
theorem by the same argument; this file does not reuse its code.

## References

* A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford University
  Press, 1995, Section 16.C.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare

namespace MathEconLib.GeneralEquilibrium.PureExchange

variable {L : ℕ} {I : Type*}

/-- Allocation profiles whose aggregate consumption does not exceed aggregate endowment. -/
def feasibleAllocations [Fintype I] (e : I → Bundle L) : Set (I → Orthant L) :=
  {x | (∑ i, (x i).val) ≤ ∑ i, e i}

@[simp]
theorem mem_feasibleAllocations [Fintype I] (e : I → Bundle L) (x : I → Orthant L) :
    x ∈ feasibleAllocations e ↔ (∑ i, (x i).val) ≤ ∑ i, e i := Iff.rfl

/-- Each household ranks allocation profiles by its own bundle. -/
def householdPreferences (P : I → CompletePreference (Orthant L)) :
    I → Preference (I → Orthant L) :=
  fun i => (P i).toPreference.comap (fun x => x i)

@[simp]
theorem householdPreferences_le (P : I → CompletePreference (Orthant L)) (i : I)
    (x y : I → Orthant L) :
    (householdPreferences P i).le x y ↔ (P i).le (x i) (y i) := Iff.rfl

theorem householdPreferences_lt (P : I → CompletePreference (Orthant L)) (i : I)
    (x y : I → Orthant L) :
    (householdPreferences P i).lt x y ↔ (P i).lt (x i) (y i) := Iff.rfl

/-- Every neighbourhood of every bundle, in the relative topology of the orthant, contains a
strictly preferred bundle. -/
def LocallyNonsatiated (P : CompletePreference (Orthant L)) : Prop :=
  ∀ x : Orthant L, ∀ U ∈ 𝓝 x, ∃ y ∈ U, P.lt x y

/-- If moving any positive distance in a fixed nonnegative direction gives a strictly preferred
bundle, the preference is locally nonsatiated. -/
theorem locallyNonsatiated_of_lt_add_smul (P : CompletePreference (Orthant L)) (d : Bundle L)
    (hd : Nonnegative d)
    (h : ∀ (x : Orthant L) (t : ℝ) (ht : 0 < t),
      P.lt x ⟨x.val + t • d, add_nonneg x.property (smul_nonneg ht.le hd)⟩) :
    LocallyNonsatiated P := by
  intro x U hU
  let g : ℝ → Orthant L := fun t =>
    ⟨x.val + max t 0 • d, add_nonneg x.property (smul_nonneg (le_max_right t 0) hd)⟩
  have hg : Continuous g :=
    (continuous_const.add ((continuous_id.max continuous_const).smul continuous_const)).subtype_mk _
  have hg0 : g 0 = x := Subtype.ext (by simp [g])
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ U := hg.continuousAt.preimage_mem_nhds (hg0 ▸ hU)
  obtain ⟨t, htU, ht⟩ :=
    ((hnear.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  have hgt : g t = ⟨x.val + t • d, add_nonneg x.property (smul_nonneg ht.le hd)⟩ :=
    Subtype.ext (by simp [g, max_eq_left ht.le])
  exact ⟨g t, htU, hgt ▸ h x t ht⟩

/-- Strong monotonicity implies local nonsatiation when there is at least one good. -/
theorem PreferenceRegularity.locallyNonsatiated (hL : 0 < L) {P : CompletePreference (Orthant L)}
    (hP : PreferenceRegularity P) : LocallyNonsatiated P := by
  refine locallyNonsatiated_of_lt_add_smul P 1 zero_le_one fun x t ht => hP.strong_mono ?_
  refine Pi.lt_def.mpr ⟨fun k => ?_, ⟨⟨0, hL⟩, ?_⟩⟩
  · simpa using smul_nonneg ht.le (zero_le_one : (0 : ℝ) ≤ 1)
  · simpa using ht

namespace Internal

variable [Fintype I] {e : I → Bundle L} {P : I → CompletePreference (Orthant L)} {p : Bundle L}
  {x : I → Orthant L}

/-- A bundle the household strictly prefers to its equilibrium bundle is unaffordable. -/
theorem income_lt_of_lt (h : IsWalrasianEquilibrium e P p x) {i : I} {y : Orthant L}
    (hy : (P i).lt (x i) y) : dot p (e i) < dot p y.val :=
  lt_of_not_ge fun hle => hy.2 (h.optimal i y hle)

/-- Under local nonsatiation, a bundle the household weakly prefers to its equilibrium bundle
costs at least the household's income. Otherwise the cheaper bundle has an affordable
neighbourhood, which contains a strictly preferred and hence affordable bundle. -/
theorem income_le_of_le (h : IsWalrasianEquilibrium e P p x) {i : I}
    (hP : LocallyNonsatiated (P i)) {y : Orthant L} (hy : (P i).le (x i) y) :
    dot p (e i) ≤ dot p y.val := by
  by_contra hlt
  have hopen : IsOpen {z : Orthant L | dot p z.val < dot p (e i)} :=
    isOpen_lt ((continuous_dot p).comp continuous_subtype_val) continuous_const
  obtain ⟨z, hz, hyz⟩ := hP y _ (hopen.mem_nhds (lt_of_not_ge hlt))
  have hzb : z ∈ budgetSet (e i) p := le_of_lt (show dot p z.val < dot p (e i) from hz)
  exact ((P i).lt_of_le_of_lt hy hyz).2 (h.optimal i z hzb)

/-- At nonnegative prices, the value of a feasible allocation is at most aggregate income. -/
theorem sum_dot_le (h : IsWalrasianEquilibrium e P p x) {y : I → Orthant L}
    (hy : y ∈ feasibleAllocations e) : ∑ i, dot p (y i).val ≤ ∑ i, dot p (e i) := by
  simp only [dot, ← dotProduct_sum]
  exact dotProduct_le_dotProduct_of_nonneg_left hy h.price_nonneg

end Internal

variable [Fintype I] {e : I → Bundle L} {P : I → CompletePreference (Orthant L)} {p : Bundle L}
  {x : I → Orthant L}

/-- Exact market clearing makes an equilibrium allocation feasible under free disposal. -/
theorem IsWalrasianEquilibrium.mem_feasibleAllocations (h : IsWalrasianEquilibrium e P p x) :
    x ∈ feasibleAllocations e :=
  h.clearing.le

/-- With at least one household, every Walrasian equilibrium is weakly Pareto efficient. -/
theorem IsWalrasianEquilibrium.isWeaklyParetoEfficient [Nonempty I]
    (h : IsWalrasianEquilibrium e P p x) :
    IsWeaklyParetoEfficient (householdPreferences P) (feasibleAllocations e) x := by
  refine ⟨h.mem_feasibleAllocations, fun y hy himp => ?_⟩
  have hlt : ∑ i, dot p (e i) < ∑ i, dot p (y i).val :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      Internal.income_lt_of_lt h (himp i)
  exact (Internal.sum_dot_le h hy).not_gt hlt

/-- **First Welfare Theorem.** If every household's preference is locally nonsatiated, every
Walrasian equilibrium is Pareto efficient. -/
theorem IsWalrasianEquilibrium.isParetoEfficient (h : IsWalrasianEquilibrium e P p x)
    (hP : ∀ i, LocallyNonsatiated (P i)) :
    IsParetoEfficient (householdPreferences P) (feasibleAllocations e) x := by
  refine (isParetoEfficient_iff _ _ _).mpr ⟨h.mem_feasibleAllocations, fun y hy himp => ?_⟩
  obtain ⟨hle, j, hj⟩ := himp
  have hlt : ∑ i, dot p (e i) < ∑ i, dot p (y i).val :=
    Finset.sum_lt_sum (fun i _ => Internal.income_le_of_le h (hP i) (hle i))
      ⟨j, Finset.mem_univ j, Internal.income_lt_of_lt h hj⟩
  exact (Internal.sum_dot_le h hy).not_gt hlt

/-- The equilibria supplied by `exists_walrasianEquilibrium` are Pareto efficient. -/
theorem IsWalrasianEquilibrium.isParetoEfficient_of_regularity (hL : 0 < L)
    (h : IsWalrasianEquilibrium e P p x) (hP : ∀ i, PreferenceRegularity (P i)) :
    IsParetoEfficient (householdPreferences P) (feasibleAllocations e) x :=
  h.isParetoEfficient fun i => (hP i).locallyNonsatiated hL

end MathEconLib.GeneralEquilibrium.PureExchange
