/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ValueDistribution.PostedPrice
public import MathEconLib.ComparativeStatics.Topkis
import Mathlib.Tactic.Linarith

/-!
# Monotone posted-price menus

Use the native seller profit and Topkis strong set order for any linearly
ordered price grid. Increasing differences are exactly the comparison of
margin-times-demand gains, independent of unconditional acquisition costs.
For a fixed value distribution, rising continuation values satisfy this
criterion by the native antitonicity of demand. More generally, under a fixed
continuation value, the margin-weighted change in demand must increase across
the ordered price grid. All tied optimal prices are retained.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.ValueDistribution
open MathEconLib.SingleParameterProblem
open MathEconLib.Choice
open MathEconLib.Preferences
open MathEconLib.ComparativeStatics

variable {X T : Type*} [LinearOrder X] [Preorder T]

/-- Native posted-price profit indexed by action and market regime. -/
def regimeProfit (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ) (x : X) (t : T) : ℝ :=
  (D t).sellerProfit (postedPriceProblem lo hi (p x)) (v t) (c t)

/-- Gain from a higher posted price at a regime, expressed using native demand. -/
def priceGain (D : T → ValueDistribution) (p : X → ℝ)
    (v : T → ℝ) (x y : X) (t : T) : ℝ :=
  (p y - v t) * (D t).probAtLeast (p y) -
    (p x - v t) * (D t).probAtLeast (p x)

omit [LinearOrder X] [Preorder T] in
/-- Acquisition costs cancel exactly from the price gain. -/
theorem regimeProfit_sub (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ) (x y : X) (t : T) :
    regimeProfit D p v c lo hi y t - regimeProfit D p v c lo hi x t =
      priceGain D p v x y t :=
  (D t).sellerProfit_postedPriceProblem_sub lo hi (p y) (p x) (v t) (c t)

/-- Exact equivalence between cardinal increasing differences in actual seller
profit and increasing margin-weighted demand gains on the chosen grid. -/
theorem increasingDifferences_iff_priceGain (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ) :
    (∀ ⦃x y : X⦄ ⦃t u : T⦄, x ≤ y → t ≤ u →
      regimeProfit D p v c lo hi y t + regimeProfit D p v c lo hi x u ≤
        regimeProfit D p v c lo hi y u + regimeProfit D p v c lo hi x t) ↔
    (∀ ⦃x y : X⦄ ⦃t u : T⦄, x ≤ y → t ≤ u →
      priceGain D p v x y t ≤ priceGain D p v x y u) := by
  constructor <;> intro h x y t u hxy htu <;>
    linarith [h hxy htu, regimeProfit_sub D p v c lo hi x y t,
      regimeProfit_sub D p v c lo hi x y u]

omit [LinearOrder X] [Preorder T] in
/-- With a fixed continuation value, the exact pairwise increasing-differences
condition is that the margin-weighted demand improvement is larger at the
higher price. Pointwise stochastic dominance alone is not this condition. -/
theorem priceGain_le_iff_weighted_demand (D : T → ValueDistribution) (p : X → ℝ)
    (v : ℝ) (x y : X) (t u : T) :
    priceGain D p (fun _ ↦ v) x y t ≤ priceGain D p (fun _ ↦ v) x y u ↔
      (p x - v) * ((D u).probAtLeast (p x) - (D t).probAtLeast (p x)) ≤
      (p y - v) * ((D u).probAtLeast (p y) - (D t).probAtLeast (p y)) := by
  unfold priceGain
  constructor <;> intro h <;> linarith only [h]

/-- For a fixed value distribution, a rising continuation value raises the
gain from a higher price: the mechanism is antitone demand. -/
theorem priceGain_monotone_continuation (D : ValueDistribution) {p : X → ℝ}
    (hp : Monotone p) {v : T → ℝ} (hv : Monotone v)
    ⦃x y : X⦄ ⦃t u : T⦄ (hxy : x ≤ y) (htu : t ≤ u) :
    priceGain (fun _ ↦ D) p v x y t ≤ priceGain (fun _ ↦ D) p v x y u := by
  have h := mul_nonneg (sub_nonneg.mpr (hv htu))
    (sub_nonneg.mpr (D.antitone_probAtLeast (hp hxy)))
  unfold priceGain
  linarith only [h]

/-- The native value-induced choice retains every maximizer of posted profit. -/
def bestPrices (D : T → ValueDistribution) (p : X → ℝ) (v c : T → ℝ)
    (lo hi : ℝ) (S : Set X) (t : T) : Set X :=
  ChoiceFunction.ofValue (regimeProfit D p v c lo hi · t) S

/-- Topkis's theorem for native posted profit and possibly varying price menus. -/
theorem bestPrices_strongSetLE (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ)
    (hg : ∀ ⦃x y : X⦄ ⦃t u : T⦄, x ≤ y → t ≤ u →
      priceGain D p v x y t ≤ priceGain D p v x y u)
    {t u : T} (htu : t ≤ u) {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (bestPrices D p v c lo hi S t) (bestPrices D p v c lo hi S' u) := by
  unfold bestPrices
  apply strongSetLE_ofValue_of_supermodular (f := regimeProfit D p v c lo hi)
      _ ((increasingDifferences_iff_priceGain D p v c lo hi).mpr hg) htu hS
  intro t x y
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

/-- For a fixed price menu there is no separate feasibility crossing condition:
every subset of a linear order is a sublattice. -/
theorem bestPrices_strongSetLE_fixed (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ)
    (hg : ∀ ⦃x y : X⦄ ⦃t u : T⦄, x ≤ y → t ≤ u →
      priceGain D p v x y t ≤ priceGain D p v x y u)
    {t u : T} (htu : t ≤ u) (S : Set X) :
    StrongSetLE (bestPrices D p v c lo hi S t) (bestPrices D p v c lo hi S u) := by
  apply bestPrices_strongSetLE D p v c lo hi hg htu
  intro x hx y hy
  rcases le_total x y with h | h
  · simpa only [inf_eq_left.mpr h, sup_eq_right.mpr h] using And.intro hx hy
  · simpa only [inf_eq_right.mpr h, sup_eq_left.mpr h] using And.intro hy hx

omit [Preorder T] in
/-- Every nonempty finite posted-price menu attains both price extrema among
its native maximizers; no uniqueness of optimizer is imposed. -/
theorem bestPrices_extrema (D : T → ValueDistribution) (p : X → ℝ)
    (v c : T → ℝ) (lo hi : ℝ) {S : Set X} (hfinite : S.Finite)
    (hne : S.Nonempty) (t : T) :
    (∃ l, IsLeast (bestPrices D p v c lo hi S t) l) ∧
      (∃ h, IsGreatest (bestPrices D p v c lo hi S t) h) := by
  classical
  let M := bestPrices D p v c lo hi S t
  have hM : M.Finite := hfinite.subset fun x hx ↦
    ((ChoiceFunction.mem_ofValue _).mp hx).1
  have hMne : M.Nonempty :=
    maximizers_nonempty_of_finite (CompletePreference.ofUtility (regimeProfit D p v c lo hi · t))
      hfinite hne
  have hnon : hM.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hMne
    exact ⟨x, hM.mem_toFinset.mpr hx⟩
  refine ⟨⟨hM.toFinset.min' hnon, ?_, ?_⟩, ⟨hM.toFinset.max' hnon, ?_, ?_⟩⟩
  · exact hM.mem_toFinset.mp (Finset.min'_mem _ _)
  · intro x hx
    exact Finset.min'_le _ _ (hM.mem_toFinset.mpr hx)
  · exact hM.mem_toFinset.mp (Finset.max'_mem _ _)
  · intro x hx
    exact Finset.le_max' _ _ (hM.mem_toFinset.mpr hx)

/-- Both least and greatest optimal prices rise under increasing differences.
This is an extremal-selection theorem even when the optimal menu is not a
singleton at either regime. -/
theorem bestPrices_extrema_le (D : T → ValueDistribution) {p : X → ℝ}
    (hp : Monotone p) (v c : T → ℝ) (lo hi : ℝ)
    (hg : ∀ ⦃x y : X⦄ ⦃t u : T⦄, x ≤ y → t ≤ u →
      priceGain D p v x y t ≤ priceGain D p v x y u)
    {t u : T} (htu : t ≤ u) {S S' : Set X} (hS : StrongSetLE S S')
    {l l' h h' : X} (hl : IsLeast (bestPrices D p v c lo hi S t) l)
    (hl' : IsLeast (bestPrices D p v c lo hi S' u) l')
    (hh : IsGreatest (bestPrices D p v c lo hi S t) h)
    (hh' : IsGreatest (bestPrices D p v c lo hi S' u) h') :
    p l ≤ p l' ∧ p h ≤ p h' := by
  have hs := bestPrices_strongSetLE D p v c lo hi hg htu hS
  have hmin : l ⊓ l' = l := le_antisymm inf_le_left (hl.2 (hs.inf_mem hl.1 hl'.1))
  have hmax : h ⊔ h' = h' := le_antisymm (hh'.2 (hs.sup_mem hh.1 hh'.1)) le_sup_right
  exact ⟨hp (inf_eq_left.mp hmin), hp (sup_eq_right.mp hmax)⟩

end MathEconLib.ValueDistribution
