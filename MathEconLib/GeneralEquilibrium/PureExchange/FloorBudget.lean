/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full budgets on a positive price floor

A positive coordinate price floor bounds every affordable bundle without
restricting any household's alternatives. A floor-restricted auctioneer then
gives an approximate aggregate feasibility certificate. These are ingredients
for a price-floor limit proof, not a replacement existence theorem.

The native pure-exchange model and compact-domain fixed-point construction are
due to Victor H. Aguiar; the Kakutani–Glicksberg–Fan theorem is due to Ben Eltschig
in MathEconLib.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MathEconLib.RevealedPreference

namespace MathEconLib.GeneralEquilibrium.PureExchange.Internal

variable {L : ℕ}

/-- Normalized prices with an explicit lower bound on each coordinate. -/
def floorPrices (δ : ℝ) : Set (Bundle L) :=
  {p | p ∈ priceSimplex ∧ ∀ k, δ ≤ p k}

/-- Full (not capped) affordability gives an endogenous coordinate bound. -/
theorem fullBudget_coord_bound {δ W : ℝ} {p e x : Bundle L}
    (_hδ : 0 < δ) (hp : p ∈ floorPrices δ) (hW : ∀ k, e k ≤ W)
    (hx : x ∈ fullBudget e p) (k : Fin L) :
    δ * x k ≤ W := by
  have hwealth : dot p e ≤ W := by
    calc
      dot p e ≤ ∑ j : Fin L, p j * W :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hW j) (hp.1.1 j)
      _ = W := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  calc
    δ * x k ≤ p k * x k := mul_le_mul_of_nonneg_right (hp.2 k) (hx.1 k)
    _ ≤ dot p x := by
      unfold dot dotProduct
      exact Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hp.1.1 j) (hx.1 j))
        (Finset.mem_univ k)
    _ ≤ dot p e := hx.2
    _ ≤ W := hwealth

/-- The derived bounding box does not change the household's full budget. -/
theorem fullBudget_eq_cappedBudget_of_floor {δ W : ℝ} {p e : Bundle L}
    (hδ : 0 < δ) (hp : p ∈ floorPrices δ) (hW : ∀ k, e k ≤ W) :
    fullBudget e p = cappedBudget e (fun _ => W / δ) p := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨hx.1, fun k => ?_⟩, hx.2⟩
    exact (le_div_iff₀ hδ).mpr (by
      simpa only [mul_comm] using fullBudget_coord_bound hδ hp hW hx k)
  · intro hx
    exact ⟨hx.1.1, hx.2⟩

/-- A floor-constrained auctioneer gives an approximate resource bound.
The right side tends to zero with the price floor provided excess demand
has the stated common lower bound. No household optimization is assumed
here: its aggregate affordability is the hypothesis `hprice`. -/
theorem floor_auction_excess_bound {δ E : ℝ} {p z : Bundle L}
    (hδ : 0 ≤ δ) (hsize : 0 ≤ 1 - (L : ℝ) * δ)
    (hprice : dot p z ≤ 0) (hsum : -E ≤ ∑ j, z j)
    (hmax : ∀ q ∈ floorPrices δ, dot q z ≤ dot p z) (k : Fin L) :
    (1 - (L : ℝ) * δ) * z k ≤ δ * E := by
  classical
  let c : ℝ := 1 - (L : ℝ) * δ
  let q : Bundle L := fun j => δ + if j = k then c else 0
  have hqsum : (∑ j, q j) = 1 := by
    have hspike : (∑ j : Fin L, if j = k then c else 0) = c := by simp
    calc
      (∑ j, q j) = (L : ℝ) * δ + c := by
        simp only [q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hspike]
      _ = 1 := by
        dsimp [c]
        ring
  have hqlower (j : Fin L) : δ ≤ q j := by
    by_cases hj : j = k
    · have h : δ ≤ δ + c := le_add_of_nonneg_right hsize
      simpa [q, hj] using h
    · simp [q, hj]
  have hq : q ∈ floorPrices δ :=
    ⟨⟨fun j => hδ.trans (hqlower j), hqsum⟩, hqlower⟩
  have hdot : dot q z = δ * (∑ j, z j) + c * z k := by
    have hspike : (∑ j : Fin L, (if j = k then c else 0) * z j) = c * z k := by
      simp [ite_mul]
    calc
      dot q z = (∑ j : Fin L, δ * z j) +
          (∑ j : Fin L, (if j = k then c else 0) * z j) := by
        simp only [dot, dotProduct, q, add_mul, Finset.sum_add_distrib]
      _ = δ * (∑ j, z j) + c * z k := by rw [← Finset.mul_sum, hspike]
  have hle := (hmax q hq).trans hprice
  rw [hdot] at hle
  have hlow := mul_le_mul_of_nonneg_left hsum hδ
  dsimp [c] at hle
  linarith

end MathEconLib.GeneralEquilibrium.PureExchange.Internal
