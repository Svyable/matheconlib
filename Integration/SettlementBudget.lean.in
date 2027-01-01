/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.AssetClearing
public import WaveLib.Seed.PanelDrift
public import EnergyLib.Reliability.ExpansionRate
public import AgriLib.CappedIrrigation
import Mathlib.Tactic.Linarith

/-!
# Joint procurement after multi-asset settlement

The available appropriation is a function of the clearing vector. A planner
purchases a signed transfer, a water supply and a uniform error reserve for
a gain estimate. Water and error exposure are measured in budget units.
The three purchases share a budget but have no other physical coupling.
-/

public section
namespace MathEconLib.Examples.Choice.SettlementBudget

open Finset MathEconLib.Examples.Choice.InterbankClearing
open WaveLib.Metrics.Drift EnergyLib.Grid AgriLib.WaterIrrigation

variable {Bank Asset J Line FieldId : Type*} [Fintype Bank] [Fintype Asset]
  [Fintype Line] [Nonempty Line] [Fintype FieldId] {N : ℕ}

/-- Unique settlement and an exact post-settlement procurement test.
The field bottleneck and the overlap condition cannot be bought away. -/
theorem settlement_budget_iff
    (k : Bank × Asset → Bank × Asset → ℝ) (face cash floor : Bank × Asset → ℝ)
    (price : Asset → ℝ) (hk : ∀ j i, 0 ≤ k j i) (hw : ∀ x, 0 < price x)
    (leak : ∀ j, (∑ i : Bank × Asset, price i.2 * k j i) < price j.2)
    (hf : ∀ i, 0 ≤ face i) (hfloor : ∀ i, 0 ≤ floor i)
    (budget : (Bank × Asset → ℝ) → ℝ)
    (A : Set (Set J)) (hA : A.Nonempty)
    {t x : Fin N → ℝ} {ε : ℝ} {l r m : Fin N}
    (he : 0 ≤ ε) (hl : t l = 0) (hr : t r = 1) (hm : 0 ≤ t m ∧ t m ≤ 1)
    (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m)
    (g F c : Line → ℝ) (T : ℝ) (hG : ∀ i, 0 < g i) (hc : ∀ i, 0 ≤ c i)
    (need cap : FieldId → ℝ) (b : ℝ) (hn : ∀ i, 0 ≤ need i) (hu : ∀ i, 0 ≤ cap i) :
    ∃! p, clears k face cash floor p ∧
      ((∃ (R s : ℝ) (D : (J → Fin N → ℝ) → ℝ) (a : FieldId → ℝ) (z : Line → ℝ) (d : ℝ),
        (∀ y v, PanelFits A t x y ε v → |D y - v| ≤ R) ∧
        0 ≤ s ∧ (∀ i, 0 ≤ a i ∧ a i ≤ cap i) ∧ (∑ i, a i) ≤ s ∧
        allocationDeficit need a ≤ b ∧ (∀ i, 0 ≤ z i) ∧
        ParallelFeasible g (fun i => F i + z i) d ∧ parallelTransfer g d = T ∧
        (∑ i, c i * z i) + R + s ≤ budget p) ↔
      (∀ S ∈ A, ∀ U ∈ A, ∃ j ∈ S, j ∈ U) ∧
      (∑ i, max 0 (need i - cap i)) ≤ b ∧
      (∑ i, c i * ratingTopUp g F (T / ∑ j, g j) i) + 2 * ε / gap t x l r m +
        max 0 ((∑ i, need i) - b) ≤ budget p) := by
  obtain ⟨p, hp, uniq⟩ := asset_clearing k face cash floor price hk hw leak hf hfloor
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => uniq q hq.1⟩
  let radius := 2 * ε / gap t x l r m
  let water := max 0 ((∑ i, need i) - b)
  let cost := ∑ i, c i * ratingTopUp g F (T / ∑ j, g j) i
  constructor
  · rintro ⟨R, s, D, a, z, d, hD, hs, ha, hsum, hb, hz, hfeas, ht, hbudget⟩
    obtain ⟨meet, hR⟩ := (panel_radius_iff A hA he hl hr hm hg hmax).mp ⟨D, hD⟩
    obtain ⟨hsup, hcap⟩ := (capped_deficit_iff need cap s b hn hu hs).mp
      ⟨a, ha, hsum, hb⟩
    have hwater : water ≤ s := max_le hs (by linarith only [hsup])
    have hcost : cost ≤ ∑ i, c i * z i :=
      (schedule_cost_iff g F c T _ hG hc).mp ⟨z, d, hz, hfeas, ht, le_rfl⟩
    exact ⟨meet, hcap, (add_le_add (add_le_add hcost hR) hwater).trans hbudget⟩
  · rintro ⟨meet, hcap, hbudget⟩
    obtain ⟨D, hD⟩ := (panel_radius_iff A hA (R := radius) he hl hr hm hg hmax).mpr
      ⟨meet, le_rfl⟩
    have hs : 0 ≤ water := le_max_left _ _
    have hsup : (∑ i, need i) - water ≤ b := by
      have h : (∑ i, need i) - b ≤ water := le_max_right _ _
      linarith only [h]
    obtain ⟨a, ha, hsum, hb⟩ := (capped_deficit_iff need cap water b hn hu hs).mpr
      ⟨hsup, hcap⟩
    obtain ⟨z, d, hz, hfeas, ht, hcost⟩ :=
      (schedule_cost_iff g F c T cost hG hc).mpr le_rfl
    exact ⟨radius, water, D, a, z, d, hD, hs, ha, hsum, hb, hz, hfeas, ht,
      (add_le_add (add_le_add hcost (le_refl radius)) (le_refl water)).trans hbudget⟩

end MathEconLib.Examples.Choice.SettlementBudget
