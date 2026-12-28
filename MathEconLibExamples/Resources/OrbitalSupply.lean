/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Launch prices and the location of production

Compare two independent decisions at the same price per unit of mass to one destination.
For a given orbital order, a local plant can displace part of an Earth shipment.
For a given computing workload, the entire job can move between Earth and orbit.
All costs cover the same planning period. Capacity is divisible and launch prices are
linear. The examples use hypothetical units and assume equivalent delivered quality.
-/

@[expose] public section

namespace MathEconLibExamples.OrbitalSupply

noncomputable section

/-- A mine or processing plant. Costs per unit refer to usable output at destination.
For ore, local cost includes recovery losses. For liquid oxygen, imported mass can
exceed one per delivered unit because of storage losses. -/
structure Plant where
  demand : ℝ
  capacity : ℝ
  setup : ℝ
  equipmentMass : ℝ
  earthUnit : ℝ
  shippedMass : ℝ
  localUnit : ℝ

/-- Maximum useful production. -/
def limit (s : Plant) : ℝ := min s.demand s.capacity

/-- Cost of serving the entire order from Earth. -/
def imports (s : Plant) (p : ℝ) : ℝ := s.demand * (s.earthUnit + p * s.shippedMass)

/-- Opening the plant incurs the fixed cost even if it then sits idle. -/
def opened (s : Plant) (p x : ℝ) : ℝ :=
  s.setup + p * s.equipmentMass + x * s.localUnit +
    (s.demand - x) * (s.earthUnit + p * s.shippedMass)

/-- Some feasible production plan strictly improves on imports. -/
def profitable (s : Plant) (p : ℝ) : Prop :=
  ∃ x, 0 ≤ x ∧ x ≤ limit s ∧ opened s p x < imports s p

variable (s : Plant) (p : ℝ)

/-- Savings from any output, separating the operating margin from entry costs. -/
theorem savings (x : ℝ) :
    imports s p - opened s p x =
      x * (s.earthUnit + p * s.shippedMass - s.localUnit) -
        (s.setup + p * s.equipmentMass) := by
  unfold imports opened
  ring

/-- A profitable plan implies a positive operating margin, so testing the largest
feasible output suffices. The criterion also covers zero demand or capacity. -/
theorem profitable_iff (hq : 0 ≤ limit s) (hf : 0 ≤ s.setup + p * s.equipmentMass) :
    profitable s p ↔
      s.setup + limit s * (s.localUnit - s.earthUnit) <
        p * (limit s * s.shippedMass - s.equipmentMass) := by
  have full := savings s p (limit s)
  constructor
  · rintro ⟨x, hx, hcap, hsave⟩
    have gain := savings s p x
    have hm : 0 < s.earthUnit + p * s.shippedMass - s.localUnit := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hx h]
    linarith [mul_le_mul_of_nonneg_right hcap hm.le]
  · intro h
    exact ⟨limit s, hq, le_rfl, by linarith⟩

/-- Equal service includes any required communications and cooling. Orbital costs
exclude freight. Solar generation and storage are charged to the orbital job. -/
structure Compute where
  earthCost : ℝ
  orbitalOperations : ℝ
  solarCost : ℝ
  hardwareMass : ℝ

/-- Delivered cost for the orbital alternative. -/
def orbit (c : Compute) (price : ℝ) : ℝ :=
  c.orbitalOperations + c.solarCost + price * c.hardwareMass

/-- If local supply saves launch mass, both projects strictly win exactly inside
an open price interval. An empty interval rules out joint strict savings. -/
theorem both_iff (c : Compute) (hq : 0 ≤ limit s)
    (hf : 0 ≤ s.setup + p * s.equipmentMass)
    (hm : s.equipmentMass < limit s * s.shippedMass) (hc : 0 < c.hardwareMass) :
    profitable s p ∧ orbit c p < c.earthCost ↔
      (s.setup + limit s * (s.localUnit - s.earthUnit)) /
        (limit s * s.shippedMass - s.equipmentMass) < p ∧
      p < (c.earthCost - c.orbitalOperations - c.solarCost) / c.hardwareMass := by
  rw [profitable_iff s p hq hf, div_lt_iff₀ (sub_pos.mpr hm), lt_div_iff₀ hc]
  unfold orbit
  exact and_congr Iff.rfl (by constructor <;> intro h <;> linarith)

/-- Earth liquefaction cost and launch freight are paid on the loaded mass.
This accounting applies separately to LNG and liquid oxygen. -/
def delivered (unitCost freight retention : ℝ) : ℝ := (unitCost + freight) / retention

/-- Maximum freight charge for a delivered liquid to compete with a local quote.
At zero retention there is no delivery and the comparison is inapplicable. -/
theorem delivered_le_iff (unitCost freight retention quote : ℝ) (hr : 0 < retention) :
    delivered unitCost freight retention ≤ quote ↔ freight ≤ quote * retention - unitCost := by
  rw [delivered, div_le_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- A capacity-limited mineral mine displaces six units of cargo with two units of
machinery. The mine needs freight above three. The data center needs it below five. -/
theorem mineral_window (hp : 0 ≤ p) :
    profitable ⟨10, 6, 6, 2, 1, 1, 2⟩ p ∧ orbit ⟨20, 7, 3, 2⟩ p < 20 ↔
      3 < p ∧ p < 5 := by
  rw [both_iff _ _ ⟨20, 7, 3, 2⟩ (by norm_num [limit]) (by dsimp; linarith)
    (by norm_num [limit]) (by norm_num)]
  norm_num [limit]

/-- A rocket operator buys fixed amounts of LNG and liquid oxygen. Only oxygen
can be replaced locally. The common LNG bill cancels even with different losses. -/
theorem oxygen_switch (gasQty gasCost gasRetention oxygenQty oxygenCost retention
    localQuote fixed : ℝ) (hr : 0 < retention) :
    gasQty * delivered gasCost p gasRetention + fixed + oxygenQty * localQuote <
      gasQty * delivered gasCost p gasRetention + oxygenQty * delivered oxygenCost p retention ↔
      (fixed + oxygenQty * localQuote) * retention < oxygenQty * (oxygenCost + p) := by
  rw [add_assoc, add_lt_add_iff_left, delivered, ← mul_div_assoc, lt_div_iff₀ hr]

/-- With a loaded cost of eight and a local quote of nine, losing a fifth of the
shipment reverses the ranking for a unit order. -/
theorem loss_reversal :
    delivered 5 3 1 < 9 ∧ 9 < delivered 5 3 (4 / 5) := by
  norm_num [delivered]

end

end MathEconLibExamples.OrbitalSupply
