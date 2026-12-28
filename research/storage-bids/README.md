# Comparing storage bids after a price cut

An isolated client of EnergyLib ced1d0ff724a568efef8c146be5d70d59104a608
and MathEconLib 1ee874551d0cc1ef62903a16630e4cd9d5ee5296. The default build includes the native PriceCut example only.
The external application adds no Lake dependency. Prepared with OpenAI Codex.

Bo Cowgill suggested comparing full optimizer sets in
[the chain expansion discussion](https://github.com/matheconlib/matheconlib/issues/1181).
This is a separate scalar energy example. It does not settle the chain application.
The proof uses the native StrongSetLE from ForMathlib.Order.StrongSetOrder.
For a strict price cut, two optimality inequalities give a stronger result than
ordering the two sets. Every old quantity is at most every new quantity,
even for a finite nonconvex menu or a nonlinear fixed revenue function.
Equal prices can reverse arbitrary tie selections, but meet and join still work.
The menu and revenue must stay fixed. The comparison alone gives no existence.
EnergyLib.Storage.Bids.best supplies attainment for a nonnegative interval cap.


## What can explain a reversal?

With a fixed feasible menu and fixed revenue, if a price falls by $2/MWh and
purchases fall by 10 MWh, the two decisions together forgo at least $20.
For the menu {0,10} with revenue $3/MWh, buying 10 at $4 and zero at $2
loses $10 each time. This attains the bound. It cannot identify which decision
was worse. A changed cap or changed revenue invalidates this interpretation.

## Reproduce

Run bash research/storage-bids/check.sh from this repository with ENERGY
set to the absolute checkout of the EnergyLib commit above. Requires the
pinned Lake dependencies. Replay.lean is an external IO driver using Lean's
kernel replay on the ten roots and their dependencies in an empty environment.
No theorem imports the driver. Mutants.lean tests equal prices and a shrinking cap.


## Executable companion

The client, boundary checks and replay utility below run against a pinned external
checkout. The dedicated job extracts exactly these four blocks and checks them.
The three general theorems are ordinary project declarations in
MathEconLibExamples.ComparativeStatics.PriceCut, checked by both CI jobs.

### StorageOrder.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
module
public import MathEconLib.ForMathlib.Order.StrongSetOrder
public import EnergyLib.Storage.Bids
public import MathEconLibExamples.ComparativeStatics.PriceCut

/-! A fixed menu of quantities and a strict unit price cut order even tied optimizers.
No convexity, continuity or uniqueness is needed. -/
public section
namespace StorageOrder
open EnergyLib.Foundations.Planning

/-- EnergyLib's gross margin as a worked strong-set comparison on any fixed menu. -/
theorem storage_order (S : Set ℝ) (s r : ℝ) {p b : ℝ} (cut : b ≤ p) :
    StrongSetLE {x ∈ S | IsMaxOn (fun t => storageArbitrageMargin t p s r) S x}
      {y ∈ S | IsMaxOn (fun t => storageArbitrageMargin t b s r) S y} := by
  rintro x ⟨hx, ho⟩ y ⟨hy, hn⟩
  rcases lt_or_eq_of_le cut with h | rfl
  · simp only [storageArbitrageMargin, mul_sub] at ho hn
    have hxy := pair_order (R := fun t => t * (s*r)) h hx hy ho hn
    rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact ⟨⟨hx, by simpa only [storageArbitrageMargin, mul_sub] using ho⟩,
      ⟨hy, by simpa only [storageArbitrageMargin, mul_sub] using hn⟩⟩
  · rcases le_total x y with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
      exact ⟨⟨hx, ho⟩, ⟨hy, hn⟩⟩
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h]
      exact ⟨⟨hy, hn⟩, ⟨hx, ho⟩⟩
end StorageOrder
```

### Audit.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
module
import StorageOrder
import EnergyLib.Storage.Bids
#print axioms EnergyLib.Storage.Bids.break_even
#print axioms EnergyLib.Storage.Bids.best
#print axioms EnergyLib.Storage.Bids.gap
#print axioms EnergyLib.Storage.Bids.optimal_iff
#print axioms EnergyLib.Storage.Bids.quoted_spread_loss
#print axioms EnergyLib.Storage.Bids.zero_purchase
#print axioms StorageOrder.pair_order
#print axioms StorageOrder.storage_order
#print axioms StorageOrder.reversal_bound
#print axioms StorageOrder.reversal_tight
```

### Mutants.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
module
import StorageOrder
import EnergyLib.Storage.Bids
open EnergyLib.Foundations.Planning
-- Equal prices permit reversed choices.
example : IsMaxOn (fun t => storageArbitrageMargin t 81 100 (81/100))
    (Set.Icc 0 100) 100 ∧ IsMaxOn (fun t => storageArbitrageMargin t 81 100 (81/100))
    (Set.Icc 0 100) 0 ∧ ¬ (100 : ℝ) ≤ 0 := by
  norm_num [EnergyLib.Storage.Bids.optimal_iff (show (100 : ℝ) ∈ Set.Icc 0 100 by norm_num),
    EnergyLib.Storage.Bids.optimal_iff (show (0 : ℝ) ∈ Set.Icc 0 100 by norm_num)]
-- Strict price drop with changing cap.
example : IsMaxOn (fun t => storageArbitrageMargin t 2 3 1) (Set.Icc 0 2) 2 ∧
    IsMaxOn (fun t => storageArbitrageMargin t 1 3 1) (Set.Icc 0 1) 1 ∧ ¬ (2 : ℝ) ≤ 1 := by
  norm_num [EnergyLib.Storage.Bids.optimal_iff (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num),
    EnergyLib.Storage.Bids.optimal_iff (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
```

### Replay.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
import Lean
import Lean.Replay
open Lean

-- External IO driver, like LeanChecker.lean. No proof imports this file.
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := #[`EnergyLib.Storage.Bids.break_even, `EnergyLib.Storage.Bids.gap,
    `EnergyLib.Storage.Bids.best, `EnergyLib.Storage.Bids.optimal_iff,
    `EnergyLib.Storage.Bids.quoted_spread_loss, `EnergyLib.Storage.Bids.zero_purchase,
    `StorageOrder.pair_order, `StorageOrder.storage_order, `StorageOrder.reversal_bound,
    `StorageOrder.reversal_tight]
  withImportModules #[{module := `StorageOrder}] {} fun e => do
    let mut todo := roots
    let mut cs : Std.HashMap Name ConstantInfo := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if cs.contains n then continue
      let some ci := e.find? n | throw <| IO.userError s!"missing {n}"
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsupported {n}"
      cs := cs.insert n ci
      for k in ci.getUsedConstantsAsSet do todo := todo.push k
      if let .inductInfo i := ci then
        todo := todo ++ i.all.toArray ++ i.ctors.toArray
      if let .axiomInfo _ := ci then
        IO.println s!"axiom {n}"
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throw <| IO.userError s!"unexpected axiom {n}"
    IO.println s!"Replaying {cs.size} constants"
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    for n in roots do
      let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"missing theorem {n}"
      IO.println s!"PASS {n}"
```
