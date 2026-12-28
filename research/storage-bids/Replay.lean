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
