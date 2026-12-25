/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.FairDivision.Compression

open MathEconLib.FairDivision

-- The bound is exclusive. Four goods require at most 1457 tickets per good.
example : weightLimit 4 = 1458 := by decide

-- The checked equivalence lifts a finite computation to all nonnegative real values.
example : CompleteEFX Bool Unit := by
  apply checkCompleteEFX_eq_true.mp
  decide +kernel

-- A nonempty set of goods cannot be completely assigned to zero agents.
example : ¬ CompleteEFX Empty Unit := by
  rw [← checkCompleteEFX_eq_true]
  decide +kernel
