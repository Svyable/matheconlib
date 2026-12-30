/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.DynamicProgramming.HistoryOnline
import Mathlib.Tactic.NormNum

/-! Read/replay regressions: two actions need not mean two streaming states. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.HistoryGarbling

example (d : ℕ → Unit → Bool) (u : ℕ → Unit → Bool → Option Bool → Unit)
    (h : ∀ w : Fin 1 → Bool,
      replayOutput d u 1 (registerAlong u () (readHistory w)) 1 = List.ofFn w) : False := by
  have hc := read_replay_register_lower d u () 1 h
  norm_num at hc

example (d : ℕ → Fin 2 → Bool) (u : ℕ → Fin 2 → Bool → Option Bool → Fin 2)
    (h : ∀ w : Fin 2 → Bool,
      replayOutput d u 2 (registerAlong u 0 (readHistory w)) 2 = List.ofFn w) : False := by
  have hc := read_replay_register_lower d u 0 2 h
  norm_num at hc

private def twoStateDecoder (t : ℕ) (l : Bool) : Bool :=
  if t = 0 then false else l

private def twoStateUpdate (_ : ℕ) (l : Bool) (_ : Bool) (y : Option Bool) : Bool :=
  y.getD l

example (w : Fin 1 → Bool) :
    replayOutput twoStateDecoder twoStateUpdate 1
      (registerAlong twoStateUpdate false (readHistory w)) 1 = List.ofFn w := by
  rfl
