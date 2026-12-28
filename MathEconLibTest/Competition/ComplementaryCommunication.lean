/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Competition.ComplementaryCommunication
import Mathlib.Tactic.NormNum

/-!
# Complementary communication regression
-/

set_option linter.privateModule false

open MathEconLib.Examples.ComplementaryCommunication
open MathEconLib.Competition.BilateralBargaining

example (dec : Unit → Fin 2 → Fin 2) :
    accuracy (fun _ => ()) dec = 1 / 2 :=
  accuracy_constant _ _ rfl

example : ∃ dec : Fin 2 → Fin 2 → Fin 2, accuracy id dec = 1 :=
  exists_perfect_decoder id (by decide)

example : LeftIR (3/4) (4/2) (-(3/2)) 2 := by
  norm_num [LeftIR]

example :
    (¬ ∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      Implementable (1/2) 1 (receiverGain 4 0 enc dec) (-(3/2))) ∧
    (∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      Implementable (3/4) 1 (receiverGain 4 0 enc dec) (-(3/2))) ∧
    (¬ ∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      StrictlyImplementable (3/4) 1 (receiverGain 4 0 enc dec) (-(3/2))) :=
  friction_obstruction
