/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.ComparativeStatics.RobustSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A two-action policy switch

Both actions pay zero at the lower parameter. At the higher parameter, the high
action pays two and the low action pays zero. A unit error can turn the gain into
a tie, permitting a downward selection. Larger errors can force a strict reversal.
-/

-- This test module only contains local examples.
set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.Preferences MathEconLib.ComparativeStatics

namespace RobustSelectionTest

private noncomputable def high (a : Bool) : ℝ := if a then 2 else 0

-- The exact error radius for every tie-breaking choice.
example {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ f g : Bool → ℝ, (∀ z ∈ Set.univ, |f z - 0| ≤ ε) →
      (∀ z ∈ Set.univ, |g z - high z| ≤ ε) →
      ∀ x ∈ maximizers (Preference.ofUtility f) Set.univ,
      ∀ y ∈ maximizers (Preference.ofUtility g) Set.univ, x ≤ y) ↔ ε < 1 := by
  rw [robust_maximizers_le_iff (u := fun _ ↦ 0) (v := high) hε]
  constructor
  · intro h
    rcases h true (Set.mem_univ _) false (Set.mem_univ _) (by decide) with
      ⟨z, _, hz⟩ | ⟨z, _, hz⟩
    · linarith
    · cases z <;> norm_num [high] at hz <;> linarith
  · intro h x _ y _ hxy
    cases x <;> cases y <;> try exact (hxy (by decide)).elim
    refine Or.inr ⟨true, Set.mem_univ _, ?_⟩
    norm_num [high]
    linarith

-- At the boundary both high-parameter payoffs can equal one.
example : (∀ z : Bool, |(1 : ℝ) - high z| ≤ 1) ∧
    false ∈ maximizers (Preference.ofUtility (fun _ : Bool ↦ (1 : ℝ))) Set.univ := by
  refine ⟨fun z ↦ ?_, (mem_maximizers_ofUtility _).mpr ⟨Set.mem_univ _, isMaxOn_const⟩⟩
  cases z <;> norm_num [high]

-- Opposite errors in the two payoffs strictly reverse the high-parameter ranking exactly here.
example (ε : ℝ) : high true - ε < high false + ε ↔ 1 < ε := by
  norm_num [high]
  constructor <;> intro h <;> linarith

end RobustSelectionTest
