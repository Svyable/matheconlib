/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A binding payment cap creates regret even for an implementable rule -/

set_option linter.privateModule false

open MathEconLib.Mechanism.DirectMechanism.Quasilinear

private noncomputable def value (_ s : Bool) : ℝ := if s then 2 else 0
private noncomputable def capped (s : Bool) : ℝ := if s then 1 else 0

example : RegretAtMost value id (value false) 0 := by
  intro t s
  simp [value]

example : IsLeast {ε | ∃ p, (∀ t, 0 ≤ p t ∧ p t ≤ capped t) ∧
    RegretAtMost value id p ε} 1 := by
  constructor
  · refine ⟨capped, fun t => ?_, fun t s => ?_⟩
    · cases t <;> norm_num [capped]
    · cases t <;> cases s <;> norm_num [capped, value]
  · rintro ε ⟨p, hp, hr⟩
    have h := hr false true
    have h₁ := (hp true).2
    norm_num [value, capped] at h h₁
    linarith [(hp false).1]

/-- With outside utility zero, no subsidies and ex-post IR set the two payment bounds. -/
example {T O : Type*} [Fintype T] (v : T → O → ℝ) (f : T → O)
    (h : ∀ t, 0 ≤ v t (f t)) (anchor : T) :
    ∃ x, IsLeast {ε | ∃ p, (∀ t, 0 ≤ p t ∧ p t ≤ v t (f t)) ∧ RegretAtMost v f p ε} x := by
  obtain ⟨_, _, _, hm, _⟩ := minimumRegret_bounded v f (fun _ => 0)
    (fun t => v t (f t)) h anchor
  exact ⟨_, hm⟩

#print axioms exists_bounded_payment_iff
#print axioms minimumRegret_bounded
