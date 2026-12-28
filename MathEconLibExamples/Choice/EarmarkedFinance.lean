/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.DevelopmentFinance
public import MathEconLib.Competition.BilateralBargaining
import Mathlib.Tactic.Linarith

/-!
# Lossy reallocation of earmarked development grants

Two programs have independent minimum cash requirements as in
DevelopmentFinance. A transfer costs its sender the whole amount and delivers
only a fraction to its recipient. One transfer direction is chosen. We price
the exact additional donor appropriation at the short program.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.EarmarkedFinance

open DevelopmentFinance Competition.BilateralBargaining

/-- An earmarked transfer must leave both programs adequately funded. -/
def Earmarked (P Q : ℝ → Prop) (eA eB ηAB ηBA : ℝ) : Prop :=
  (∃ t : ℝ, 0 ≤ t ∧ P (eA - t) ∧ Q (eB + ηAB * t)) ∨
  (∃ t : ℝ, 0 ≤ t ∧ Q (eB - t) ∧ P (eA + ηBA * t))

/-- The native bilateral participation condition is the exact funding test
after subtracting the two independent minimum requirements. -/
theorem earmarked_iff {P Q : ℝ → Prop} {a b eA eB ηAB ηBA : ℝ}
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z) :
    Earmarked P Q eA eB ηAB ηBA ↔
      Implementable ηAB ηBA (eA - a) (eB - b) := by
  unfold Earmarked Implementable LeftIR
  constructor
  · rintro (⟨t, ht, hA, hB⟩ | ⟨t, ht, hB, hA⟩)
    · exact Or.inl ⟨t, ht, by linarith [(hp _).mp hA], by linarith [(hq _).mp hB]⟩
    · exact Or.inr ⟨t, ht, by linarith [(hq _).mp hB], by linarith [(hp _).mp hA]⟩
  · rintro (⟨t, ht, hA, hB⟩ | ⟨t, ht, hB, hA⟩)
    · exact Or.inl ⟨t, ht, (hp _).mpr (by linarith), (hq _).mpr (by linarith)⟩
    · exact Or.inr ⟨t, ht, (hq _).mpr (by linarith), (hp _).mpr (by linarith)⟩

/-- With nonnegative delivery rates and a sufficient first earmark,
only the second program's residual shortfall can prevent funding. -/
theorem residual_iff {P Q : ℝ → Prop} {a b eA eB ηAB ηBA : ℝ}
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z)
    (hA : a ≤ eA) (hAB : 0 ≤ ηAB) (hBA : 0 ≤ ηBA) :
    Earmarked P Q eA eB ηAB ηBA ↔ b - eB ≤ ηAB * (eA - a) := by
  rw [earmarked_iff hp hq, implementable_iff hAB hBA]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · linarith [mul_nonneg hAB (sub_nonneg.mpr hA)]
  · intro h
    exact Or.inl ⟨sub_nonneg.mpr hA, by linarith⟩

/-- Additional donor funds are paid directly to program B. Their exact
minimum is its shortfall after maximal feasible lossy reallocation from A. -/
theorem topup_iff {P Q : ℝ → Prop} {a b eA eB ηAB ηBA g : ℝ}
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z)
    (hA : a ≤ eA) (hAB : 0 ≤ ηAB) (hBA : 0 ≤ ηBA) :
    (0 ≤ g ∧ Earmarked P Q eA (eB + g) ηAB ηBA) ↔
      max 0 (b - eB - ηAB * (eA - a)) ≤ g := by
  rw [residual_iff hp hq hA hAB hBA, max_le_iff]
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, by linarith⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, by linarith⟩

/-- The minimum direct donor top-up is attained. -/
theorem least_topup {P Q : ℝ → Prop} {a b eA eB ηAB ηBA : ℝ}
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z)
    (hA : a ≤ eA) (hAB : 0 ≤ ηAB) (hBA : 0 ≤ ηBA) :
    IsLeast {g : ℝ | 0 ≤ g ∧ Earmarked P Q eA (eB + g) ηAB ηBA}
      (max 0 (b - eB - ηAB * (eA - a))) := by
  refine ⟨(topup_iff hp hq hA hAB hBA).mpr le_rfl, ?_⟩
  intro g hg
  exact (topup_iff hp hq hA hAB hBA).mp hg

/-- A successful lossy interadministrative transfer also fits the original
frictionless pooled appropriation. The converse need not hold. -/
theorem pooled_of_earmarked {P Q : ℝ → Prop} {a b eA eB ηAB ηBA : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z)
    (hAB : ηAB ≤ 1) (hBA : ηBA ≤ 1)
    (h : Earmarked P Q eA eB ηAB ηBA) :
    Joint P Q (eA + eB) := by
  have h' := gross_gain_nonneg hAB hBA ((earmarked_iff hp hq).mp h)
  exact (joint_iff ha hb hp hq _).mpr (by linarith)

/-- At unit delivery in both directions, pooling and reallocation agree. -/
theorem frictionless_pooling {P Q : ℝ → Prop} {a b eA eB : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ z, P z ↔ a ≤ z) (hq : ∀ z, Q z ↔ b ≤ z) :
    Earmarked P Q eA eB 1 1 ↔ Joint P Q (eA + eB) := by
  rw [earmarked_iff hp hq, frictionless_iff, joint_iff ha hb hp hq]
  constructor <;> intro h <;> linarith

end MathEconLib.Examples.EarmarkedFinance
