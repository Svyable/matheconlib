/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic

/-! Scalable all-specialist complementarity against any fixed proper-coalition cap. -/

set_option linter.privateModule false

open MathEconLib.Examples.ActivityPortfolio.Delivery Finset

noncomputable section

/-- For every cap k and desired positive gain B, choose k+1 free specialists,
delivery scale R=κ+B, and coordination cost κ. The exact grand return is B.
No subset of cardinality at most k can produce a strictly positive raw gain. -/
example (k : ℕ) (B κ : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ) :
    IsGreatest ({0} ∪ (fun v => (κ + B) * v - κ) ''
      deliveryGains (fun _ : Fin (k + 1) => 0) univ) B ∧
    (∀ s : Finset (Fin (k + 1)), s.card ≤ k →
      ∀ v ∈ deliveryGains (fun _ : Fin (k + 1) => 0) s, v ≤ 0) ∧
    ∃ pay : Fin (k + 1) → ℝ, CoversCoalitions B pay ∧ ∀ i, 0 < pay i := by
  have hR : 0 ≤ κ + B := by linarith
  have hopt := collaborationWorth_optimal (F := Fin (k + 1)) (fun _ => 0)
    (by simp) (by simp) hR hκ univ
  refine ⟨?_, ?_, (strict_stable_split_iff (F := Fin (k + 1)) B).mpr hB⟩
  · simpa [collaborationWorth, hB.le, max_eq_right] using hopt
  · intro s hs v hv
    have hne : s ≠ (univ : Finset (Fin (k + 1))) := by
      intro h
      subst s
      simp at hs
    exact proper_gain_nonpos _ (by simp) hne hv
