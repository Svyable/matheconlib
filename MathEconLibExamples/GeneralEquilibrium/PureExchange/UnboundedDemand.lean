/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GeneralEquilibrium.PureExchange.Linear
public import MathEconLib.GeneralEquilibrium.PureExchange.FloorBudget

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full demand need not have a compact image on positive prices

Reuse Victor H. Aguiar's actual continuous, ordinary-convex, strongly
monotone sum preference. With one unit of each good, normalized prices
`(1/t, (t-1)/t)` for `t ≥ 2` support a full-budget optimum `(t, 0)`.
Positive prices alone therefore do not give a uniformly bounded demand image.
-/

@[expose] public noncomputable section

open scoped BigOperators
open MathEconLib.RevealedPreference

namespace MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear

open Internal

/-- At every positive lower-price scale, a household may buy only the cheap good. -/
theorem cheapGood_optimal (t : ℝ) (ht : 2 ≤ t) :
    ∃ (p : Bundle 2) (x : Orthant 2), p ∈ priceSimplex ∧
      (∀ k, 0 < p k) ∧ x ∈ demand sumPreference (1 : Bundle 2) p ∧ x.val 0 = t := by
  have htpos : 0 < t := by linarith
  let p : Bundle 2 := ![1 / t, (t - 1) / t]
  let x : Orthant 2 := ⟨![t, 0], by
    intro k
    fin_cases k
    · exact htpos.le
    · exact le_rfl⟩
  have hpos (k : Fin 2) : 0 < p k := by
    fin_cases k
    · exact one_div_pos.mpr htpos
    · exact div_pos (by linarith) htpos
  have hsum : (∑ k, p k) = 1 := by
    calc
      (∑ k, p k) = 1 / t + (t - 1) / t := by simp [p, Fin.sum_univ_succ]
      _ = 1 := by rw [← add_div, show 1 + (t - 1) = t by ring, div_self htpos.ne']
  have hw : dot p (1 : Bundle 2) = 1 := by
    simpa [dot, dotProduct] using hsum
  have hcost : dot p x.val = 1 := by
    calc
      dot p x.val = (1 / t) * t := by
        simp [p, x, dot, dotProduct, Fin.sum_univ_succ]
      _ = 1 := by field_simp [htpos.ne']
  have hvalue : dot (1 : Bundle 2) x.val = t := by
    simp [x, dot, dotProduct, Fin.sum_univ_succ]
  refine ⟨p, x, ⟨fun k => (hpos k).le, hsum⟩, hpos,
    (mem_demand _ _ _ _).mpr ⟨?_, ?_⟩, rfl⟩
  · change dot p x.val ≤ dot p (1 : Bundle 2)
    rw [hcost, hw]
  · intro y hy
    change dot p y.val ≤ dot p (1 : Bundle 2) at hy
    rw [hw] at hy
    have hc : t * dot p y.val = y.val 0 + (t - 1) * y.val 1 := by
      calc
        t * dot p y.val = t * ((1 / t) * y.val 0 + ((t - 1) / t) * y.val 1) := by
          simp [p, dot, dotProduct, Fin.sum_univ_succ]
        _ = y.val 0 + (t - 1) * y.val 1 := by field_simp [htpos.ne'] <;> ring
    have hbudget := mul_le_mul_of_nonneg_left hy htpos.le
    rw [hc, mul_one] at hbudget
    have hy1 : 0 ≤ y.val 1 := y.property 1
    have hscore : y.val 0 + y.val 1 ≤ t := by
      nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) hy1]
    apply (sumPreference_le _ _).mpr
    rw [hvalue]
    simpa [dot, dotProduct, Fin.sum_univ_succ] using hscore

/-- No finite coordinate bound contains all full demands at positive
normalized prices, even for a preference satisfying the existing
regularity assumptions. -/
theorem no_uniform_fullDemand_bound (B : ℝ) :
    ∃ (p : Bundle 2) (x : Orthant 2), p ∈ priceSimplex ∧
      (∀ k, 0 < p k) ∧ x ∈ demand sumPreference (1 : Bundle 2) p ∧ B < x.val 0 := by
  let t : ℝ := max 2 (B + 1)
  obtain ⟨p, x, hp, hpos, hx, ht⟩ := cheapGood_optimal t (le_max_left _ _)
  exact ⟨p, x, hp, hpos, hx, by rw [ht]; dsimp [t]; linarith [le_max_right 2 (B + 1)]⟩

/-- This is a counterexample under the actual pure-exchange regularity
predicate, not a discontinuous or satiated preference. -/
theorem regularity_does_not_bound_fullDemand :
    PreferenceRegularity sumPreference ∧
      ∀ B : ℝ, ∃ (p : Bundle 2) (x : Orthant 2), p ∈ priceSimplex ∧
        (∀ k, 0 < p k) ∧ x ∈ demand sumPreference (1 : Bundle 2) p ∧ B < x.val 0 :=
  ⟨sumPreference_regularity, no_uniform_fullDemand_bound⟩

end MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear
