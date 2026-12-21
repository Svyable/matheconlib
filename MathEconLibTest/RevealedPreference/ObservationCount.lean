/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.ObservationCount

/-!
# Eight observations cannot implement all patterns with three forbidden incomes
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

#print axioms MathEconLib.RevealedPreference.three_le_card_of_full_empty
#print axioms MathEconLib.RevealedPreference.isLeast_wgarp_observation_count

example (p : Bundle 4) (hp : ∀ i, 0 < p i) :
    ¬ (∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S → B.card = 3 →
      ∃ (I : Type) (_ : Fintype I) (D : Dataset 4 I), Fintype.card I ≤ 8 ∧ WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle 4) (hx : Nonnegative x), dot p x = w →
          (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B)) := by
  intro h
  have bad : 3 * 3 ≤ (8 : ℕ) :=
    (isLeast_wgarp_observation_count (by decide : 3 ≤ 4) p hp 3).2 h
  omega

#print axioms MathEconLib.RevealedPreference.twice_income_lt_sum_of_empty
#print axioms MathEconLib.RevealedPreference.income_ratio_of_three_empty
#print axioms MathEconLib.RevealedPreference.exists_wgarp_empty_interval
#print axioms MathEconLib.RevealedPreference.wgarp_empty_interval_iff

-- Three purchases can exclude every budget from 100 through 149.
example (p : Bundle 4) (hp : ∀ i, 0 < p i) :
    ∃ D : Dataset 4 (Fin 3), WGARP D ∧
      ∀ (x : Bundle 4) (hx : Nonnegative x), dot p x ∈ Set.Icc 100 149 →
        ¬ WGARP (D.withPurchase p hp x hx) := by
  exact (wgarp_empty_interval_iff (by decide : 3 ≤ 4) p hp 100 149 (by norm_num)
    (by norm_num)).mpr (by norm_num)

-- At 150 even excluding just the endpoints is impossible.
example (p : Bundle 4) (hp : ∀ i, 0 < p i) (D : Dataset 4 (Fin 3)) (hD : WGARP D)
    (h : ∀ x (hx : Nonnegative x), dot p x = 100 → ¬ WGARP (D.withPurchase p hp x hx)) :
    ∃ (x : Bundle 4) (hx : Nonnegative x), dot p x = 150 ∧ WGARP (D.withPurchase p hp x hx) := by
  by_contra bad
  have bound := income_ratio_of_three_empty (by decide : 0 < 4) (by simp) D hD p hp
    100 150 (by norm_num) h (fun x hx e ok => bad ⟨x, hx, e, ok⟩)
  norm_num at bound

#print axioms MathEconLib.RevealedPreference.income_ratio_of_four_empty
#print axioms MathEconLib.RevealedPreference.exists_wgarp_four_empty_interval
#print axioms MathEconLib.RevealedPreference.wgarp_four_empty_interval_iff
#print axioms MathEconLib.RevealedPreference.isLeast_four_empty_interval

-- Four purchases suffice at the old cutoff and arbitrarily close to the new one.
example (p : Bundle 5) (hp : ∀ i, 0 < p i) (w : ℝ) (lo : 150 ≤ w) (hi : w < 175) :
    ∃ D : Dataset 5 (Fin 4), WGARP D ∧
      ∀ (x : Bundle 5) (hx : Nonnegative x), dot p x ∈ Set.Icc 100 w →
        ¬ WGARP (D.withPurchase p hp x hx) := by
  exact (wgarp_four_empty_interval_iff (by decide : 4 ≤ 5) p hp 100 w (by norm_num)
    (by linarith)).mpr (by linarith)

-- At equality no four-observation history can exclude the entire interval.
example (p : Bundle 4) (hp : ∀ i, 0 < p i) :
    ¬ ∃ D : Dataset 4 (Fin 4), WGARP D ∧
      ∀ (x : Bundle 4) (hx : Nonnegative x), dot p x ∈ Set.Icc 100 175 →
        ¬ WGARP (D.withPurchase p hp x hx) := by
  rw [wgarp_four_empty_interval_iff (by decide : 4 ≤ 4) p hp 100 175 (by norm_num) (by norm_num)]
  norm_num

#print axioms MathEconLib.RevealedPreference.exists_wgarp_four_empty_three_goods

-- The mixed fourth purchase works with three goods even beyond 150/100.
example (p : Bundle 3) (hp : ∀ i, 0 < p i) :
    ∃ D : Dataset 3 (Fin 4), WGARP D ∧
      ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc 100 166 →
        ¬ WGARP (D.withPurchase p hp x hx) := by
  obtain ⟨D, hD, H⟩ := exists_wgarp_four_empty_three_goods p hp 100 166 (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨D, hD, fun x hx e ok => e.1.not_gt ((H x hx e.2).mp ok)⟩

#print axioms MathEconLib.RevealedPreference.outside_cone_of_five_thirds
#print axioms MathEconLib.RevealedPreference.wgarp_empty_interval_in_cone_iff

-- At the critical ratio the late observation must add a new direction.
example (D : Dataset 3 (Fin 4)) (hD : WGARP D) (p : Bundle 3) (hp : ∀ i, 0 < p i)
    (empty : ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc 3 5 →
      ¬ WGARP (D.withPurchase p hp x hx)) :
    ∃ d, 4 < dot p (D.choice d) ∧ dot p (D.choice d) ≤ 9 / 2 ∧
      ∀ r : Fin 4 → ℝ, (∀ i, 0 ≤ r i) → r d = 0 →
        D.choice d ≠ ∑ i, r i • D.choice i := by
  obtain ⟨d, lo, hi, _, no⟩ := outside_cone_of_five_thirds (by decide : 0 < 3)
    D hD p hp 3 5 (by norm_num) (by norm_num) empty
  exact ⟨d, by linarith, by linarith, no⟩

#print axioms MathEconLib.RevealedPreference.income_ratio_of_four_empty_three_goods

-- The dimension-free 7/4 estimate permits 173/100. Three goods rule it out.
example (D : Dataset 3 (Fin 4)) (hD : WGARP D) (p : Bundle 3) (hp : ∀ i, 0 < p i) :
    ∃ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc 100 173 ∧
      WGARP (D.withPurchase p hp x hx) := by
  by_contra bad
  have h := income_ratio_of_four_empty_three_goods D hD p hp 100 173 (by norm_num)
    (fun x hx e ok => bad ⟨x, hx, e, ok⟩)
  norm_num at h

#print axioms MathEconLib.RevealedPreference.income_ratio_three_goods_sharp
#print axioms MathEconLib.RevealedPreference.wgarp_four_empty_three_goods_iff

-- The sharp endpoint is excluded even when the late purchase is mixed arbitrarily.
example (D : Dataset 3 (Fin 4)) (hD : WGARP D) (p : Bundle 3) (hp : ∀ i, 0 < p i) :
    ∃ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc 3 5 ∧
      WGARP (D.withPurchase p hp x hx) := by
  by_contra bad
  have h := income_ratio_three_goods_sharp D hD p hp 3 5 (by norm_num)
    (fun x hx e ok => bad ⟨x,hx,e,ok⟩)
  norm_num at h

example (p : Bundle 3) (hp : ∀ i, 0 < p i) :
    ∃ D : Dataset 3 (Fin 4), WGARP D ∧
      ∀ (x : Bundle 3) (hx : Nonnegative x), dot p x ∈ Set.Icc 300 499 →
        ¬ WGARP (D.withPurchase p hp x hx) :=
  (wgarp_four_empty_three_goods_iff p hp 300 499 (by norm_num) (by norm_num)).mpr (by norm_num)

#print axioms MathEconLib.RevealedPreference.isLeast_four_empty_three_goods_iff
