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

#print axioms MathEconLib.RevealedPreference.wgarp_cycle_band
#print axioms MathEconLib.RevealedPreference.wgarp_recovery_bound
#print axioms MathEconLib.RevealedPreference.wgarp_empty_recovery_iff
#print axioms MathEconLib.RevealedPreference.wgarp_nearby
#print axioms MathEconLib.RevealedPreference.five_le_of_separated
#print axioms MathEconLib.RevealedPreference.exists_five_separated

-- With full demand at 200, the first excluded income 100 allows 119.
example (p : Bundle 3) (hp : ∀ i, 0 < p i) :
    ∃ D : Dataset 3 (Fin 3), WGARP D ∧
      (∀ x (hx : Nonnegative x), dot p x ≤ 119 →
        (WGARP (D.withPurchase p hp x hx) ↔ dot p x < 100)) ∧
      ∀ x (hx : Nonnegative x), 200 ≤ dot p x → WGARP (D.withPurchase p hp x hx) := by
  exact (wgarp_empty_recovery_iff le_rfl p hp 100 119 200 (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num)

-- Recovery at 200 rules out even just the two endpoints at equality.
example (p : Bundle 3) (hp : ∀ i, 0 < p i) (D : Dataset 3 (Fin 3)) (hD : WGARP D)
    (lo : ∀ x (hx : Nonnegative x), dot p x = 100 → ¬ WGARP (D.withPurchase p hp x hx))
    (hi : ∀ x (hx : Nonnegative x), dot p x = 120 → ¬ WGARP (D.withPurchase p hp x hx))
    (full : ∀ x (hx : Nonnegative x), dot p x = 200 → WGARP (D.withPurchase p hp x hx)) :
    False := by
  have h := wgarp_recovery_bound (by decide) D hD p hp 100 120 200 (by norm_num)
    (by norm_num) (by norm_num) lo hi full
  norm_num at h

-- The separated example has exact minimum five at unit prices.
example : IsLeast {k : ℕ | ∃ D : Dataset 3 (Fin k), WGARP D ∧
    (∀ x (hx : Nonnegative x), dot (fun _ => 1) x = 0.5 →
      WGARP (D.withPurchase (fun _ => 1) (fun _ => one_pos) x hx)) ∧
    ∀ x (hx : Nonnegative x), dot (fun _ => 1) x = 1 ∨ dot (fun _ => 1) x = 4 →
      ¬ WGARP (D.withPurchase (fun _ => 1) (fun _ => one_pos) x hx)} 5 := by
  refine ⟨exists_five_separated, ?_⟩
  rintro k ⟨D, hD, full, empty⟩
  have bound := five_le_of_separated (by decide) D hD (fun _ => 1) (fun _ => one_pos)
    0.5 1 4 (by norm_num) (by norm_num) (by norm_num) full
    (fun x hx e => empty x hx (Or.inl e)) (fun x hx e => empty x hx (Or.inr e))
  simpa using bound
