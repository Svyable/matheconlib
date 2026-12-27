/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.NetworkResilience

/-!
# Critical recovery and its boundary cases

Two complementary suppliers are needed by a critical service. An unrelated
firm can remain failed, so targeted resilience can cost strictly less than
universal recruitment. Forward failure from an initially healthy mutual
dependency is a different process; strict instead of weak threshold ties
also change the answer.
-/

open Finset
open MathEconLib.ComparativeStatics.ThresholdCascade

private def links (i j : Fin 4) : ℕ :=
  if i = 2 ∧ (j = 0 ∨ j = 1) then 1 else 0

private def hurdle (i : Fin 4) : ℕ := if i = 2 then 2 else 1

private def protectionPrice (i : Fin 4) : ℕ :=
  if i = 2 then 5 else if i = 3 then 7 else 1

private def market := threshold links hurdle

private theorem market_mono : Monotone market :=
  threshold_mono links hurdle fun _ _ => Nat.zero_le _

example : persistentDisruption market {0, 1} = {3} := by decide

example : criticalSafe market {2} {0, 1} := by
  unfold criticalSafe
  decide

example : minimumTargetCost market protectionPrice {2} ∅ = 2 := by decide

example : minimumCost market protectionPrice ∅ = 9 := by decide

example : minimumTargetCost market protectionPrice univ ∅ = 9 := by
  rw [minimumTargetCost_univ]
  decide

example : minimumTargetCost market protectionPrice {2} {0, 1} = 0 := by
  apply minimumTargetCost_eq_zero market protectionPrice (fun _ => Nat.zero_le _)
  unfold criticalSafe
  decide

example : ¬ ∃ s, Disjoint (∅ : Finset (Fin 4)) s ∧
    criticalSafe market {2} (∅ ∪ s) ∧ ∑ i ∈ s, protectionPrice i ≤ 1 := by
  rw [← minimumTargetCost_le_iff]
  decide

example : ∀ g : Finset (Fin 4), Resistant market g →
    ¬ Disjoint ({2} : Finset (Fin 4)) g → ¬ Disjoint ({0, 1} : Finset (Fin 4)) g := by
  apply (criticalSafe_iff_hits market market_mono {2} {0, 1}).mp
  unfold criticalSafe
  decide

-- A target-relevant resistant group gives an actual Bellman branch.
example :
    minimumTargetCost market protectionPrice {2} ∅ =
      (({0, 1, 2} : Finset (Fin 4)).image fun i =>
        protectionPrice i + minimumTargetCost market protectionPrice {2} (insert i ∅)).min'
        (by decide) := by
  exact minimumTargetCost_eq_min_protect market protectionPrice market_mono
    (by decide) (by unfold Resistant; decide) (by decide) (by decide)

private def recoveredCritical (s : Finset (Fin 4)) : ℕ :=
  ((outcome market s) ∩ {2}).card

-- The protected critical-count set function is not submodular:
-- each supplier alone gains nothing, but protecting both restores the target.
example :
    recoveredCritical {0} + recoveredCritical {1} <
      recoveredCritical ({0} ∪ {1}) + recoveredCritical ({0} ∩ {1}) := by decide

private def mutualLinks (i j : Fin 2) : ℕ := if i = j then 0 else 1
private def mutualMarket := threshold mutualLinks (fun _ => (1 : ℕ))

private def forwardFailures (willing : Finset (Fin 2) → Finset (Fin 2)) : ℕ → Finset (Fin 2)
  | 0 => ∅
  | n + 1 => forwardFailures willing n ∪ (willing (forwardFailures willing n)ᶜ)ᶜ

-- From fully healthy each firm supports the other. From fully failed neither boots.
example : forwardFailures mutualMarket 2 = ∅ := by decide
example : persistentDisruption mutualMarket ∅ = univ := by decide

private def weakTie := threshold (fun _ _ : Fin 1 => (0 : ℕ)) (fun _ => 0)
private def strictTie (s : Finset (Fin 1)) : Finset (Fin 1) :=
  univ.filter fun _ => 0 < ∑ _j ∈ s, (0 : ℕ)

-- Break-even operation is precisely the differing premise.
example : persistentDisruption weakTie ∅ = ∅ := by decide
example : persistentDisruption strictTie ∅ = univ := by decide
