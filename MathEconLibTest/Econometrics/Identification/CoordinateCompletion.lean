/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Econometrics.Identification.CoordinateCompletion
import Mathlib.Tactic.NormNum

/-! Supply-chain sensor controls and the unread coefficient boundary. -/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability

private def loss (i : Fin 4) : ℝ := i.val

private theorem loss_injective : Function.Injective loss := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

-- Distinct known scenario losses require at least three coordinate readings.
example (S : Finset (Fin 4))
    (hid : ∀ p : FinDist (Fin 4), IsPointIdentified Set.univ (coordinateReport S)
      (fun q ↦ q.expect loss) (coordinateReport S p)) :
    3 ≤ S.card := by
  have h := coordinate_count_lower S loss hid
  rw [maxFibreCard_of_injective loss loss_injective] at h
  simpa using h

example : ∃ S : Finset (Fin 4),
    (∀ p : FinDist (Fin 4), IsPointIdentified Set.univ (coordinateReport S)
      (fun q ↦ q.expect loss) (coordinateReport S p)) ∧ S.card = 3 := by
  obtain ⟨S, hS, hc⟩ := exists_minimum_coordinate_report loss
  rw [maxFibreCard_of_injective loss loss_injective] at hc
  exact ⟨S, hS, by simpa using hc⟩

-- A single weighted linear sensor instead of the three coordinate sensors.
example : ∃ Q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ),
    ∀ p : FinDist (Fin 4), IsPointIdentified Set.univ (fun q : FinDist (Fin 4) ↦ Q q.pmf)
      (fun q ↦ q.expect loss) (Q p.pmf) :=
  (exists_weighted_probes_iff loss 1).mpr (Or.inl (by decide))

example : Module.finrank ℝ
    ((weightedProbe loss).comp (weightedProbe (fun _ ↦ 1 : Fin 4 → ℝ)).ker.subtype).range
      = 1 :=
  mass_completion_rank loss ⟨0, 1, by norm_num [loss]⟩

-- Two unread unequal losses give genuinely distinct feasible probability laws.
example : coordinateReport ({0, 1} : Finset (Fin 4)) (FinDist.pure 2) =
      coordinateReport ({0, 1} : Finset (Fin 4)) (FinDist.pure 3) ∧
    (FinDist.pure (2 : Fin 4)).expect loss ≠ (FinDist.pure (3 : Fin 4)).expect loss :=
  coordinate_point_mass_obstruction {0, 1} loss (by decide) (by decide) (by norm_num [loss])

private def twoBand (i : Fin 4) : ℝ := if i = 0 then 10 else 20

-- Reading one cell suffices when the other three have equal losses.
example : ∀ p : FinDist (Fin 4), IsPointIdentified Set.univ (coordinateReport {0})
    (fun q ↦ q.expect twoBand) (coordinateReport {0} p) := by
  apply (coordinate_identifies_iff _ twoBand).mpr
  intro i j hi hj
  simp only [Finset.mem_singleton] at hi hj
  simp [twoBand, hi, hj]
