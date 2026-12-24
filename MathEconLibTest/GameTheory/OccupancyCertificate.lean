/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discounted occupancy: client and dropped-premise control

A two-state chain at `β = 1/2`: every state moves to state `1` in one step, rewards
are zero, and the single adverse event is `U = {1}`.

* For the table `vtab2 = (1, 2)` the residual is `δ = (0, -1)`: nonpositive
  everywhere and `-1` on `U`. The occupancy of `{1}` from state `0` is exactly
  `1/2` — the discounted visit frequency of state `1`, *not* an ever-hitting
  probability (state `1` is in fact reached with probability one, in one step).
  The overlap instance is an equality, and the composed certificate is attained:
  the certified loss bound `1 • (1 • (1/2)² / (1/2)) / (1 - 1/2) = 1` equals the
  true loss `vtab2 0 - value 0 = 1`.
* The control flips one sign: for `vbad = (0, 2)` the residual is `δ = (1, -1)`,
  still `-1` on `U` with the same occupancy data, but the residual is positive at
  state `0 ∉ U`. The dropped premise is exactly the global nonpositivity, and the
  certificate fails: the same bound `1` exceeds the true loss `0`.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLibTest.GameTheory.OccupancyCertificate

open StrategicGame.StationaryEvaluation

/-- Every state moves to state `1` in one step. -/
private noncomputable def goto1 (_s : Fin 2) (_ : Fin 1 → Unit) : FinDist (Fin 2) :=
  FinDist.pure 1

private noncomputable def only (_ : Fin 2) (_ : Fin 1) : FinDist Unit :=
  FinDist.pure ()

private noncomputable def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

private lemma row_goto1 (w : Fin 2 → ℝ) (s : Fin 2) :
    (StrategicGame.mixedTransitionRow (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only
      s).expect w = w 1 := by
  have hσ : only s = fun _ ↦ FinDist.pure () := rfl
  have hP : goto1 s (fun _ ↦ ()) = FinDist.pure 1 := rfl
  rw [StrategicGame.mixedTransitionRow, hσ, FinDist.productD_pure,
    FinDist.finMixture_pure_left, hP, FinDist.expect_pure]

private lemma transport_goto1 (w : Fin 2 → ℝ) (s : Fin 2) :
    transport (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only w s = w 1 :=
  row_goto1 w s

private lemma transport_goto1_iterate_succ (t : ℕ) (w : Fin 2 → ℝ) :
    (transport (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only)^[t + 1] w =
      fun _ ↦ w 1 := by
  induction t with
  | zero =>
    funext s
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact transport_goto1 w s
  | succ n ih =>
    funext s
    rw [Function.iterate_succ_apply', ih]
    exact transport_goto1 (fun _ ↦ w 1) s

private lemma step_goto1 (v : Fin 2 → ℝ) (s : Fin 2) :
    StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) goto1
      only (fun _ _ ↦ 0) half v s = (1 / 2 : ℝ) * v 1 := by
  have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
  simp only [StrategicGame.StationaryEvaluation.step, row_goto1, FinDist.expect_const,
    zero_add, hc]

private lemma residual_at (v : Fin 2 → ℝ) (s : Fin 2) :
    residual (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half v s =
      (1 / 2 : ℝ) * v 1 - v s := by
  change StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit)
      goto1 only (fun _ _ ↦ 0) half v s - v s = _
  rw [step_goto1]

private lemma value_zero :
    StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) goto1
      only (fun _ _ ↦ 0) half half_lt_one = fun _ ↦ 0 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit)
      goto1 only (fun _ _ ↦ 0) half (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const,
      mul_zero, add_zero]
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one
    h).symm

/-- The good table: residual `(0, -1)`. -/
private def vtab2 : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 2

/-- The control table: residual `(1, -1)` — one sign flipped off `U`. -/
private def vbad : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 2

private lemma vtab2_zero : vtab2 0 = 1 := ite_eq_left rfl

private lemma vtab2_one : vtab2 1 = 2 := ite_eq_right (by decide)

private lemma vbad_zero : vbad 0 = 0 := ite_eq_left rfl

private lemma vbad_one : vbad 1 = 2 := ite_eq_right (by decide)

private lemma residual_vtab2_le_zero :
    residual (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half
      vtab2 ≤ 0 := by
  intro s
  rw [residual_at, vtab2_one]
  simp only [Pi.zero_apply]
  by_cases hs : s = 0
  · subst hs
    rw [vtab2_zero]
    norm_num
  · have hv : vtab2 s = 2 := ite_eq_right hs
    rw [hv]
    norm_num

private lemma residual_vtab2_on_U :
    ∀ x ∈ ⋃ _i : Fin 1, ({1} : Set (Fin 2)),
      residual (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half
        vtab2 x ≤ -1 := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [residual_at, vtab2_one]
  norm_num

/-- The occupancy of the adverse state from state `0` is exactly `1/2`: state `1`
is missed at `t = 0` and occupied at every later step, discounted at `β = 1/2`.
This is discounted occupancy, not the ever-hitting probability (which is `1`). -/
private lemma occupancy_mass_one :
    eventMass (occupancy (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only half
      half_lt_one 0) ({1} : Set (Fin 2)) = 1 / 2 := by
  have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
  have hterm : ∀ t : ℕ, ((half : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only)^[t]
        (Set.indicator {1} (1 : Fin 2 → ℝ)) 0 =
      (1 / 2 : ℝ) ^ t - (if t = 0 then (1 : ℝ) else 0) := by
    intro t
    cases t with
    | zero => simp
    | succ n =>
      rw [transport_goto1_iterate_succ]
      simp [hc]
  have hsumm_h : Summable (fun t : ℕ ↦ if t = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun t ht ↦ by
      rw [Finset.mem_singleton] at ht
      exact ite_eq_right ht)
  have hsumm_g : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [occupancy_eventMass, tsum_congr hterm, Summable.tsum_sub hsumm_g hsumm_h,
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).tsum_eq, tsum_ite_eq, hc]
  norm_num

/-- The static overlap instance at the occupancy distribution, discharged by
computation: both sides are `1/4`. This verifies the hypothesis on the concrete
numbers; it is not a proof of the second-moment inequality. -/
private lemma overlap_instance_goto1 :
    (∑ i : Fin 1, eventMass (occupancy (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only
        half half_lt_one 0) ((fun _ ↦ ({1} : Set (Fin 2))) i)) ^ 2 ≤
      eventMass (occupancy (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only half
        half_lt_one 0) (⋃ i : Fin 1, (fun _ ↦ ({1} : Set (Fin 2))) i) *
      ∑ i : Fin 1, ∑ j : Fin 1, eventMass (occupancy (I := Fin 1)
        (A := fun _ _ ↦ Unit) goto1 only half half_lt_one 0)
        ((fun _ ↦ ({1} : Set (Fin 2))) i ∩ (fun _ ↦ ({1} : Set (Fin 2))) j) := by
  simp only [Set.iUnion_const, Set.inter_self, Fin.sum_univ_one]
  rw [occupancy_mass_one]
  norm_num

private lemma overlap_rows_le :
    ∀ i : Fin 1, ∑ j : Fin 1, eventMass (occupancy (I := Fin 1) (A := fun _ _ ↦ Unit)
        goto1 only half half_lt_one 0)
        ((fun _ ↦ ({1} : Set (Fin 2))) i ∩ (fun _ ↦ ({1} : Set (Fin 2))) j) ≤
      1 / 2 := by
  intro i
  simp only [Fin.sum_univ_one, Set.inter_self]
  exact occupancy_mass_one.le

private lemma overlap_masses_ge :
    ∀ i : Fin 1, (1 / 2 : ℝ) ≤ eventMass (occupancy (I := Fin 1) (A := fun _ _ ↦ Unit)
      goto1 only half half_lt_one 0) ((fun _ ↦ ({1} : Set (Fin 2))) i) := by
  intro i
  exact occupancy_mass_one.ge

/-- **The composed certificate is attained.** With `ℓ = 1`, `m = C = 1/2`,
`card (Fin 1) = 1`, the certified bound is
`1 • (1 • (1/2)² / (1/2)) / (1 - 1/2) = 1`, exactly the true loss
`vtab2 0 - value 0 = 1`. -/
example :
    (1 : ℝ) * ((Fintype.card (Fin 1) : ℝ) * (1 / 2) ^ 2 / (1 / 2)) /
        (1 - ((half : ℝ≥0) : ℝ)) ≤
      vtab2 0 - StrategicGame.StationaryEvaluation.value (I := Fin 1)
        (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half half_lt_one 0 ∧
    vtab2 0 - StrategicGame.StationaryEvaluation.value (I := Fin 1)
        (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half half_lt_one 0 = 1 := by
  have h := value_loss_ge_overlap_of_instance (v := vtab2) (ℓ := 1)
    (m := (1 / 2 : ℝ)) (C := (1 / 2 : ℝ)) goto1 only (fun _ _ ↦ 0) half half_lt_one
    zero_le_one residual_vtab2_le_zero (0 : Fin 2) (fun _ ↦ ({1} : Set (Fin 2)))
    overlap_instance_goto1 (by norm_num) overlap_masses_ge overlap_rows_le
    (by norm_num) residual_vtab2_on_U
  refine ⟨h, ?_⟩
  rw [value_zero, vtab2_zero]
  norm_num

/-- The control's residual is still `-1` on the adverse state: the on-`U` premise
survives the sign flip. -/
private lemma residual_vbad_one :
    residual (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half
      vbad 1 = -1 := by
  rw [residual_at, vbad_one]
  norm_num

/-- **Dropped-premise control.** For `vbad` the residual is `(1, -1)`: positive at
state `0 ∉ U`, so the global nonpositivity premise fails — and with the same
occupancy data (`m = C = 1/2`, `ℓ = 1`) the certificate's bound `1` strictly
exceeds the true loss `vbad 0 - value 0 = 0`. The certificate is false without
the premise. -/
example :
    ¬ ((1 : ℝ) * ((Fintype.card (Fin 1) : ℝ) * (1 / 2) ^ 2 / (1 / 2)) /
        (1 - ((half : ℝ≥0) : ℝ)) ≤
      vbad 0 - StrategicGame.StationaryEvaluation.value (I := Fin 1)
        (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half half_lt_one 0) ∧
    ¬ (residual (I := Fin 1) (A := fun _ _ ↦ Unit) goto1 only (fun _ _ ↦ 0) half
        vbad ≤ 0) := by
  have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [value_zero, vbad_zero, hc, Fintype.card_fin] at h
    norm_num at h
  · have h0 := h 0
    rw [residual_at, vbad_one, vbad_zero] at h0
    simp only [Pi.zero_apply] at h0
    norm_num at h0

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.StationaryEvaluation.occupancy_mem
#print axioms StrategicGame.StationaryEvaluation.occupancy_expect
#print axioms StrategicGame.StationaryEvaluation.occupancy_eventMass
#print axioms StrategicGame.StationaryEvaluation.transport_iterate_eq_sum
#print axioms StrategicGame.StationaryEvaluation.sum_transProb
#print axioms StrategicGame.StationaryEvaluation.eventMass_union_ge_of_instance
#print axioms StrategicGame.StationaryEvaluation.value_loss_ge_eventMass
#print axioms StrategicGame.StationaryEvaluation.value_loss_ge_overlap_of_instance
#print axioms StrategicGame.StationaryEvaluation.value_loss_ge_overlap

end MathEconLibTest.GameTheory.OccupancyCertificate
