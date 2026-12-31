/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.ActivityNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capped input-output target feasibility

A phase-I linear program scales the prescribed deliveries by a common factor
between zero and one. The zero plan is feasible when capacities are nonnegative.
Native mixed linear-programming duality then either attains the target or gives
a strict resource/material price obstruction, even for singular technologies.
The output price is signed because material balances are equalities.

This uses Alexis Akira Toda's algebraic Farkas infrastructure and the mixed LP
and activity network from MEL. The phase-I construction is classical.
-/

@[expose] public section

namespace MathEconLibExamples.LeontiefTarget

open MathEconLib.Optimization FiniteLP Matrix

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Append a target scale to an activity vector. -/
def phasePlan (x : I → ℝ) (t : ℝ) : I ⊕ Unit → ℝ :=
  Sum.elim x (fun _ ↦ t)

/-- The original resource rows and one upper bound on the target scale. -/
def phaseResource (B : Matrix R I ℝ) : Matrix (R ⊕ Unit) (I ⊕ Unit) ℝ :=
  fun r ↦ Sum.elim (fun r' ↦ phasePlan (B r') 0) (fun _ ↦ phasePlan 0 1) r

/-- Original resource capacities and a unit upper bound on target scale. -/
def phaseCaps (b : R → ℝ) : R ⊕ Unit → ℝ :=
  Sum.elim b (fun _ ↦ 1)

/-- Exact material balances with a target scale as the last column. -/
def phaseBalance (S : Matrix J I ℝ) (d : J → ℝ) : Matrix J (I ⊕ Unit) ℝ :=
  fun j ↦ phasePlan (S j) (-d j)

/-- The last coordinate is the phase-I objective. -/
def phaseObjective : I ⊕ Unit → ℝ :=
  phasePlan 0 1

omit [Fintype R] [Fintype J] in
private theorem phase_resource_eval (B : Matrix R I ℝ) (x : I ⊕ Unit → ℝ) (r : R) :
    (phaseResource B).mulVec x (.inl r) = B.mulVec (fun i ↦ x (.inl i)) r := by
  simp [phaseResource, phasePlan, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype R] [Fintype J] in
private theorem phase_scale_eval (B : Matrix R I ℝ) (x : I ⊕ Unit → ℝ) :
    (phaseResource B).mulVec x (.inr ()) = x (.inr ()) := by
  simp [phaseResource, phasePlan, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype R] [Fintype J] in
private theorem phase_balance_eval (S : Matrix J I ℝ) (d : J → ℝ)
    (x : I ⊕ Unit → ℝ) (j : J) :
    (phaseBalance S d).mulVec x j =
      S.mulVec (fun i ↦ x (.inl i)) j - d j * x (.inr ()) := by
  simp [phaseBalance, phasePlan, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    sub_eq_add_neg]

omit [Fintype R] [Fintype J] in
private theorem phase_objective_eval (x : I ⊕ Unit → ℝ) :
    dotProduct phaseObjective x = x (.inr ()) := by
  simp [phaseObjective, phasePlan, dotProduct, Fintype.sum_sum_type]

/-- Either the full target is feasible or some nonnegative resource prices
and signed material prices rule it out strictly. No productivity or
invertibility assumption is required. Nonnegative capacities make the
zero plan feasible in the auxiliary phase-I problem. -/
theorem infeasible_iff {B : Matrix R I ℝ} {b : R → ℝ}
    {S : Matrix J I ℝ} {d : J → ℝ} (hb : 0 ≤ b) :
    (¬ ∃ x, Balanced B b S d x) ↔
      ∃ p q, Supports B S 0 p q ∧ dotProduct b p + dotProduct d q < 0 := by
  constructor
  · intro hn
    have hzero : Balanced (phaseResource B) (phaseCaps b)
        (phaseBalance S d) 0 (0 : I ⊕ Unit → ℝ) := by
      refine ⟨⟨fun _ ↦ le_rfl, fun r ↦ ?_⟩, fun j ↦ ?_⟩
      · rcases r with r | u
        · rw [phase_resource_eval]
          simpa [phaseCaps, Matrix.mulVec, dotProduct] using hb r
        · cases u
          rw [phase_scale_eval]
          norm_num [phaseCaps]
      · rw [phase_balance_eval]
        simp [Matrix.mulVec, dotProduct]
    have hbound (x : I ⊕ Unit → ℝ)
        (hx : Balanced (phaseResource B) (phaseCaps b) (phaseBalance S d) 0 x) :
        dotProduct phaseObjective x ≤ 1 := by
      rw [phase_objective_eval]
      have h := hx.1.2 (.inr ())
      rwa [phase_scale_eval] at h
    obtain ⟨y, p, q, hy, hp, he⟩ := strong_mixed
      (c := phaseObjective) hzero ⟨1, hbound⟩
    have ht : y (.inr ()) < 1 := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← phase_objective_eval y]
        exact hbound y hy
      · intro ht
        apply hn
        refine ⟨fun i ↦ y (.inl i), ⟨fun i ↦ hy.1.1 (.inl i), fun r ↦ ?_⟩,
          fun j ↦ ?_⟩
        · have h := hy.1.2 (.inl r)
          rwa [phase_resource_eval] at h
        · have h := hy.2 j
          rw [phase_balance_eval, ht, mul_one] at h
          exact sub_eq_zero.mp h
    have hslack := ((eq_iff_complementary_slackness_mixed hy hp).mp he).1 (.inr ())
    rw [phase_scale_eval] at hslack
    change (1 - y (.inr ())) * p (.inr ()) = 0 at hslack
    have hw : p (.inr ()) = 0 :=
      (mul_eq_zero.mp hslack).resolve_left (ne_of_gt (sub_pos.mpr ht))
    refine ⟨fun r ↦ p (.inl r), q, ⟨fun r ↦ hp.1 (.inl r), fun i ↦ ?_⟩, ?_⟩
    · have h := hp.2 (.inl i)
      simpa [phaseResource, phaseBalance, phaseObjective, phasePlan, Matrix.mulVec,
        Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type] using h
    · have h := hp.2 (.inr ())
      simp [phaseResource, phaseBalance, phaseObjective, phasePlan, Matrix.mulVec,
        Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type, hw, neg_mul,
        Finset.sum_neg_distrib] at h
      rw [phase_objective_eval] at he
      simp [phaseCaps, dotProduct, Fintype.sum_sum_type, hw] at he
      simp only [dotProduct]
      linarith
  · rintro ⟨p, q, hp, hneg⟩ ⟨x, hx⟩
    have h := weak_mixed hx hp
    simp at h
    linarith

/-- The same exact target, if feasible with bounded profit, has an attaining
plan and a supporting resource and material price system. Otherwise the
phase-I obstruction is strict. -/
theorem alternative {B : Matrix R I ℝ} {b : R → ℝ}
    {S : Matrix J I ℝ} {d : J → ℝ} (hb : 0 ≤ b) (c : I → ℝ)
    (hprofit : ∃ M, ∀ y, Balanced B b S d y → dotProduct c y ≤ M) :
    (∃ y p q, Balanced B b S d y ∧ Supports B S c p q ∧
      dotProduct c y = dotProduct b p + dotProduct d q) ∨
      (∃ p q, Supports B S 0 p q ∧ dotProduct b p + dotProduct d q < 0) := by
  by_cases hx : ∃ x, Balanced B b S d x
  · obtain ⟨x, hx⟩ := hx
    exact Or.inl (strong_mixed hx hprofit)
  · exact Or.inr ((infeasible_iff hb).mp hx)

/-- Specialization to the native Leontief activity rows, with no invertibility
condition and independently checkable separating prices. -/
theorem leontief_infeasible_iff [DecidableEq I] {B : Matrix R I ℝ}
    {b : R → ℝ} (T : Matrix I I ℝ) (d : I → ℝ) (hb : 0 ≤ b) :
    (¬ ∃ x, Feasible B b x ∧ ∀ i, x i = (T.mulVec x) i + d i) ↔
      ∃ p q, Supports B
        (Matrix.of (fun i k ↦ (if k = i then 1 else 0) - T i k)) 0 p q ∧
        dotProduct b p + dotProduct d q < 0 := by
  let S := Matrix.of (fun i k ↦ (if k = i then 1 else 0) - T i k)
  have h (x : I → ℝ) :
      Balanced B b S d x ↔ Feasible B b x ∧ ∀ i, x i = (T.mulVec x) i + d i := by
    simp only [FiniteLP.Balanced, S, MathEconLibExamples.ActivityNetwork.leontief,
      sub_eq_iff_eq_add']
  simpa only [h, S] using (infeasible_iff (B := B) (S := S) (d := d) hb)

end MathEconLibExamples.LeontiefTarget
