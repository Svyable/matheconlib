/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.SignedOrganizationBoundary
import Mathlib.Tactic.Linarith

/-!
# Multiple conflicts in organization boundaries

For prescribed separation pairs, each individual minimum cut is a lower
certificate for every feasible partition. A cut that separates all pairs can
attain the greatest individual certificate, but individual minima need not
compose, and the soft negative tariff must not be discarded when separation
is optional.

These are finite multicut certificates, not a general polynomial-time
multicut or correlation-clustering solver.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MathEconLib.Choice.OrganizationBoundary

variable {I : Type*} [Fintype I]

/-- The partition separates every pair in the prescribed conflict set. -/
def Separates (C : Finset (I × I)) (p : Setoid I) : Prop :=
  ∀ e ∈ C, ¬ p.r e.1 e.2

/-- A minimum cut separating one prescribed conflict is a lower bound on the
positive charges of every partition satisfying all prescribed conflicts. -/
theorem min_cut_le_positive_of_separates (w : I × I → ℝ)
    {C : Finset (I × I)} {p : Setoid I} (hp : Separates C p)
    {s t : I} (hst : (s,t) ∈ C) (S : Finset I)
    (hm : ∀ U : Finset I, s ∈ U → t ∉ U → cutCost w S ≤ cutCost w U) :
    cutCost w S ≤ ∑ e, positiveCharge w p e := by
  classical
  have hsep := hp (s,t) hst
  let U : Finset I := univ.filter fun i => p.r s i
  have hs : s ∈ U := by simp [U]
  have ht : t ∉ U := by simp [U, hsep]
  exact (hm U hs ht).trans (cutCost_le_of_class w p s)

/-- If every negative pair is prescribed to separate, no negative integration
charge remains; the objective on feasible partitions is their positive cut cost. -/
theorem penalty_eq_positive_of_separates (w : I × I → ℝ)
    {C : Finset (I × I)} {p : Setoid I}
    (hC : ∀ e, w e < 0 → e ∈ C) (hp : Separates C p) :
    penalty w p = ∑ e, positiveCharge w p e := by
  classical
  unfold penalty
  apply sum_congr rfl
  intro e _
  have hz : negativeCharge w p e = 0 := by
    by_cases hw : w e < 0
    · simp [negativeCharge, hp e (hC e hw)]
    · simp [negativeCharge, max_eq_right (neg_nonpos.mpr (le_of_not_gt hw))]
  rw [hz, add_zero]

/-- A single cut meeting every conflict and attaining an individual minimum
cut lower certificate is globally optimal among all hard-feasible partitions,
including those with arbitrarily many blocks. -/
theorem joint_cut_optimal_penalty (w : I × I → ℝ)
    {C : Finset (I × I)} (hC : ∀ e, w e < 0 → e ∈ C)
    {s t : I} (hst : (s,t) ∈ C) (S : Finset I)
    (hS : Separates C (cutPartition S))
    (hmin : ∀ U : Finset I, s ∈ U → t ∉ U → cutCost w S ≤ cutCost w U) :
    IsLeast (penalty w '' {p : Setoid I | Separates C p}) (cutCost w S) := by
  constructor
  · exact ⟨cutPartition S, hS, penalty_eq_positive_of_separates w hC hS⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [penalty_eq_positive_of_separates w hC hp]
    exact min_cut_le_positive_of_separates w hp hst S hmin

/-- A soft conflict offers either its negative tariff (when integrated) or
its minimum separating cut (when separated). This remains a valid lower
bound when every other pair is present. -/
theorem soft_conflict_lower (w : I × I → ℝ) (p : Setoid I)
    {s t : I} (S : Finset I)
    (hmin : ∀ U : Finset I, s ∈ U → t ∉ U → cutCost w S ≤ cutCost w U) :
    min (max (-w (s,t)) 0) (cutCost w S) ≤ penalty w p := by
  classical
  by_cases h : p.r s t
  · have hle : max (-w (s,t)) 0 ≤ penalty w p := by
      unfold penalty
      refine le_trans ?_ (single_le_sum (fun e _ =>
        add_nonneg (positiveCharge_nonneg w p e) (negativeCharge_nonneg w p e))
        (mem_univ (s,t)))
      simp [positiveCharge, negativeCharge, h]
    exact (min_le_left _ _).trans hle
  · have hc : cutCost w S ≤ ∑ e, positiveCharge w p e := by
      apply min_cut_le_positive_of_separates w (C := {(s,t)}) (p := p) ?_
        (mem_singleton_self _) S hmin
      intro e he
      obtain rfl := mem_singleton.mp he
      exact h
    unfold penalty
    rw [sum_add_distrib]
    exact (min_le_right _ _).trans (hc.trans (le_add_of_nonneg_right
      (sum_nonneg fun e _ => negativeCharge_nonneg w p e)))

end MathEconLib.Choice.OrganizationBoundary
