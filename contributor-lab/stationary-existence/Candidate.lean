/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.FinDist.Markov
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-!
# Finite stationary existence: integration candidate (#464)

Fork-only preparation, not a production declaration or a certification claim.
Based on the independently written cross-pin Cesaro comparator for #490, now
using the finite-horizon iteration in #582. This file adds no Econlib proof
code, no measurable-space requirement and no convergence or uniqueness theorem.
Production placement and credit remain subject to author coordination.
-/

open MathEconLib.Probability Set Function
open scoped BigOperators

namespace StationaryExistenceCandidate

variable {S : Type*} [Fintype S]

private noncomputable def trajectory (P : S → FinDist S) (μ : FinDist S) (n : ℕ) :
    FinDist S :=
  FinDist.Markov.iterStep P n μ

private noncomputable def average (P : S → FinDist S) (μ : FinDist S) (n : ℕ) :
    FinDist S :=
  ⟨fun j => (∑ k ∈ Finset.range (n + 1), (trajectory P μ k).pmf j) / (n + 1 : ℝ),
    fun j => div_nonneg (Finset.sum_nonneg fun k _ => (trajectory P μ k).nonneg j)
      (by positivity), by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [FinDist.sum_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)⟩

private theorem average_step (P : S → FinDist S) (μ : FinDist S) (n : ℕ) (j : S) :
    (FinDist.finMixture (average P μ n) P).pmf j =
      (∑ k ∈ Finset.range (n + 1), (trajectory P μ (k + 1)).pmf j) / (n + 1 : ℝ) := by
  rw [FinDist.finMixture_pmf]
  change (∑ i, ((∑ k ∈ Finset.range (n + 1), (trajectory P μ k).pmf i) /
    (n + 1 : ℝ)) * (P i).pmf j) = _
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [trajectory, FinDist.Markov.iterStep_succ,
    FinDist.Markov.step_eq_finMixture, FinDist.finMixture_pmf]

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (k + 1)) - (∑ k ∈ Finset.range n, f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private theorem average_residual (P : S → FinDist S) (μ : FinDist S) (n : ℕ) (j : S) :
    |(FinDist.finMixture (average P μ n) P).pmf j - (average P μ n).pmf j| ≤
      1 / (n + 1 : ℝ) := by
  rw [average_step]
  change |(∑ k ∈ Finset.range (n + 1), (trajectory P μ (k + 1)).pmf j) /
    (n + 1 : ℝ) - (∑ k ∈ Finset.range (n + 1), (trajectory P μ k).pmf j) /
    (n + 1 : ℝ)| ≤ _
  rw [← sub_div, telescope (fun k => (trajectory P μ k).pmf j) (n + 1),
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor
  · linarith [(trajectory P μ (n + 1)).nonneg j, (trajectory P μ 0).pmf_le_one j]
  · linarith [(trajectory P μ (n + 1)).pmf_le_one j, (trajectory P μ 0).nonneg j]

-- Continuous L1 residual on the ambient simplex; its minimum is attained.
private def gap (P : S → FinDist S) (x : S → ℝ) : ℝ :=
  ∑ j, |(∑ i, x i * (P i).pmf j) - x j|

private theorem gap_continuous (P : S → FinDist S) : Continuous (gap P) := by
  unfold gap
  apply continuous_finsetSum Finset.univ
  intro j _
  exact ((continuous_finsetSum Finset.univ (fun i _ =>
    (continuous_apply i).mul continuous_const)).sub (continuous_apply j)).abs

private theorem gap_nonneg (P : S → FinDist S) (x : S → ℝ) : 0 ≤ gap P x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

variable [Nonempty S]

/-- A transition on a finite nonempty state space has a stationary law. -/
theorem exists_stationary (P : S → FinDist S) :
    ∃ μ : FinDist S, FinDist.finMixture μ P = μ := by
  classical
  let μ₀ : FinDist S := FinDist.uniform
  have hC : IsCompact (stdSimplex ℝ S) := isCompact_stdSimplex ℝ S
  obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn ⟨μ₀.pmf, μ₀.property⟩
    (gap_continuous P).continuousOn
  have hz : gap P x = 0 := by
    by_contra hne
    have hp : 0 < gap P x := lt_of_le_of_ne (gap_nonneg P x) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card S : ℝ) / gap P x)
    have hbound : gap P (average P μ₀ n).pmf ≤ (Fintype.card S : ℝ) / (n + 1 : ℝ) := by
      unfold gap
      calc
        _ ≤ ∑ _j : S, (1 / (n + 1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          exact average_residual P μ₀ n j
        _ = _ := by simp [div_eq_mul_inv]
    have hlt : (Fintype.card S : ℝ) / (n + 1 : ℝ) < gap P x := by
      apply (div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))).2
      have hn' := (div_lt_iff₀ hp).1 hn
      nlinarith
    exact (not_lt_of_ge (hmin (average P μ₀ n).property)) (hbound.trans_lt hlt)
  refine ⟨⟨x, hx⟩, ?_⟩
  apply FinDist.ext
  intro j
  rw [FinDist.finMixture_pmf]
  have hj : |(∑ i, x i * (P i).pmf j) - x j| ≤ gap P x :=
    Finset.single_le_sum (fun k _ => abs_nonneg ((∑ i, x i * (P i).pmf k) - x k))
      (Finset.mem_univ j)
  rw [hz] at hj
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))

#print axioms exists_stationary

end StationaryExistenceCandidate
