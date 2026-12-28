/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Edmonds
public import MathEconLibExamples.GameTheory.MarginalOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shapley random-order allocation meets Edmonds bases

MarginalOrders ranks each participant by a bijection to Fin; Edmonds enumerates
participants by the inverse bijection. Their actual marginal contributions
coincide. Submodular capacities impose coalition upper bounds (the opposite
orientation to the supermodular-game core). Negating the coalition function
translates the existing lottery theorem without inventing a second Shapley API.

This bridge also retains Edmonds's exact support loss, now priced by expected
coalition slack, and characterizes optimality of arbitrary lottery means.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.EdmondsMarginalOrders

open Finset MathEconLib.Probability MathEconLib.Preferences
open MathEconLib.Optimization.Edmonds MathEconLib.Examples.MarginalOrders

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Native order predecessors are exactly the inverse-enumeration prefix. -/
theorem prior_eq_initial (r : OrderOf I) (i : I) :
    prior (fun j ↦ (r j).val) univ i = initial r.symm (r i).val := rfl

/-- Inserting a participant into the native predecessor set advances the prefix. -/
theorem insert_prior_eq_initial (r : OrderOf I) (i : I) :
    insert i (prior (fun j ↦ (r j).val) univ i) =
      initial r.symm ((r i).val + 1) := by
  ext j
  have h : j = i ↔ (r j).val = (r i).val :=
    ⟨fun h ↦ congrArg (fun k ↦ (r k).val) h, fun h ↦ r.injective (Fin.ext h)⟩
  simp only [prior, initial, mem_insert, mem_filter, mem_univ, true_and, Equiv.symm_symm, h]
  omega

/-- The actual arrival-order marginal and Edmonds's greedy allocation agree
coordinatewise, not only in total value. -/
theorem pay_eq_greedy (f : Finset I → ℝ) (r : OrderOf I) :
    pay f r = greedy f r.symm := by
  funext i
  unfold pay greedy
  simp only [Equiv.symm_symm]
  rw [insert_prior_eq_initial, prior_eq_initial]

/-- Every actual permutation marginal of a normalized submodular capacity lies
in the native upper-bound Edmonds base. -/
theorem pay_mem_base (f : Finset I → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) (r : OrderOf I) :
    pay f r ∈ base f := by
  rw [pay_eq_greedy]
  exact greedy_mem f r.symm h0 hs

/-- Native random-order expected allocation under any finite arrival lottery. -/
def expectedMarginal (f : Finset I → ℝ) (d : FinDist (OrderOf I)) (i : I) : ℝ :=
  d.expect fun r ↦ pay f r i

/-- Negating a capacity negates each actual marginal contribution. -/
theorem pay_neg (f : Finset I → ℝ) (r : OrderOf I) (i : I) :
    pay (fun S ↦ -f S) r i = -pay f r i := by
  unfold pay
  ring

/-- The expected marginal allocation has the same sign duality. -/
theorem expectedMarginal_neg (f : Finset I → ℝ) (d : FinDist (OrderOf I)) (i : I) :
    expectedMarginal (fun S ↦ -f S) d i = -expectedMarginal f d i := by
  simp only [expectedMarginal, FinDist.expect_eq_sum, smul_eq_mul, pay_neg, mul_neg,
    Finset.sum_neg_distrib]

omit [DecidableEq I] in
/-- Explicit sign equivalence: the Edmonds base of a capacity is the
coalition lower-bound core of its negation after negating the allocation. -/
theorem mem_base_iff_neg_core (f : Finset I → ℝ) (x : I → ℝ) :
    x ∈ base f ↔
      (∑ i, -x i) = -f univ ∧ ∀ S : Finset I, -f S ≤ ∑ i ∈ S, -x i := by
  change ((∀ S, ∑ i ∈ S, x i ≤ f S) ∧ ∑ i, x i = f univ) ↔ _
  simp only [sum_neg_distrib, neg_inj, neg_le_neg_iff]
  exact and_comm

/-- The native convex-game lottery theorem, applied to the sign-dual game,
puts every random-order expected allocation in the Edmonds base. -/
theorem expectedMarginal_mem_base (f : Finset I → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (d : FinDist (OrderOf I)) :
    expectedMarginal f d ∈ base f := by
  have hc : ∀ S T, -f S + -f T ≤ -f (S ∪ T) + -f (S ∩ T) := by
    intro S T
    linarith [hs S T]
  have h := lottery (fun S ↦ -f S) (by simp [h0]) hc d
  change (∑ i, expectedMarginal (fun S ↦ -f S) d i) = -f univ ∧
    ∀ S, -f S ≤ ∑ i ∈ S, expectedMarginal (fun T ↦ -f T) d i at h
  rw [mem_base_iff_neg_core]
  simpa only [expectedMarginal_neg] using h

/-- Uniform arrival orders (the random-order Shapley definition) yield an
efficient allocation satisfying every submodular coalition upper bound. -/
theorem shapley_mem_base (f : Finset I → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) :
    letI : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
    expectedMarginal f (FinDist.uniform (α := OrderOf I)) ∈ base f := by
  let _ : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
  exact expectedMarginal_mem_base f h0 hs FinDist.uniform

/-- Coalition usage of the lottery mean equals its expected coalition usage. -/
theorem sum_expectedMarginal (f : Finset I → ℝ) (d : FinDist (OrderOf I)) (S : Finset I) :
    ∑ i ∈ S, expectedMarginal f d i =
      d.expect fun r ↦ ∑ i ∈ S, pay f r i := by
  simp only [expectedMarginal, FinDist.expect_eq_sum, smul_sum]
  rw [sum_comm]

/-- The actual Edmonds linear surplus of the mean equals expected surplus. -/
theorem value_expectedMarginal (f : Finset I → ℝ) (d : FinDist (OrderOf I)) (w : I → ℝ) :
    value w (expectedMarginal f d) = d.expect fun r ↦ value w (pay f r) := by
  simp only [value, expectedMarginal, FinDist.expect_eq_sum, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  ring

/-- Exact Edmonds loss of the lottery mean: each price gap multiplies the
expected unused capacity of the corresponding prefix. -/
theorem expectedMarginal_loss (f : Finset I → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (d : FinDist (OrderOf I)) {n : ℕ} (e : Fin n ≃ I) (w : I → ℝ) :
    support f e w - value w (expectedMarginal f d) =
      ∑ k ∈ range (n - 1), gap e w k *
        d.expect (fun r ↦ f (initial e (k + 1)) -
          ∑ i ∈ initial e (k + 1), pay f r i) := by
  rw [loss f e w _ (expectedMarginal_mem_base f h0 hs d).2]
  apply sum_congr rfl
  intro k _
  rw [sum_expectedMarginal, FinDist.expect_sub, FinDist.expect_const]

/-- A lottery mean is optimal at a fixed linear price exactly when every
positive-mass arrival order is itself optimal. Null orders impose no condition. -/
theorem expectedMarginal_optimal_iff (f : Finset I → ℝ) (h0 : f ∅ = 0)
    (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (d : FinDist (OrderOf I)) {n : ℕ} (e : Fin n ≃ I) (w : I → ℝ)
    (hw : Antitone (w ∘ e)) :
    expectedMarginal f d ∈ Choice.maximizers (Preference.ofUtility (value w)) (base f) ↔
      ∀ r, 0 < d.pmf r →
        pay f r ∈ Choice.maximizers (Preference.ofUtility (value w)) (base f) := by
  obtain ⟨hg, hv⟩ := optimal f e w h0 hs hw
  have hg' := (Choice.mem_maximizers_ofUtility _).mp hg
  have harg (x : I → ℝ) (hx : x ∈ base f) :
      x ∈ Choice.maximizers (Preference.ofUtility (value w)) (base f) ↔
        value w x = support f e w := by
    rw [Choice.mem_maximizers_ofUtility, ← hv]
    exact ⟨fun h ↦ le_antisymm (hg'.2 hx) (h.2 hg'.1),
      fun h ↦ ⟨hx, fun y hy ↦ (hg'.2 hy).trans_eq h.symm⟩⟩
  have hbase := expectedMarginal_mem_base f h0 hs d
  have hnonneg (r : OrderOf I) : 0 ≤ support f e w - value w (pay f r) :=
    sub_nonneg.mpr ((hg'.2 (pay_mem_base f h0 hs r)).trans_eq hv)
  have he :
      d.expect (fun r ↦ support f e w - value w (pay f r)) =
        support f e w - value w (expectedMarginal f d) := by
    rw [FinDist.expect_sub, FinDist.expect_const, value_expectedMarginal]
  constructor
  · intro h r hr
    have hz : d.expect (fun r ↦ support f e w - value w (pay f r)) = 0 := by
      rw [he, (harg _ hbase).mp h, sub_self]
    simp only [FinDist.expect_eq_sum, smul_eq_mul] at hz
    have hzr := (sum_eq_zero_iff_of_nonneg (fun r _ ↦ mul_nonneg (d.nonneg r)
      (hnonneg r))).mp hz r (mem_univ r)
    exact (harg _ (pay_mem_base f h0 hs r)).mpr
      (sub_eq_zero.mp ((mul_eq_zero.mp hzr).resolve_left hr.ne')).symm
  · intro h
    have hz : d.expect (fun r ↦ support f e w - value w (pay f r)) = 0 := by
      simp only [FinDist.expect_eq_sum, smul_eq_mul]
      apply sum_eq_zero
      intro r _
      rcases (d.nonneg r).eq_or_lt with hr | hr
      · rw [← hr, zero_mul]
      rw [(harg _ (pay_mem_base f h0 hs r)).mp (h r hr), sub_self, mul_zero]
    rw [he] at hz
    exact (harg _ hbase).mpr (sub_eq_zero.mp hz).symm

end MathEconLib.Examples.EdmondsMarginalOrders
