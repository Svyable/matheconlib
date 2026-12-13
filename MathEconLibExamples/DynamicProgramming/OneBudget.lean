/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One budget requires at most two policies

Index the finite menu of deterministic stationary policies by I, with discounted
costs c and rewards r for a common initial law. The theorem optimizes over all
lotteries on that menu. The accompanying note proves the occupancy reduction
from arbitrary finite discounted control policies to this finite menu.
-/

@[expose] public section

namespace MathEconLib.Examples.OneBudget

open Finset

variable {I : Type*} (c r : I → ℝ) (b : ℝ)

/-- Use the high-cost policy with exactly the probability that exhausts the
budget. If both are affordable, the first policy alone is a candidate. -/
noncomputable def share (i j : I) : ℝ :=
  if b < c j then (b - c i) / (c j - c i) else 0

private theorem share_spec {i : I} (hi : c i ≤ b) (j : I) :
    0 ≤ share c b i j ∧ share c b i j ≤ 1 ∧
    (1 - share c b i j) * c i + share c b i j * c j ≤ b := by
  unfold share
  split
  next hj =>
    have h := sub_pos.mpr (hi.trans_lt hj)
    refine ⟨div_nonneg (sub_nonneg.mpr hi) h.le, (div_le_iff₀ h).mpr (by linarith), ?_⟩
    linarith only [div_mul_cancel₀ (b - c i) h.ne']
  next => simp [hi]

private theorem price_support [Finite I] (V : ℝ)
    (h : ∀ i, c i ≤ b → ∀ j, (1 - share c b i j) * r i + share c b i j * r j ≤ V) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ k, r k ≤ V + p * (c k - b) := by
  classical
  let _ := Fintype.ofFinite I
  have low : ∀ i, c i ≤ b → r i ≤ V := by
    intro i hi
    simpa [share, not_lt.mpr hi] using h i hi i
  by_cases hp : ∃ j, V < r j
  · obtain ⟨j, hj⟩ := hp
    let high := univ.filter fun i ↦ V < r i
    let slope := fun i ↦ (r i - V) / (c i - b)
    obtain ⟨a, ha, hmax⟩ := exists_max_image high slope
      (show high.Nonempty from ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
    have hva := (mem_filter.mp ha).2
    have hca : b < c a := lt_of_not_ge fun hle ↦ hva.not_ge (low a hle)
    have hpos : 0 ≤ slope a := div_nonneg (sub_nonneg.mpr hva.le) (sub_nonneg.mpr hca.le)
    refine ⟨slope a, hpos, fun i ↦ ?_⟩
    rcases le_or_gt (c i) b with hi | hi
    · have hj := h i hi a
      rw [share, ite_eq_left hca] at hj
      have hm := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr (hi.trans hca.le))
      have he := div_mul_cancel₀ (b - c i) (sub_pos.mpr (hi.trans_lt hca)).ne'
      change r i ≤ V + (r a - V) / (c a - b) * (c i - b)
      rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hca)]
      linarith only [hm, congrArg (fun z ↦ z * (r i - r a)) he]
    · rcases le_or_gt (r i) V with hr | hr
      · exact hr.trans (le_add_of_nonneg_right (mul_nonneg hpos (sub_nonneg.mpr hi.le)))
      · have hs := hmax i (mem_filter.mpr ⟨mem_univ _, hr⟩)
        have hh := (div_le_iff₀ (sub_pos.mpr hi)).mp hs
        linarith
  · exact ⟨0, le_rfl, fun i ↦ by simpa using (le_of_not_gt fun h ↦ hp ⟨i, h⟩ : r i ≤ V)⟩

/-- A lottery at time zero over at most two members of a finite menu dominates
every feasible lottery over that menu. -/
theorem two_policies [Fintype I] (hf : ∃ i, c i ≤ b) :
    ∃ i j : I, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * c i + t * c j ≤ b ∧
      ∀ w : I → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k) = 1 → (∑ k, w k * c k) ≤ b →
        ∑ k, w k * r k ≤ (1 - t) * r i + t * r j := by
  classical
  obtain ⟨k, hk⟩ := hf
  let choices := univ.filter fun z : I × I ↦ c z.1 ≤ b
  let score := fun z : I × I ↦ (1 - share c b z.1 z.2) * r z.1 + share c b z.1 z.2 * r z.2
  have hn : choices.Nonempty := ⟨(k,k), mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  obtain ⟨⟨i,j⟩, hij, hm⟩ := exists_max_image choices score hn
  obtain ⟨ht, ht', hb⟩ := share_spec c b (i := i) (mem_filter.mp hij).2 j
  obtain ⟨p, hp, hu⟩ := price_support c r b (score (i,j)) fun x hx y ↦
    hm (x,y) (mem_filter.mpr ⟨mem_univ _, hx⟩)
  refine ⟨i, j, _, ht, ht', hb, fun w hw hw1 hc ↦ ?_⟩
  refine le_trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hu k) (hw k)) ?_
  have he (x : I) : w x * (score (i,j) + p * (c x - b)) =
      w x * score (i,j) + p * (w x * c x - w x * b) := by ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, hw1, one_mul, ← mul_sum, sum_sub_distrib, ← sum_mul,
    hw1, one_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hc))

end MathEconLib.Examples.OneBudget
