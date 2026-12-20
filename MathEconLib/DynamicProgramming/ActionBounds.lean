/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith

/-!
# Comparing actions with state-dependent continuation bounds

For a pair of actions the worst possible gap over a box of continuation
values occurs at a single corner. The same continuation is used for both
actions, so a state reached with equal probability cancels exactly.
Different rivals may require different corners.

The corner is sharp over the box. It need not itself solve a Bellman equation.
A subsolution and a supersolution give a box containing the discounted value.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

/-- Choose the lower endpoint where the candidate puts more mass, and
the upper endpoint where its rival puts more mass. Ties use the lower one. -/
def gapCorner (l u : S → ℝ) (s : S) (a b : A) (i : S) : ℝ :=
  if (M.row s b).pmf i ≤ (M.row s a).pmf i then l i else u i

/-- Exact worst-case advantage over all shared continuation tables in the box. -/
theorem gapCorner_isLeast {l u : S → ℝ} (h : l ≤ u) (s : S) (a b : A) :
    IsLeast (Set.image (fun v ↦ gap M β v s a b) (Set.Icc l u))
      (gap M β (gapCorner M l u s a b) s a b) := by
  refine ⟨⟨gapCorner M l u s a b, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · intro i
    unfold gapCorner
    split <;> first | exact le_rfl | exact h i
  · intro i
    unfold gapCorner
    split <;> first | exact le_rfl | exact h i
  rintro _ ⟨v, hv, rfl⟩
  let c := gapCorner M l u s a b
  have bound : (M.row s a).expect c - (M.row s b).expect c ≤
      (M.row s a).expect v - (M.row s b).expect v := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [c, gapCorner]
    split
    · rename_i hi
      exact mul_le_mul_of_nonneg_left (hv.1 i) (sub_nonneg.mpr hi)
    · rename_i hi
      exact mul_le_mul_of_nonpos_left (hv.2 i) (sub_nonpos.mpr (le_of_not_ge hi))
  change gap M β c s a b ≤ gap M β v s a b
  unfold gap score
  linarith only [mul_le_mul_of_nonneg_left bound β.coe_nonneg]

/-- A discounted subsolution lies below every supersolution. -/
theorem le_of_bellman_bounds (hβ : β < 1) {l u : S → ℝ}
    (hl : l ≤ bellman M β l) (hu : bellman M β u ≤ u) : l ≤ u := by
  intro s
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ l j - u j)
    ⟨s, Finset.mem_univ s⟩
  obtain ⟨a, ha, he⟩ := attained M β l i
  have hr := (score_le_bellman M β u i ha).trans (hu i)
  have ht := (M.row i a).expect_mono (fun j ↦ l j - u j) (fun _ ↦ l i - u i)
    (fun j ↦ hi j (Finset.mem_univ j))
  rw [FinDist.expect_sub, FinDist.expect_const] at ht
  have hle := (hl i).trans_eq he
  unfold score at hr hle
  by_contra! hs
  have pos : 0 < l i - u i := lt_of_lt_of_le (sub_pos.mpr hs) (hi s (Finset.mem_univ s))
  linarith only [hr, hle, mul_le_mul_of_nonneg_left ht β.coe_nonneg,
    mul_pos (sub_pos.mpr (show (β : ℝ) < 1 from hβ)) pos]

/-- Certify optimality without solving the fixed point. Compare each rival at
its own worst corner of a pair of Bellman bounds. Equality allows ties. -/
theorem optimal_of_gapCorner (hβ : β < 1) {l u : S → ℝ}
    (hl : l ≤ bellman M β l) (hu : bellman M β u ≤ u)
    (s : S) (a : A) (ha : a ∈ M.menu s)
    (test : ∀ b ∈ M.menu s, 0 ≤ gap M β (gapCorner M l u s a b) s a b) :
    score M β (valueFunction M β hβ) s a = valueFunction M β hβ s := by
  have hv : valueFunction M β hβ ∈ Set.Icc l u :=
    ⟨le_of_bellman_bounds M β hβ hl (fixed M β hβ).le,
      le_of_bellman_bounds M β hβ (fixed M β hβ).ge hu⟩
  obtain ⟨b, hb, best⟩ := attained M β (valueFunction M β hβ) s
  have upper := score_le_bellman M β (valueFunction M β hβ) s ha
  rw [fixed] at upper best
  have low := (gapCorner_isLeast M β (hv.1.trans hv.2) s a b).2
    (Set.mem_image_of_mem _ hv)
  exact le_antisymm upper (best.trans_le (sub_nonneg.mp ((test b hb).trans low)))

end MathEconLib.DynamicProgramming.StochasticBellman
