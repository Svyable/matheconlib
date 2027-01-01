/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Order.RobustRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three surveys with an unknown number of failed reports

Three sources report the same real-valued economic index. The first has error at
most δ, the others at most one. Either all reports are valid or one arbitrary
source can fail. If told the regime, the best possible errors are δ and one.
The exact cost of using a single estimate is 2 / (1 + δ) times those errors.
The report (0, 1, 1) fits both level zero with no failures and level two with
the first source failing.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.AdaptiveSurvey

open MathEconLib.ForMathlib.RobustRecovery

/-- All three sources use the same scale. -/
def slope : Fin 3 → ℝ := fun _ ↦ 1

/-- The first source is the most precise. -/
def radius (δ : ℝ) (i : Fin 3) : ℝ := if i = 0 then δ else 1

private theorem radius_nonneg {δ : ℝ} (h : 0 ≤ δ) (i : Fin 3) : 0 ≤ radius δ i := by
  unfold radius
  split
  · exact h
  · exact zero_le_one

private theorem atLeastOne {δ : ℝ} (h : δ ≤ 1) (d : ℝ) :
    0 < (resolvingRows slope (radius δ) d).card ↔ 2 * δ ≤ d := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    have hu := (Finset.mem_filter.mp hi).2.2
    simp only [slope, abs_one, mul_one, radius] at hu
    split at hu <;> linarith
  · intro hd
    exact ⟨0, by simp [resolvingRows, slope, radius, hd]⟩

private theorem atLeastTwo {δ : ℝ} (h : δ ≤ 1) (d : ℝ) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) :
    n < (resolvingRows slope (radius δ) d).card ↔ 2 ≤ d := by
  constructor
  · intro hc
    by_contra! hd
    have sub : resolvingRows slope (radius δ) d ⊆ {0} := by
      intro i hi
      have hu := (Finset.mem_filter.mp hi).2.2
      by_cases hz : i = 0
      · simp [hz]
      · simp [slope, radius, hz] at hu
        linarith
    have hb := Finset.card_le_card sub
    rw [Finset.card_singleton] at hb
    omega
  · intro hd
    have all : resolvingRows slope (radius δ) d = Finset.univ := by
      ext i
      simp [resolvingRows, slope, radius]
      split <;> linarith
    rw [all]
    exact hn'.trans_lt (by decide : 2 < (Finset.univ : Finset (Fin 3)).card)

/-- With the number of failures disclosed, each error threshold is exact. -/
theorem known_budget {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) :
    ((∃ g : (Fin 3 → ℝ) → ℝ, ∀ x y, Admissible (radius δ) 0 (readings slope 0 x) y →
      |g y - x| ≤ ε) ↔ δ ≤ ε) ∧
    ((∃ g : (Fin 3 → ℝ) → ℝ, ∀ x y, Admissible (radius δ) 1 (readings slope 0 x) y →
      |g y - x| ≤ ε) ↔ 1 ≤ ε) := by
  rw [exists_affine_iff slope 0 _ (radius_nonneg hδ) 0 ε hε,
    exists_affine_iff slope 0 _ (radius_nonneg hδ) 1 ε hε, Nat.mul_zero, Nat.mul_one,
    atLeastOne hu, atLeastTwo hu _ 2 (by decide) le_rfl]
  constructor <;> constructor <;> intro h <;> linarith

/-- A hidden failure budget adds exactly one constraint to the separate optima. -/
theorem hidden_budget {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1) (e : Bool → ℝ) (he : ∀ u, 0 ≤ e u) :
    (∃ g : (Fin 3 → ℝ) → ℝ, ∀ u : Bool, ∀ x y, Admissible (radius δ) (if u then 1 else 0)
      (readings slope 0 x) y → |g y - x| ≤ e u) ↔
      δ ≤ e false ∧ 1 ≤ e true ∧ 2 ≤ e false + e true := by
  rw [exists_adaptive_affine_iff slope 0 _ (radius_nonneg hδ)
    (fun u : Bool ↦ if u then 1 else 0) e he]
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero,
    atLeastOne hu, atLeastTwo hu _ 1 le_rfl (by decide),
    atLeastTwo hu _ (1 + 1) (by decide) le_rfl]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Exact price of adapting to an undisclosed failure. At δ = 0 it is two. -/
theorem adaptive_factor_iff {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    (∃ g : (Fin 3 → ℝ) → ℝ, ∀ u : Bool, ∀ x y,
      Admissible (radius δ) (if u then 1 else 0) (readings slope 0 x) y →
      |g y - x| ≤ if u then c else c * δ) ↔ 2 / (1 + δ) ≤ c := by
  rw [hidden_budget hδ hu (fun u : Bool ↦ if u then c else c * δ)
    (by
      intro u
      split
      · exact hc
      · exact mul_nonneg hc hδ),
    div_le_iff₀ (by linarith : 0 < 1 + δ)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    have hc' : 1 ≤ c := by linarith [mul_le_mul_of_nonneg_left hu hc]
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hc' hδ, hc', by linarith⟩

end MathEconLibExamples.AdaptiveSurvey
