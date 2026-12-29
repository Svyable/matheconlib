/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.LayerRegret
public import Mathlib.Tactic.NormNum

/-!
# Revising one feature when layer weights are unknown

A feature is chosen before the weights are known. Regret compares to the best
single feature for the realized weights. The random draw is not observed by
the chooser of the weights. This is a score comparison, not an accuracy bound.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.FeatureChoice

open Recovery.LayerRegret

variable {L A : Type} [Fintype L] [Preorder L] [Fintype A]

/-- Each layer carries its own observed distribution of feature occurrences. -/
noncomputable def gain (q : L → FinDist A) (r : FinDist A) (i : L) : ℝ :=
  r.expect (q i).pmf

/-- A certificate valid even if the layer priorities are only partially ordered. -/
theorem certificate (q : L → FinDist A) (r : FinDist A) (b : ℝ) :
    (∀ (a : A) (p : FinDist L), Antitone p.pmf →
      p.expect (fun i => (q i).pmf a) - p.expect (gain q r) ≤ b) ↔
    ∀ (a : A) (s : Finset L), Initial s →
      (∑ i ∈ s, ((q i).pmf a - gain q r i)) / (s.card : ℝ) ≤ b := by
  apply forall_congr'
  intro a
  simp only [← FinDist.expect_sub]
  exact robust_iff _ _

/-- With two distinct score profiles, x is the chance of selecting the second.
Let u be the greatest advantage of the first, v that of the second. -/
noncomputable def risk (u v x : ℝ) : ℝ := max (x * u) ((1 - x) * v)

theorem risk_iff (d : L → ℝ) (x b : ℝ) :
    (∀ p : FinDist L, Antitone p.pmf → risk (p.expect d) (-p.expect d) x ≤ b) ↔
      ∀ s, Initial s → risk ((∑ i ∈ s, d i) / s.card) (-((∑ i ∈ s, d i) / s.card)) x ≤ b := by
  constructor
  · intro h s hs
    rw [← flat_value s hs]
    exact h _ (flat_ordered s hs)
  · intro h p hp
    have aux (c : ℝ) (hc : ∀ s, Initial s → c * ((∑ i ∈ s, d i) / s.card) ≤ b) :
        c * p.expect d ≤ b := by
      have hw : ∀ s, Initial s → (∑ i ∈ s, c * d i) / (s.card : ℝ) ≤ b := by
        intro s hs
        rw [← mul_sum, mul_div_assoc]
        exact hc s hs
      have he := (robust_iff (fun i => c * d i) b).mpr hw p hp
      simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sum]
      simpa only [FinDist.expect_eq_sum, smul_eq_mul, mul_left_comm c] using he
    refine max_le (aux x fun s hs => (le_max_left _ _).trans (h s hs)) ?_
    rw [mul_neg, ← neg_mul]
    apply aux
    intro s hs
    rw [neg_mul_comm]
    exact (le_max_right _ _).trans (h s hs)

/-- Equalizing the two worst losses gives the unique minimax mixture. -/
theorem unique_mix {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    risk u v x ≤ u * v / (u + v) ↔ x = v / (u + v) := by
  have hp := add_pos hu hv
  rw [risk, max_le_iff, le_div_iff₀ hp, le_div_iff₀ hp, eq_div_iff hp.ne']
  constructor
  · rintro ⟨h, k⟩
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ hu
      linarith
    · apply le_of_mul_le_mul_left _ hv
      linarith
  · intro h
    constructor
    · linarith [congrArg (fun z : ℝ => u * z) h]
    · linarith [congrArg (fun z : ℝ => v * z) h]

/-- Two equally ranked top features, one lower feature, region multiplicities
three and one. The per-feature shares are (1/2,1/5,0) and (0,3/5,1). -/
theorem reversal :
    (1 / 2 + 1 / 5 / 2 : ℝ) < 3 / 5 / 2 + 1 / 3 ∧
    risk (1 / 2) (3 / 10) 0 = 3 / 10 ∧
    risk (1 / 2) (3 / 10) 1 = 1 / 2 ∧
    risk (1 / 2) (3 / 10) (3 / 8) = 3 / 16 ∧
    ∀ x : ℝ, risk (1 / 2) (3 / 10) x ≤ 3 / 16 ↔ x = 3 / 8 := by
  have h := unique_mix (u := 1 / 2) (v := 3 / 10) (by norm_num) (by norm_num)
  norm_num [risk, max_def] at h ⊢
  exact h

end Recovery.FeatureChoice
