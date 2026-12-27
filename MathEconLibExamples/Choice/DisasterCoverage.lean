/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.StockChance
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.Linarith

/-!
# Conditional service under total variation

D is the disaster event and B is the event of adequate service. Laws with
zero disaster probability impose no condition. A single missed disaster can
matter even when it is nominally null. Uses the native FinDist conditioning API.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterCoverage

open MathEconLib.Probability StockChance

variable {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (D B : Set Ω)

/-- Event probability with the same indicator as StockChance. -/
def mass (A : Set Ω) : ℝ := chance (fun _ w => w ∈ A) p 0

theorem mass_eq (A : Set Ω) [DecidablePred (· ∈ A)] : mass p A = p.probEvent A := by
  rw [FinDist.probEvent_eq_sum_ite]
  simp [mass, chance, FinDist.expect, score]

/-- The cleared inequality also applies when the conditioning mass vanishes. -/
def service (δ r : ℝ) : Prop :=
  ∀ q : FinDist Ω, p.tv q ≤ δ → r * mass q D ≤ mass q (D ∩ B)

variable {δ r : ℝ}

theorem service_iff [DecidablePred (· ∈ D)] [DecidablePred (· ∈ B)] :
    service p D B δ r ↔ ∀ q : FinDist Ω, p.tv q ≤ δ →
      ∀ h : 0 < q.probEvent D, r ≤ (q.conditionalOn D h).probEvent B := by
  constructor
  · intro hs q hq h
    rw [FinDist.probEvent_conditionalOn, le_div_iff₀ h]
    simpa only [mass_eq] using hs q hq
  · intro hs q hq
    rw [mass_eq, mass_eq]
    by_cases h : 0 < q.probEvent D
    · have hh := hs q hq h
      rwa [FinDist.probEvent_conditionalOn, le_div_iff₀ h] at hh
    · rw [le_antisymm (le_of_not_gt h) (q.probEvent_nonneg D), mul_zero]
      exact q.probEvent_nonneg _

/-- Disaster successes score one, missed disasters zero, other states r. -/
def payoff (r : ℝ) : Ω → ℝ :=
  score (fun _ w => w ∈ D ∩ B) 0 + r • (fun w => 1 - score (fun _ u => u ∈ D) 0 w)

theorem mean :
    p.expect (payoff D B r) = mass p (D ∩ B) + r * (1 - mass p D) := by
  rw [payoff, FinDist.expect_add, FinDist.expect_smul, FinDist.expect_sub,
    FinDist.expect_const, smul_eq_mul]
  rfl

/-- Exact test, with no support or lower-frequency assumption. -/
theorem exact_test (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) :
    service p D B δ r ↔ D ⊆ B ∨ r * mass p D + δ ≤ mass p (D ∩ B) := by
  constructor
  · intro hs
    by_cases h : D ⊆ B
    · exact Or.inl h
    right
    obtain ⟨w, hw, hn⟩ := Set.not_subset.mp h
    have hz : payoff D B r w = 0 := by simp [payoff, score, hw, hn]
    have test (q : FinDist Ω) (hq : p.tv q ≤ δ) : r ≤ q.expect (payoff D B r) := by
      rw [mean]
      linarith [hs q hq]
    have ha : 0 ≤ mass p D := (chance_bounds _ _ _).1
    have hb : 0 ≤ mass p (D ∩ B) := (chance_bounds _ _ _).1
    by_cases hp : 0 < mass p D
    · let d := min δ (mass p (D ∩ B))
      obtain ⟨q, ht, he⟩ := move_payoff (fun _ u => u ∈ D ∩ B) p (b := 0) (w := w)
        (by simp [hn]) (d := d) (le_min hd hb) (min_le_right _ _)
        (payoff D B r) 1 (by rintro i ⟨hi, hj⟩; simp [payoff, score, hi, hj]) hz
      have hh := test q (ht.le.trans (min_le_left _ _))
      rw [mean p] at he
      unfold d at he
      rcases le_total δ (mass p (D ∩ B)) with hl | hl
      · rw [min_eq_left hl] at he
        linarith
      · rw [min_eq_right hl] at he
        linarith [mul_pos hr hp]
    · have h0 := le_antisymm (le_of_not_gt hp) ha
      classical
      have h1 : mass p (D ∩ B) ≤ mass p D := by
        rw [mass_eq, mass_eq]
        exact p.probEvent_mono Set.inter_subset_left
      have hc : mass p Dᶜ = 1 := by
        have eqn : score (fun _ u => u ∈ Dᶜ) 0 =
            fun u => 1 - score (fun _ v => v ∈ D) 0 u := by
          funext u
          by_cases hi : u ∈ D <;> simp [score, hi]
        unfold mass chance at *
        rw [eqn, FinDist.expect_sub, FinDist.expect_const, h0, sub_zero]
      obtain ⟨q, ht, he⟩ := move_payoff (fun _ u => u ∈ Dᶜ) p (b := 0) (w := w)
        (by simp [hw]) (d := min δ 1) (le_min hd zero_le_one)
        ((min_le_right δ 1).trans hc.ge) (payoff D B r) r
        (by intro i hi; have hnD : i ∉ D := hi; simp [payoff, score, hnD]) hz
      have hh := test q (ht.le.trans (min_le_left _ _))
      rw [mean p, h0] at he
      have hl : δ ≤ 0 := le_of_not_gt fun hpos => by
        linarith [mul_pos (lt_min hpos zero_lt_one) hr]
      rw [h0, mul_zero, zero_add]
      exact hl.trans hb
  · rintro (h | h) q hq
    · rw [Set.inter_eq_self_of_subset_left h]
      exact mul_le_of_le_one_left (chance_bounds _ _ _).1 hu
    · have bounds (w : Ω) : 0 ≤ payoff D B r w ∧ payoff D B r w ≤ 1 := by
        by_cases hi : w ∈ D <;> by_cases hj : w ∈ B <;>
          simp [payoff, score, hi, hj, hr.le, hu]
      have hh := p.expect_ge_of_tv_margin q _ bounds hq (t := r) (by rw [mean]; linarith)
      rw [mean] at hh
      linarith

end MathEconLib.Examples.DisasterCoverage
