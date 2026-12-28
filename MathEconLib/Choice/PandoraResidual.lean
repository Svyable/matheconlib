/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.Pandora
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional excess and robust inspection

The reservation rule needs only the conditional mean of the excess given all other
available prizes, not joint independence of prizes. We express this finite conditional
mean by testing against every statistic of those other prizes; no choice of null-fiber
conditional probability is needed.

For a residual witness r, repricing is exact with a policy-specific residual ledger.
The regret bound involves one absolute residual per box, not the sum of two ledgers.

Suggested by scduko's review of MathEconLib #1633. The scope is the same finite
undiscounted search with recall as Pandora.lean.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Pandora

open Probability Finset

variable {I Ω : Type*} [DecidableEq I] [Fintype Ω]

/-- The conditional expected excess minus the fee, tested against statistics of the
other available prizes. Residuals are constant on each observable fiber. -/
def ExcessResidual (d : FinDist Ω) (X : Ω → I → ℝ) (s : Finset I)
    (c z : I → ℝ) (r : I → Ω → ℝ) : Prop :=
  ∀ i ∈ s,
    (∀ u v, (∀ j ∈ s, j ≠ i → X u j = X v j) → r i u = r i v) ∧
    ∀ g : Ω → ℝ,
      (∀ u v, (∀ j ∈ s, j ≠ i → X u j = X v j) → g u = g v) →
      d.expect (fun u ↦ g u * excess (X u) z i) =
        d.expect (fun u ↦ g u * (c i + r i u))

omit [DecidableEq I] in
/-- The existing independence and exact reservation assumptions give a zero residual
on every initial menu. -/
theorem excessResidual_zero_of_independent (d : FinDist Ω) (X : Ω → I → ℝ) (s : Finset I)
    (c z : I → ℝ) (hi : Independent d X)
    (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    ExcessResidual d X s c z (fun _ _ ↦ 0) := by
  intro i _
  refine ⟨fun _ _ _ ↦ rfl, fun g hg ↦ ?_⟩
  have h := hi i (fun t ↦ max (t - z i) 0) g
    (fun u v h ↦ hg u v fun j _ hj ↦ h j hj)
  change d.expect (fun u ↦ g u * excess (X u) z i) =
    d.expect g * d.expect (fun u ↦ excess (X u) z i) at h
  rw [h, hz]
  simp only [add_zero, FinDist.expect_eq_sum, smul_eq_mul, sum_mul, mul_assoc]

/-- The inspection event depends only on other boxes in the initial menu.
This strengthens inspection_iff from all other prizes to all other available prizes. -/
theorem inspection_iff_on_menu (p : Policy I) (x y : I → ℝ) (i : I)
    (n : ℕ) (s : Finset I) (a : ℝ) (h : List (I × ℝ))
    (e : ∀ j ∈ s, j ≠ i → x j = y j) :
    i ∈ (run p x n s a h).2 ↔ i ∈ (run p y n s a h).2 := by
  induction n generalizing s a h with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    split
    · rfl
    · rename_i j _
      by_cases hij : j.val = i
      · simp [hij]
      · have eq := e j.val j.property hij
        simp only [mem_insert, eq, ih _ _ _ (fun k hk hki ↦ e k (mem_of_mem_erase hk) hki)]

/-- The residual contribution from the boxes actually inspected by a strategy. -/
def residualLedger (d : FinDist Ω) (X : Ω → I → ℝ) (s : Finset I) (a : ℝ)
    (p : Policy I) (r : I → Ω → ℝ) : ℝ :=
  ∑ i ∈ s, d.expect (fun u ↦ if i ∈ (run p (X u) s.card s a []).2 then r i u else 0)

/-- Conditional repricing is exact, with an explicit residual ledger. -/
theorem reprice_residual (p : Policy I) (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (r : I → Ω → ℝ)
    (hr : ExcessResidual d X s c z r) :
    d.expect (fun u ↦ payoff p s a c (X u)) =
      d.expect (fun u ↦ payoff p s a (excess (X u) z) (X u)) +
        residualLedger d X s a p r := by
  classical
  let A := fun u ↦ (run p (X u) s.card s a []).2
  let g (i : I) (u : Ω) : ℝ := if i ∈ A u then 1 else 0
  have hs : ∀ u, A u ⊆ s := fun _ ↦ inspected_subset ..
  have swap (f : Ω → I → ℝ) :
      d.expect (fun u ↦ ∑ i ∈ A u, f u i) =
        ∑ i ∈ s, d.expect (fun u ↦ g i u * f u i) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_sum, ← sum_subset (hs u) (f := fun i ↦ g i u * f u i)
      (fun i _ h ↦ by simp [g, h])]
    exact congrArg (_ * ·) (sum_congr rfl fun i h ↦ by simp [g, h])
  have hcharge : d.expect (fun u ↦ ∑ i ∈ A u, excess (X u) z i) =
      d.expect (fun u ↦ ∑ i ∈ A u, c i) + residualLedger d X s a p r := by
    rw [swap (fun u ↦ excess (X u) z), swap (fun _ ↦ c)]
    unfold residualLedger
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have he := (hr i hi).2 (g i) (fun u v e ↦ by
      have hh := inspection_iff_on_menu p (X u) (X v) i s.card s a [] e
      simp only [g, A, hh])
    rw [he, show (fun u ↦ g i u * (c i + r i u)) =
      (fun u ↦ g i u * c i) + (fun u ↦ g i u * r i u) by funext u; simp [mul_add]]
    rw [FinDist.expect_add]
    congr 1
    apply congrArg d.expect
    funext u
    by_cases h : i ∈ A u <;> simp [g, A, h]
  unfold payoff net
  rw [FinDist.expect_sub, FinDist.expect_sub]
  change d.expect (fun u ↦ (run p (X u) s.card s a []).1) -
    d.expect (fun u ↦ ∑ i ∈ A u, c i) =
    d.expect (fun u ↦ (run p (X u) s.card s a []).1) -
      d.expect (fun u ↦ ∑ i ∈ A u, excess (X u) z i) + residualLedger d X s a p r
  linarith only [hcharge]

/-- Comparing two residual ledgers costs only one absolute residual per box. -/
theorem residualLedger_sub_le (d : FinDist Ω) (X : Ω → I → ℝ) (s : Finset I) (a : ℝ)
    (p q : Policy I) (r : I → Ω → ℝ) :
    residualLedger d X s a p r - residualLedger d X s a q r ≤
      ∑ i ∈ s, d.expect (fun u ↦ |r i u|) := by
  unfold residualLedger
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← d.expect_sub]
  apply d.expect_mono
  intro u
  by_cases hp : i ∈ (run p (X u) s.card s a []).2 <;>
    by_cases hq : i ∈ (run q (X u) s.card s a []).2 <;>
    simp [hp, hq, le_abs_self, neg_le_abs, abs_nonneg]

/-- Sharp robust regret bound under a conditional excess residual. -/
theorem regret_le_residual (p : Policy I) (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (r : I → Ω → ℝ)
    (hr : ExcessResidual d X s c z r) :
    d.expect (fun u ↦ payoff p s a c (X u)) -
      d.expect (fun u ↦ payoff (rule z) s a c (X u)) ≤
      ∑ i ∈ s, d.expect (fun u ↦ |r i u|) := by
  rw [reprice_residual p s a d X c z r hr, reprice_residual (rule z) s a d X c z r hr]
  have h : d.expect (fun u ↦ payoff p s a (excess (X u) z) (X u)) ≤
      d.expect (fun u ↦ payoff (rule z) s a (excess (X u) z) (X u)) := by
    apply d.expect_mono
    intro u
    unfold payoff
    rw [pathwise_eq _ _ _ _ _ _ le_rfl]
    exact pathwise_le ..
  linarith only [h, residualLedger_sub_le d X s a p (rule z) r]

/-- Conditional mean reservation equations alone imply full optimality. -/
theorem optimal_of_conditional_excess (p : Policy I) (s : Finset I) (a : ℝ)
    (d : FinDist Ω) (X : Ω → I → ℝ) (c z : I → ℝ)
    (hr : ExcessResidual d X s c z (fun _ _ ↦ 0)) :
    d.expect (fun u ↦ payoff p s a c (X u)) ≤
      d.expect (fun u ↦ payoff (rule z) s a c (X u)) := by
  have h := regret_le_residual p s a d X c z _ hr
  simpa [FinDist.expect_const] using h

end MathEconLib.Pandora
