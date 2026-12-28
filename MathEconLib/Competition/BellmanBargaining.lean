/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.NashBilateralBargaining
public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-horizon bargaining with continuation outside options

A deterministic one-shot agreement may be accepted now or postponed to the next offer.
Agreement ends the game; waiting yields no current surplus and expiration pays zero. Both
parties use a common nonnegative discount and can transfer utility frictionlessly in either
direction. The aggregate value is computed with the native Bellman decision problem.
Individual disagreement payoffs may split this continuation value arbitrarily, but must sum
to it. The inherited bilateral Nash product determines the price of agreement relative to
those payoffs. At equality we permit immediate agreement (waiting ties).

These are transferable-surplus and Nash-product certificates, not an alternating-offer game,
equilibrium characterization, or claim about unrestricted bargaining protocols.
-/

@[expose] public section

namespace MathEconLib.Competition.BellmanBargaining

open MathEconLib.DynamicProgramming MathEconLib.Competition.BilateralBargaining NNReal

/-- Boolean true accepts an offer and ends the process; false waits one period.
The terminal state stays terminal under either action. -/
def problem (surplus : ℕ → ℝ) : FiniteDecisionProblem (Option ℕ) Bool where
  feasible := fun _ ↦ Finset.univ
  feasible_nonempty := fun _ ↦ ⟨false, Finset.mem_univ _⟩
  reward := fun s a ↦ match s with
    | none => 0
    | some t => if a then surplus t else 0
  transition := fun s a ↦ match s with
    | none => none
    | some t => if a then none else some (t + 1)

/-- Value with a specified number of remaining bargaining opportunities. -/
noncomputable def value (surplus : ℕ → ℝ) (β : ℝ≥0) : ℕ → Option ℕ → ℝ
  | 0 => 0
  | n + 1 => (problem surplus).bellman β (value surplus β n)

/-- Expiration pays zero, independent of the remaining horizon. -/
theorem value_terminal (surplus : ℕ → ℝ) (β : ℝ≥0) (n : ℕ) :
    value surplus β n none = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (problem surplus).bellman β (value surplus β n) none = 0
    obtain ⟨a, _, h⟩ := (problem surplus).exists_bellman_eq β (value surplus β n) none
    rw [h]
    simp [FiniteDecisionProblem.objective, problem, ih]

/-- Native Bellman recursion: accept the current surplus or keep the discounted option. -/
theorem value_step (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    value surplus β (n + 1) (some t) =
      max (surplus t) ((β : ℝ) * value surplus β n (some (t + 1))) := by
  change (problem surplus).bellman β (value surplus β n) (some t) = _
  let D := problem surplus
  let v := value surplus β n
  have hA : D.objective β v (some t) true = surplus t := by
    simp [D, v, FiniteDecisionProblem.objective, problem, value_terminal]
  have hW : D.objective β v (some t) false = (β : ℝ) * v (some (t + 1)) := by
    simp [D, FiniteDecisionProblem.objective, problem]
  obtain ⟨a, _, h⟩ := D.exists_bellman_eq β v (some t)
  apply le_antisymm
  · change D.bellman β v (some t) ≤ _
    rw [h]
    cases a
    · rw [hW]; exact le_max_right _ _
    · rw [hA]; exact le_max_left _ _
  · apply max_le
    · rw [← hA]
      exact D.objective_le_bellman β v (some t) (Finset.mem_univ _)
    · rw [← hW]
      exact D.objective_le_bellman β v (some t) (Finset.mem_univ _)

/-- Waiting through expiration avoids any negative agreement surplus. -/
theorem value_nonneg (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    0 ≤ value surplus β n (some t) := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [value_step]
    exact (mul_nonneg β.coe_nonneg (ih (t + 1))).trans (le_max_right _ _)

/-- Every available discounted offer is a lower bound on the native value. -/
theorem discounted_offer_le (surplus : ℕ → ℝ) (β : ℝ≥0) (n t k : ℕ) (hk : k < n) :
    (β : ℝ) ^ k * surplus (t + k) ≤ value surplus β n (some t) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    rw [value_step]
    cases k with
    | zero => simp
    | succ k =>
      have h := ih (t + 1) k (Nat.lt_of_succ_lt_succ hk)
      have hm := mul_le_mul_of_nonneg_left h β.coe_nonneg
      rw [pow_succ']
      have he : t + (k + 1) = t + 1 + k := by omega
      rw [he, mul_assoc]
      exact hm.trans (le_max_right _ _)

/-- Some actual discounted offer attains the value, unless expiration does. -/
theorem value_attains (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    value surplus β n (some t) = 0 ∨
      ∃ k < n, value surplus β n (some t) = (β : ℝ) ^ k * surplus (t + k) := by
  induction n generalizing t with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [value_step]
    rcases le_total ((β : ℝ) * value surplus β n (some (t + 1))) (surplus t) with h|h
    · rw [max_eq_left h]
      exact Or.inr ⟨0, Nat.zero_lt_succ n, by simp⟩
    · rw [max_eq_right h]
      rcases ih (t + 1) with hzero | ⟨k, hk, he⟩
      · exact Or.inl (by rw [hzero, mul_zero])
      · refine Or.inr ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        rw [he, pow_succ', mul_assoc, show t + (k + 1) = t + 1 + k by omega]

/-- Exact horizon benchmark: bound zero and every discounted offer, and nothing else. -/
theorem horizon_bound_iff (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) (C : ℝ) :
    value surplus β n (some t) ≤ C ↔
      0 ≤ C ∧ ∀ k < n, (β : ℝ) ^ k * surplus (t + k) ≤ C := by
  constructor
  · intro h
    exact ⟨(value_nonneg surplus β n t).trans h,
      fun k hk ↦ (discounted_offer_le surplus β n t k hk).trans h⟩
  · rintro ⟨h0, h⟩
    rcases value_attains surplus β n t with hz | ⟨k, hk, he⟩
    · rw [hz]; exact h0
    · rw [he]; exact h k hk

/-- Immediate agreement is weakly optimal iff the current surplus covers expiration
and every later discounted surplus. At ties we allow acceptance. -/
theorem accept_iff_future (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    (β : ℝ) * value surplus β n (some (t + 1)) ≤ surplus t ↔
      0 ≤ surplus t ∧ ∀ k < n, (β : ℝ) ^ (k + 1) * surplus (t + (k + 1)) ≤ surplus t := by
  constructor
  · intro h
    refine ⟨(mul_nonneg β.coe_nonneg (value_nonneg surplus β n (t + 1))).trans h, ?_⟩
    intro k hk
    have hs := discounted_offer_le surplus β n (t + 1) k hk
    have hm := mul_le_mul_of_nonneg_left hs β.coe_nonneg
    rw [pow_succ', mul_assoc, show t + (k + 1) = t + 1 + k by omega]
    exact hm.trans h
  · rintro ⟨h0, h⟩
    rcases value_attains surplus β n (t + 1) with hz | ⟨k, hk, he⟩
    · simpa [hz] using h0
    · rw [he]
      have hh := h k hk
      rw [pow_succ', mul_assoc, show t + (k + 1) = t + 1 + k by omega] at hh
      exact hh

/-- Resolve an exact Bellman tie in favor of agreement. -/
noncomputable def acceptNow (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) : Bool := by
  classical
  exact if (β : ℝ) * value surplus β n (some (t + 1)) ≤ surplus t then true else false

/-- The explicit tie-breaking rule is exactly the weak surplus threshold. -/
theorem acceptNow_iff (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    acceptNow surplus β n t = true ↔
      (β : ℝ) * value surplus β n (some (t + 1)) ≤ surplus t := by
  classical
  unfold acceptNow
  split_ifs <;> simp_all

/-- This deterministic action attains the native one-step Bellman optimum. -/
theorem acceptNow_attains (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ) :
    value surplus β (n + 1) (some t) =
      (problem surplus).objective β (value surplus β n) (some t) (acceptNow surplus β n t) := by
  classical
  rw [value_step]
  unfold acceptNow
  split_ifs with h
  · simp [FiniteDecisionProblem.objective, problem, value_terminal, max_eq_left h]
  · simp [FiniteDecisionProblem.objective, problem, max_eq_right (le_of_not_ge h)]

/-- The exact acceptance condition using the actual bilateral implementability predicate,
provided disagreement payoffs account for the entire discounted continuation. -/
theorem bargain_accept_iff (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ)
    (g₁ g₂ d₁ d₂ : ℝ) (hg : g₁ + g₂ = surplus t)
    (hd : d₁ + d₂ = (β : ℝ) * value surplus β n (some (t + 1))) :
    Implementable 1 1 (g₁ - d₁) (g₂ - d₂) ↔
      value surplus β (n + 1) (some t) = surplus t := by
  rw [frictionless_iff, value_step]
  constructor
  · intro h
    exact max_eq_left (by linarith only [h, hg, hd])
  · intro h
    have hle := le_max_right (surplus t) ((β : ℝ) * value surplus β n (some (t + 1)))
    rw [h] at hle
    linarith only [hle, hg, hd]

/-- Strictly positive residual surplus is exactly strict bilateral implementability. -/
theorem bargain_strict_iff (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ)
    (g₁ g₂ d₁ d₂ : ℝ) (hg : g₁ + g₂ = surplus t)
    (hd : d₁ + d₂ = (β : ℝ) * value surplus β n (some (t + 1))) :
    StrictlyImplementable 1 1 (g₁ - d₁) (g₂ - d₂) ↔
      (β : ℝ) * value surplus β n (some (t + 1)) < surplus t := by
  rw [frictionless_strict_iff]
  constructor <;> intro h <;> linarith only [h, hg, hd]

/-- Once agreement is weakly optimal, the inherited frictionless Nash-product
optimizer attains exactly one quarter of the squared residual surplus. -/
theorem bargain_product (surplus : ℕ → ℝ) (β : ℝ≥0) (n t : ℕ)
    (g₁ g₂ d₁ d₂ : ℝ) (hg : g₁ + g₂ = surplus t)
    (hd : d₁ + d₂ = (β : ℝ) * value surplus β n (some (t + 1)))
    (ha : (β : ℝ) * value surplus β n (some (t + 1)) ≤ surplus t) :
    IsGreatest
      (gainProduct 1 (g₁ - d₁) (g₂ - d₂) '' {q | LeftIR 1 (g₁ - d₁) (g₂ - d₂) q} ∪
        gainProduct 1 (g₂ - d₂) (g₁ - d₁) '' {q | LeftIR 1 (g₂ - d₂) (g₁ - d₁) q})
      (((surplus t - (β : ℝ) * value surplus β n (some (t + 1))) / 2) ^ 2) := by
  have hsum : (g₁ - d₁) + (g₂ - d₂) =
      surplus t - (β : ℝ) * value surplus β n (some (t + 1)) := by
    linarith only [hg, hd]
  simpa only [hsum] using frictionless_product_optimum (g₁ - d₁) (g₂ - d₂)
    (by linarith only [hsum, ha])

end MathEconLib.Competition.BellmanBargaining
