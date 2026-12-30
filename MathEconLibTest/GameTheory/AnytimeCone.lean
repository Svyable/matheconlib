/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Approachability.AnytimeCone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Matching pennies at every later round, against an opponent who sees the whole record -/

public section
namespace MathEconLibTest.AnytimeCone

open MathEconLib.GameTheory.Approachability MathEconLib.Probability

private theorem fair (b : Bool) : FinDist.uniform.expect (fun a ↦ pennies a b) = 0 := by
  cases b <;> norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    smul_eq_mul, pennies]

private theorem norm_pennies (a b : Bool) : ‖pennies a b‖ ≤ 1 := by
  unfold pennies
  split <;> norm_num

open Classical in
-- One rule works against every opponent, with a law of play that exists.
private theorem exists_play : ∃ play : ℝ → FinDist Bool,
    ∀ (opp : List (Bool × Bool) → Bool) (T : ℕ),
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : FinDist Ω) (H : ℕ → Ω → List (Bool × Bool)),
      IsSampledPlay (fun h ↦ play (total pennies h)) μ (fun n ω ↦ opp (H n ω)) H T ∧
      ∀ N : ℕ,
        μ.expect (fun ω ↦ if Escapes pennies {0} (1 / 2) N T (H T ω) then (1 : ℝ) else 0) ≤
          2 * Real.exp (-N / 8) ∧
        μ.expect (fun ω ↦ if Escapes pennies {0} 1 N T (H T ω) then (1 : ℝ) else 0) ≤
          2 * (1 / 2) ^ N := by
  obtain ⟨play, hplay⟩ := exists_anytime_strategy zero_lt_one (convex_singleton (0 : ℝ))
    isClosed_singleton (Set.mem_singleton 0) (by simp) pennies norm_pennies
    (fun r _ ↦ ⟨FinDist.uniform, fun b ↦ by rw [fair, inner_zero_right]⟩)
  refine ⟨play, fun opp T ↦ ?_⟩
  obtain ⟨Ω, inst, μ, H, hH⟩ :=
    exists_isSampledPlay (fun h ↦ play (total pennies h)) opp T
  refine ⟨Ω, inst, μ, H, hH, fun N ↦ ⟨?_, ?_⟩⟩
  · refine (hplay μ _ H T hH N (ε := 1 / 2) (by norm_num)).1.trans_eq ?_
    congr 2
    ring
  · have h := (hplay μ _ H T hH N zero_le_one).2 le_rfl
    norm_num at h ⊢
    exact h

open Classical in
-- No rule concedes less than `2 * (1 / 2) ^ N` at the extreme level.
example (σ : List (Bool × Bool) → FinDist Bool) {N : ℕ} (hN : 0 < N) :
    ∃ opp : List (Bool × Bool) → Bool, ∀ T, N ≤ T →
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : FinDist Ω) (H : ℕ → Ω → List (Bool × Bool)),
      IsSampledPlay σ μ (fun n ω ↦ opp (H n ω)) H T ∧
      2 * (1 / 2) ^ N ≤
        μ.expect (fun ω ↦ if Escapes pennies {0} 1 N T (H T ω) then (1 : ℝ) else 0) := by
  obtain ⟨opp, hopp⟩ := exists_opponent_escapes σ le_rfl (by omega : N < 2 * N)
  refine ⟨opp, fun T hT ↦ ?_⟩
  obtain ⟨Ω, inst, μ, H, hH⟩ := exists_isSampledPlay σ opp T
  refine ⟨Ω, inst, μ, H, hH, ?_⟩
  have h := (hopp μ H T hT hH).2
  have he : (2 * (N : ℝ) - N) / N = 1 := by
    rw [two_mul, add_sub_cancel_right, div_self (Nat.cast_ne_zero.2 hN.ne')]
  rw [he, Nat.choose_self, Nat.cast_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [one_div, inv_pow, div_eq_mul_inv]

end MathEconLibTest.AnytimeCone
