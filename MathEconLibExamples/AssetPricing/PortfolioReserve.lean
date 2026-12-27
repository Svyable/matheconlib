/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ReserveDichotomy
public import MathEconLibExamples.AssetPricing.MarkovPricing
import Mathlib.Tactic.Ring

/-!
# Joint reserve for correlated public expenditures

Weights convert withdrawals into one funding unit. The budget test concerns
one pooled fund. It cannot guarantee that distinct physical stores never empty.
The same quadratic form controls pricing and finite-horizon liquidity.
-/

@[expose] public section

namespace MathEconLibExamples.MarkovPricing

open MathEconLib.Probability FinDist Filter

variable {α I : Type*} [Fintype α] [Fintype I] {μ : FinDist α} {P : α → FinDist α}

/-- A fixed portfolio has an all-path cap iff its innovations cancel on
every supported transition. Otherwise finite-horizon cover may still be cheap. -/
theorem pooled_reserve [DecidableEq α] (hμ : finMixture μ P = μ)
    (c v : I → α → ℝ)
    (hv : ∀ a i, 0 < μ.pmf i → c a i + ((P i).expect (v a) - v a i) = 0)
    (x : I → ℝ)
    (D : ℝ) (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j →
      |(∑ a, x a * v a j) - ∑ a, x a * v a i| ≤ D) :
    let u := fun i ↦ ∑ a, x a * v a i
    let f := fun i ↦ ∑ a, x a * c a i
    let q := ∑ a, ∑ b, x a * x b * rewardCov μ P (v a) (v b)
    (∀ γ g, PortfolioAllocation.score (edges μ P) γ (exposure P g u) = g - γ / 2 * q) ∧
    ((∃ B : ℝ, ∀ y : ℕ → α, 0 < μ.pmf (y 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (y n)).pmf (y (n + 1))) →
        ∑ n ∈ Finset.range N, f (y n) ≤ B) ↔
      ∀ i, 0 < μ.pmf i → ∀ j, 0 < (P i).pmf j → ∑ a, x a * surprise P (v a) i j = 0) ∧
    ∀ B : ℝ, D < B → ∀ N : ℕ, ∀ ε : ℝ, (1 - ε) * (N * q) ≤ ε * (B - D) ^ 2 →
      μ.expect (fun i ↦ breach P f B N i 0) ≤ ε := by
  intro u f q
  have hu (i : α) (hi : 0 < μ.pmf i) : f i + ((P i).expect u - u i) = 0 := by
    have e : (P i).expect u = ∑ a, x a * (P i).expect (v a) := by
      simp only [u, expect_eq_sum, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e]
    unfold f u
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    rw [← mul_sub, ← mul_add, hv a i hi, mul_zero]
  have hc : μ.expect f = 0 := by
    have he : μ.expect (f + fun i ↦ (P i).expect u - u i) = 0 := by
      rw [expect_eq_sum_support]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Pi.add_apply, hu i (Finset.mem_filter.mp hi).2, smul_zero]
    rwa [expect_add, expect_sub, ← expect_finMixture, hμ, sub_self, add_zero] at he
  have rate : Tendsto (fun n : ℕ ↦ rewardSecond μ P f n / n) atTop
      (nhds (rewardCov μ P u u)) := by
    simp only [rewardCov, surprise, ← sq]
    exact reward_variance_rate hμ hu (rewardEval P f fun z ↦ z ^ 2)
      (by intros; rfl) (by intros; rfl)
  have e : rewardCov μ P u u = q :=
    tendsto_nhds_unique rate (portfolio_variance_rate hμ c v hv x)
  refine ⟨fun γ g ↦ ?_, ?_, fun B hB N ε h ↦ ?_⟩
  · rw [exposure_score, e]
  · rw [finite_reserve_iff hμ hc hu, e]
    exact rewardCov_zero_iff μ P v x
  · apply reserve_sufficient hμ hu span hB N
    rwa [e]

/-- For 5% breach tolerance the squared margin must cover nineteen times
the horizon variance in this sufficient test. -/
theorem five_percent (q m : ℝ) (N : ℕ) :
    (1 - 1 / 20) * (N * q) ≤ 1 / 20 * m ^ 2 ↔ 19 * (N * q) ≤ m ^ 2 := by
  constructor <;> intro h <;> linarith only [h]

end MathEconLibExamples.MarkovPricing
