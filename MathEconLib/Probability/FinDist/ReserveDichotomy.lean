/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Poisson
public import MathEconLib.Probability.FinDist.StationaryEnergy
public import MathEconLib.Probability.FinDist.PathwiseReward
public import MathEconLib.Probability.FinDist.ReserveRisk

/-!
# From stationary balance to reserve adequacy

If all stationary laws agree on the baseline, one potential supplies a
variance rate, an exact test for a finite all-path reserve, and a bound on
the probability of exhaustion by each finite horizon.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

/-- The zero-rate test works for any supplied potential, even if its
range is larger than the least feasible reserve. -/
theorem finite_reserve_iff (hμ : finMixture μ P = μ) {c v : α → ℝ}
    (hc : μ.expect c = 0)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0) :
    (∃ B : ℝ, ∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B) ↔ rewardCov μ P v v = 0 := by
  simp only [rewardCov, surprise, ← sq]
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨w, _, hw, he⟩ := (pathwise_le_iff_zero_variance hμ hc B).mp h
    exact (poisson_variance_eq hμ hv hw).trans he
  · intro h
    let D := ∑ i, |v i|
    have b (i : α) : |v i| ≤ D :=
      Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    let w := fun i ↦ D + v i
    have hw (i : α) (hi : 0 < μ.pmf i) : c i + ((P i).expect w - w i) = 0 := by
      unfold w
      rw [expect_const_add]
      linarith only [hv i hi]
    refine ⟨D + D, (pathwise_le_iff_zero_variance hμ hc _).mpr
      ⟨w, ?_, hw, (poisson_variance_eq hμ hw hv).trans h⟩⟩
    intro i _
    unfold w
    exact ⟨by linarith only [(abs_le.mp (b i)).1], add_le_add_right (abs_le.mp (b i)).2 D⟩

/-- A common stationary baseline yields one risk number for both the
infinite-horizon path test and every finite-horizon probability guarantee. -/
theorem reserve_dichotomy (hμ : finMixture μ P = μ) (c : α → ℝ)
    (balanced : ∀ ν : FinDist α, finMixture ν P = ν → ν.expect c = 0) :
    ∃ q D : ℝ, 0 ≤ q ∧ 0 ≤ D ∧
      Filter.Tendsto (fun n : ℕ ↦ rewardSecond μ P c n / n) Filter.atTop (nhds q) ∧
      ((∃ B : ℝ, ∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
        (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
          ∑ n ∈ Finset.range N, c (x n) ≤ B) ↔ q = 0) ∧
      ∀ B : ℝ, D < B → ∀ N : ℕ, μ.expect (fun i ↦ breach P c B N i 0) ≤
        N * q / (N * q + (B - D) ^ 2) := by
  obtain ⟨v, hv⟩ := (exists_poisson_iff P c 0).mpr balanced
  let D := ∑ i, |v i|
  have b (i : α) : |v i| ≤ D :=
    Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h (i : α) (_ : 0 < μ.pmf i) := hv i
  refine ⟨rewardCov μ P v v, D + D, μ.expect_nonneg _ (fun i ↦ (P i).expect_nonneg _
    fun j ↦ mul_self_nonneg (surprise P v i j)), add_nonneg hD hD, ?_,
    finite_reserve_iff hμ (balanced μ hμ) h, ?_⟩
  · simp only [rewardCov, surprise, ← sq]
    exact reward_variance_rate hμ h (rewardEval P c fun z ↦ z ^ 2)
      (by intros; rfl) (by intros; rfl)
  · intro B hB N
    exact breach_probability hμ h
      (fun i j _ _ ↦ (abs_sub _ _).trans (add_le_add (b j) (b i))) hB N

end MathEconLib.Probability.FinDist
