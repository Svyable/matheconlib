/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Poisson
public import MathEconLib.Probability.FinDist.PathwiseReward
public import MathEconLib.Probability.FinDist.RewardVariance

/-!
# Zero variance rate forces a uniform path budget

For a finite stationary chain and centered reward, sublinear second moments
already imply bounded rewards along every possible history on the support.
No Poisson solution is assumed. Redirect off-support rows to the original law.
Every invariant law of the resulting chain is dominated by the original law,
so linear lower bounds on the square force a zero mean under every such law.
The stationary-mean criterion now supplies the missing potential.
-/

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}
  {c : α → ℝ} {F : ℕ → α → ℝ → ℝ}

private theorem dominated_mean_zero {ν : FinDist α} (hν : finMixture ν P = ν)
    (dom : ∀ i, 0 < ν.pmf i → 0 < μ.pmf i)
    (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (rate : Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop (𝓝 0)) :
    ν.expect c = 0 := by
  let K := ∑ i, ν.pmf i / μ.pmf i
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ div_nonneg (ν.nonneg i) (μ.nonneg i)
  have weight (i : α) : ν.pmf i ≤ K * μ.pmf i := by
    rcases (ν.nonneg i).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg hk (μ.nonneg i)
    apply (div_le_iff₀ (dom i h)).mp
    exact Finset.single_le_sum (f := fun j ↦ ν.pmf j / μ.pmf j)
      (fun j _ ↦ div_nonneg (ν.nonneg j) (μ.nonneg j)) (Finset.mem_univ i)
  have nn (n : ℕ) (i : α) (z : ℝ) : 0 ≤ F n i z := by
    induction n generalizing i z with
    | zero => rw [h0]; exact sq_nonneg _
    | succ n ih => rw [hs]; exact (P i).expect_nonneg _ fun j ↦ ih j _
  have major (n : ℕ) : ν.expect (fun i ↦ F n i 0) ≤ K * μ.expect (fun i ↦ F n i 0) := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight i) (nn n i 0)
  let M : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) (fun _ u i ↦ c i + (P i).expect u)
  have mean (n : ℕ) : ν.expect (M n) = n * ν.expect c := by
    induction n with
    | zero => change ν.expect (fun _ ↦ (0 : ℝ)) = _; simp [expect_const]
    | succ n ih =>
      change ν.expect (c + fun i ↦ (P i).expect (M n)) = _
      rw [expect_add, ← expect_finMixture, hν, ih, Nat.cast_succ]
      ring
  have nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    obtain ⟨k, hk'⟩ := exists_nat_gt r
    exact (eventually_ge_atTop k).mono fun n hn ↦ hk'.le.trans (Nat.cast_le.mpr hn)
  have slope (t : ℝ) : t * ν.expect c ≤ 0 := by
    have lower (n : ℕ) (i : α) (z : ℝ) : t * (z + M n i) - t ^ 2 ≤ F n i z := by
      induction n generalizing i z with
      | zero =>
        rw [h0]
        change t * (z + 0) - t ^ 2 ≤ _
        nlinarith [sq_nonneg (z - t)]
      | succ n ih =>
        rw [hs]
        have e := (P i).expect_mono (t • ((fun _ ↦ z + c i) + M n) - fun _ ↦ t ^ 2)
          (fun j ↦ F n j (z + c i)) (fun j ↦ ih j _)
        change (P i).expect (fun j ↦ (t • ((fun _ ↦ z + c i) + M n) : α → ℝ) j - t ^ 2) ≤ _ at e
        rw [expect_sub, expect_smul, expect_add, expect_const, expect_const, smul_eq_mul,
          add_assoc] at e
        exact e
    have conv : Tendsto (fun n : ℕ ↦ K * (μ.expect (fun i ↦ F n i 0) / n) +
        t ^ 2 / n) atTop (𝓝 0) := by
      simpa using (rate.const_mul K).add (nat.const_div_atTop (t ^ 2))
    apply ge_of_tendsto conv
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := ν.expect_mono (fun i ↦ (t • M n) i - t ^ 2) (fun i ↦ F n i 0)
      fun i ↦ by simpa [smul_eq_mul] using lower n i 0
    rw [expect_sub, expect_smul, expect_const, mean, smul_eq_mul] at h
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [h, major n]
  linarith only [slope 1, slope (-1)]

private theorem local_solution (hμ : finMixture μ P = μ)
    (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (rate : Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop (𝓝 0)) :
    ∃ v : α → ℝ, ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0 := by
  classical
  let Q : α → FinDist α := fun i ↦ if 0 < μ.pmf i then P i else μ
  have means (ν : FinDist α) (hν : finMixture ν Q = ν) : ν.expect c = 0 := by
    have dom (j : α) (hj : 0 < ν.pmf j) : 0 < μ.pmf j := by
      by_contra h
      have hz : μ.pmf j = 0 := le_antisymm (le_of_not_gt h) (μ.nonneg j)
      have col (i : α) : (Q i).pmf j = 0 := by
        unfold Q
        split
        next hi =>
          by_contra hn
          apply h
          rw [← hμ, finMixture_pmf]
          exact lt_of_lt_of_le (mul_pos hi (lt_of_le_of_ne ((P i).nonneg j) (Ne.symm hn)))
            (Finset.single_le_sum (f := fun k ↦ μ.pmf k * (P k).pmf j)
              (fun k _ ↦ mul_nonneg (μ.nonneg k) ((P k).nonneg j)) (Finset.mem_univ i))
        next => exact hz
      rw [← hν, finMixture_pmf] at hj
      simp only [col, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hj
    have stat : finMixture ν P = ν := by
      refine Eq.trans ?_ hν
      apply FinDist.ext
      intro j
      rw [finMixture_pmf, finMixture_pmf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (ν.nonneg i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      · rw [show Q i = P i from ite_eq_left (dom i hi)]
    exact dominated_mean_zero stat dom h0 hs rate
  obtain ⟨v, hv⟩ := (exists_poisson_iff Q c 0).mpr means
  exact ⟨v, fun i hi ↦ by simpa only [Q, ite_eq_left hi] using hv i⟩

public section

/-- Sublinear stationary second moments are equivalent to a single absolute
bound for all supported finite paths. No irreducibility, mixing, or supplied
solution of the Poisson equation is required. -/
theorem zero_rate_iff_bounded_paths (hμ : finMixture μ P = μ) (hc : μ.expect c = 0)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i)) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop (𝓝 0) ↔
      ∃ B : ℝ, ∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
        (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
          |∑ n ∈ Finset.range N, c (x n)| ≤ B := by
  constructor
  · intro rate
    obtain ⟨v, hv⟩ := local_solution hμ h0 hs rate
    let A := ∑ i, |v i|
    let w := fun i ↦ v i + A
    have hw (i : α) (hi : 0 < μ.pmf i) : c i + ((P i).expect w - w i) = 0 := by
      have e : (P i).expect w = (P i).expect v + A := by
        change (P i).expect (v + fun _ ↦ A) = _
        rw [expect_add, expect_const]
      rw [e]
      unfold w
      linarith only [hv i hi]
    have hz := tendsto_nhds_unique (reward_variance_rate hμ hw F h0 hs) rate
    have cap := (pathwise_le_iff_zero_variance hμ hc (A + A)).mpr
      ⟨w, fun i _ ↦ by
        have b : |v i| ≤ A := Finset.single_le_sum (f := fun j ↦ |v j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
        exact ⟨neg_le_iff_add_nonneg.mp (abs_le.mp b).1, add_le_add_left (abs_le.mp b).2 A⟩,
        hw, hz⟩
    exact ⟨_, abs_pathwise_le hμ hc cap⟩
  · rintro ⟨B, cap⟩
    obtain ⟨v, _, hv, hz⟩ := (pathwise_le_iff_zero_variance hμ hc B).mp
      (fun x hx N hp ↦ (le_abs_self _).trans (cap x hx N hp))
    have limit := reward_variance_rate hμ hv F h0 hs
    rwa [hz] at limit

/-- A finite, one-sided test for zero variance rate. It suffices to exclude
profitable closed walks of length at most the number of states, starting in
the stationary support. Rewards accrue on departure. -/
theorem zero_rate_iff_no_short_gain (hμ : finMixture μ P = μ) (hc : μ.expect c = 0)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i)) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop (𝓝 0) ↔
      ∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N ≤ Fintype.card α,
        (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) → x N = x 0 →
          ∑ n ∈ Finset.range N, c (x n) ≤ 0 := by
  rw [zero_rate_iff_bounded_paths hμ hc F h0 hs]
  constructor
  · rintro ⟨B, cap⟩
    exact ((pathwise_le_iff_short hμ hc B).mp
      (fun x hx N hp ↦ (le_abs_self _).trans (cap x hx N hp))).2
  · intro cycles
    let C := ∑ i, |c i|
    let B := ∑ _ ∈ Finset.range (Fintype.card α), C
    refine ⟨B, abs_pathwise_le hμ hc ((pathwise_le_iff_short hμ hc B).mpr ⟨?_, cycles⟩)⟩
    intro x _ N hN _
    calc
      _ ≤ ∑ _ ∈ Finset.range N, C := Finset.sum_le_sum fun n _ ↦
        (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |c i|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (x n)))
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN.le)
        fun _ _ _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _

end

end MathEconLib.Probability.FinDist
