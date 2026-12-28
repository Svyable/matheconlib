/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardCovariance
import Mathlib.Tactic.Ring

/-!
# Reserve adequacy under stationary demand shocks

The centered reward is excess net withdrawal. A reserve B is breached when
cumulative withdrawals reach B. Terminal and first-passage risks are different.
The latter uses a shifted square of the Poisson-corrected balance, adapting
the second-moment recursion of RewardVariance to an absorbing event.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (P : α → FinDist α) (c : α → ℝ) (B : ℝ)

/-- Probability of reaching B by the horizon, including the starting balance. -/
def breach : ℕ → α → ℝ → ℝ
  | 0, _, z => if B ≤ z then 1 else 0
  | n + 1, i, z => if B ≤ z then 1 else (P i).expect fun j ↦ breach n j (z + c i)

variable {P c B} {μ : FinDist α} {v : α → ℝ} {D : ℝ}

private theorem scale_le (p : FinDist α) {k : ℝ} {f g : α → ℝ}
    (h : ∀ i, 0 < p.pmf i → k * f i ≤ g i) :
    k * p.expect f ≤ p.expect g := by
  have e := p.expect_mono_of_support (k • f) g fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  rwa [expect_smul, smul_eq_mul] at e

/-- The RMS bound gives a terminal probability bound for any positive reserve. -/
theorem terminal_shortfall (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hD : 0 ≤ D) (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → |v j - v i| ≤ D)
    (hB : 0 < B) (N : ℕ) :
    μ.expect (fun i ↦ rewardEval P c (fun z ↦ if B ≤ z then 1 else 0) N i 0) ≤
      (√(N * rewardCov μ P v v) + D) ^ 2 / B ^ 2 := by
  let F := rewardEval P c (fun z ↦ z ^ 2)
  let G := rewardEval P c (fun z ↦ if B ≤ z then 1 else 0)
  have aux (n : ℕ) (i : α) (z : ℝ) : B ^ 2 * G n i z ≤ F n i z := by
    induction n generalizing i z with
    | zero =>
      simp only [G, F, rewardEval]
      split
      · rename_i hz
        rw [mul_one]
        exact pow_le_pow_left₀ hB.le hz _
      · rw [mul_zero]
        exact sq_nonneg _
    | succ n ih =>
      simp only [G, F, rewardEval]
      exact scale_le (P i) fun j _ ↦ ih j _
  rw [le_div_iff₀ (pow_pos hB 2), mul_comm]
  refine (scale_le μ (f := fun i ↦ G N i 0) (g := fun i ↦ F N i 0)
    (fun i _ ↦ aux N i 0)).trans ?_
  have e := (abs_le.mp (reward_rms_error hμ hv hD span F
    (by intros; rfl) (by intros; rfl) N)).2
  simp only [rewardCov, surprise, ← sq]
  have sqle (x : ℝ) : x ≤ √x ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  exact (sqle (μ.expect fun i ↦ F N i 0)).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (by linarith only [e]) 2)

private theorem supported_next (hμ : finMixture μ P = μ)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : 0 < μ.pmf j := by
  rw [← hμ, finMixture_pmf]
  exact lt_of_lt_of_le (mul_pos hi hij) (Finset.single_le_sum
    (f := fun k ↦ μ.pmf k * (P k).pmf j)
    (fun k _ ↦ mul_nonneg (μ.nonneg k) ((P k).nonneg j)) (Finset.mem_univ i))

/-- A one-sided maximal inequality. The shift t may be optimized after the fact. -/
theorem breach_le (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → |v j - v i| ≤ D)
    (hB : D < B) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    μ.expect (fun i ↦ breach P c B N i 0) ≤
      (t ^ 2 + N * rewardCov μ P v v) / (B - D + t) ^ 2 := by
  let V (i : α) := (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2
  let A : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) (fun _ a i ↦ V i + (P i).expect a)
  have avg (n : ℕ) : μ.expect (A n) = n * μ.expect V := by
    induction n with
    | zero => change μ.expect (fun _ ↦ (0 : ℝ)) = _; simp [expect_const]
    | succ n ih =>
      change μ.expect (V + fun i ↦ (P i).expect (A n)) = _
      rw [expect_add, ← expect_finMixture, hμ, ih, Nat.cast_succ]
      ring
  have step (n : ℕ) (i : α) (hi : 0 < μ.pmf i) (w z : ℝ) :
      (P i).expect (fun j ↦ (z + c i + (v j - w)) ^ 2 + A n j) =
        (z + (v i - w)) ^ 2 + A (n + 1) i := by
    let y := z + (v i - w)
    let u := fun j ↦ v j - (P i).expect v
    have hu : (P i).expect u = 0 := by unfold u; rw [expect_sub, expect_const, sub_self]
    have e : (fun j ↦ (z + c i + (v j - w)) ^ 2 + A n j) =
        ((fun _ ↦ y ^ 2) + (2 * y) • u + (fun j ↦ u j ^ 2) + A n) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, u]
      rw [show c i = v i - (P i).expect v by linarith only [hv i hi]]
      ring
    rw [e, expect_add, expect_add, expect_add, expect_const, expect_smul, hu, smul_zero,
      add_zero, add_assoc]
  have ha (n : ℕ) (i : α) : 0 ≤ A n i := by
    induction n generalizing i with
    | zero => exact le_rfl
    | succ n ih =>
      exact add_nonneg ((P i).expect_nonneg _ fun j ↦ sq_nonneg (v j - (P i).expect v))
        ((P i).expect_nonneg _ ih)
  have hp := add_pos_of_pos_of_nonneg (sub_pos.mpr hB) ht
  have aux (i : α) (hi : 0 < μ.pmf i) (n : ℕ) (j : α) (hj : 0 < μ.pmf j) (z : ℝ) :
      (B - D + t) ^ 2 * breach P c B n j z ≤ (z + t + (v j - v i)) ^ 2 + A n j := by
    have hit (j : α) (hj : 0 < μ.pmf j) (z : ℝ) (m : ℕ) (hz : B ≤ z) :
        (B - D + t) ^ 2 * 1 ≤ (z + t + (v j - v i)) ^ 2 + A m j := by
      rw [mul_one]
      exact (pow_le_pow_left₀ hp.le
        (by linarith only [hz, (abs_le.mp (span i j hi hj)).1] :
          B - D + t ≤ z + t + (v j - v i)) 2).trans (le_add_of_nonneg_right (ha m j))
    induction n generalizing j z with
    | zero =>
      rw [breach]
      split
      · exact hit j hj z 0 ‹_›
      · rw [mul_zero]
        exact add_nonneg (sq_nonneg _) (ha 0 j)
    | succ n ih =>
      rw [breach]
      split
      · exact hit j hj z (n + 1) ‹_›
      · rw [← step n j hj (v i) (z + t), add_right_comm z t (c j)]
        exact scale_le (P j) fun a h ↦ ih a (supported_next hμ hj h) (z + c j)
  rw [le_div_iff₀ (pow_pos hp 2), mul_comm]
  have e : rewardCov μ P v v = μ.expect V := by simp only [rewardCov, V, surprise, sq]
  rw [e, ← avg, ← expect_const_add]
  apply scale_le μ
  intro i hi
  simpa using aux i hi N i hi 0

/-- Choosing the shift equal to total innovation variance divided by the
reserve margin gives a bound below one, including the zero-rate case. -/
theorem breach_probability (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → |v j - v i| ≤ D)
    (hB : D < B) (N : ℕ) :
    μ.expect (fun i ↦ breach P c B N i 0) ≤
      N * rewardCov μ P v v / (N * rewardCov μ P v v + (B - D) ^ 2) := by
  let q := N * rewardCov μ P v v
  have hq : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) (μ.expect_nonneg _ fun i ↦
    (P i).expect_nonneg _ fun j ↦ mul_self_nonneg (surprise P v i j))
  have h := sub_pos.mpr hB
  have ht := div_nonneg hq h.le
  refine (breach_le hμ hv span hB ht N).trans_eq ?_
  change ((q / (B - D)) ^ 2 + q) / (B - D + q / (B - D)) ^ 2 =
    q / (q + (B - D) ^ 2)
  rw [div_eq_div_iff (pow_pos (add_pos_of_pos_of_nonneg h ht) 2).ne'
    (add_pos_of_nonneg_of_pos hq (pow_pos h 2)).ne']
  generalize ht' : q / (B - D) = t
  have e := (div_eq_iff h.ne').mp ht'
  rw [e]
  ring

/-- Reserve sizing for a given tolerance. The same input c can measure water
draws minus inflows, power deficits, ore withdrawals or fiscal overruns,
each relative to its stationary baseline. No independence is needed. -/
theorem reserve_sufficient (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → |v j - v i| ≤ D)
    (hB : D < B) (N : ℕ) {ε : ℝ}
    (budget : (1 - ε) * (N * rewardCov μ P v v) ≤ ε * (B - D) ^ 2) :
    μ.expect (fun i ↦ breach P c B N i 0) ≤ ε := by
  refine (breach_probability hμ hv span hB N).trans ?_
  have hq : 0 ≤ N * rewardCov μ P v v := mul_nonneg (Nat.cast_nonneg _) (μ.expect_nonneg _
    fun i ↦ (P i).expect_nonneg _ fun j ↦ mul_self_nonneg (surprise P v i j))
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hq (pow_pos (sub_pos.mpr hB) 2))]
  linarith only [budget]

end MathEconLib.Probability.FinDist
