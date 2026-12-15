/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MarkovFiniteBridge

/-!
# Sharp finite Dobrushin coefficient

Fork-only research. The signed-vector argument splits a zero-mass vector into
positive and negative parts of equal total mass. Their product is an explicit
transport certificate; no common lower envelope across all rows is required.
The coefficient characterization is classical, not a novelty claim.
-/

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.Markov
open MarkovFiniteResearch
open scoped BigOperators

namespace MarkovPairwiseResearch

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The sharp bound is a consequence of zero total signed mass, independently
of stochastic normalization of the rows. -/
theorem signed_pairwise_bound (w : A → ℝ) (p : A → B → ℝ) (q : ℝ)
    (hw : ∑ s, w s = 0)
    (hp : ∀ s t, (∑ j, |p s j - p t j|) ≤ 2 * q) :
    (∑ j, |∑ s, w s * p s j|) ≤ q * ∑ s, |w s| := by
  classical
  let u : A → ℝ := fun s => max (w s) 0
  let v : A → ℝ := fun s => max (-w s) 0
  let m : ℝ := ∑ s, u s
  have hu (s : A) : 0 ≤ u s := le_max_right _ _
  have hv (s : A) : 0 ≤ v s := le_max_right _ _
  have hdiff (s : A) : u s - v s = w s := by
    dsimp [u, v]
    by_cases h : 0 ≤ w s
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have hn : w s ≤ 0 := le_of_not_ge h
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
      ring
  have habs (s : A) : |w s| = u s + v s := by
    dsimp [u, v]
    by_cases h : 0 ≤ w s
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · have hn : w s ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos hn, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_add]
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun s _ => hu s
  have hzero : (∑ s, (u s - v s)) = 0 := by
    simpa only [hdiff] using hw
  rw [Finset.sum_sub_distrib] at hzero
  have hmv : (∑ s, v s) = m := (sub_eq_zero.mp hzero).symm
  have habssum : (∑ s, |w s|) = 2 * m := by
    calc
      (∑ s, |w s|) = ∑ s, (u s + v s) :=
        Finset.sum_congr rfl (fun s _ => habs s)
      _ = m + m := by rw [Finset.sum_add_distrib, hmv]
      _ = 2 * m := by ring
  by_cases hmz : m = 0
  · have hz : (∑ s, |w s|) = 0 := by rw [habssum, hmz, mul_zero]
    have hwz (s : A) : w s = 0 := by
      have hs : |w s| ≤ ∑ t, |w t| :=
        Finset.single_le_sum (fun t _ => abs_nonneg (w t)) (Finset.mem_univ s)
      rw [hz] at hs
      exact abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))
    simp [hwz]
  have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmz)
  have hfirst (j : B) :
      (∑ s, ∑ t, (u s * v t) * p s j) = m * ∑ s, u s * p s j := by
    calc
      (∑ s, ∑ t, (u s * v t) * p s j) =
          ∑ s, (u s * p s j) * (∑ t, v t) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = m * ∑ s, u s * p s j := by
        rw [hmv, ← Finset.sum_mul, mul_comm]
  have hsecond (j : B) :
      (∑ s, ∑ t, (u s * v t) * p t j) = m * ∑ t, v t * p t j := by
    rw [Finset.sum_comm]
    calc
      (∑ t, ∑ s, (u s * v t) * p t j) =
          ∑ t, (v t * p t j) * (∑ s, u s) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = m * ∑ t, v t * p t j := by
        change (∑ t, (v t * p t j) * m) = _
        rw [← Finset.sum_mul, mul_comm]
  have hid (j : B) :
      m * (∑ s, w s * p s j) =
        ∑ s, ∑ t, (u s * v t) * (p s j - p t j) := by
    calc
      m * (∑ s, w s * p s j) =
          m * ((∑ s, u s * p s j) - ∑ s, v s * p s j) := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        rw [← sub_mul, hdiff]
      _ = (∑ s, ∑ t, (u s * v t) * p s j) -
          (∑ s, ∑ t, (u s * v t) * p t j) := by
        rw [hfirst, hsecond]
        ring
      _ = ∑ s, ∑ t, (u s * v t) * (p s j - p t j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
  have hcoord (j : B) :
      m * |∑ s, w s * p s j| ≤ ∑ s, ∑ t, (u s * v t) * |p s j - p t j| := by
    calc
      m * |∑ s, w s * p s j| = |m * (∑ s, w s * p s j)| := by
        rw [abs_mul, abs_of_nonneg hm0]
      _ = |∑ s, ∑ t, (u s * v t) * (p s j - p t j)| := congrArg abs (hid j)
      _ ≤ ∑ s, |∑ t, (u s * v t) * (p s j - p t j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, ∑ t, (u s * v t) * |p s j - p t j| := by
        apply Finset.sum_le_sum
        intro s _
        calc
          |∑ t, (u s * v t) * (p s j - p t j)| ≤
              ∑ t, |(u s * v t) * (p s j - p t j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ t, (u s * v t) * |p s j - p t j| := by
            apply Finset.sum_congr rfl
            intro t _
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hu s) (hv t))]
  have htotal : m * (∑ j, |∑ s, w s * p s j|) ≤ (2 * q) * m * m := by
    calc
      m * (∑ j, |∑ s, w s * p s j|) =
          ∑ j, m * |∑ s, w s * p s j| := by rw [Finset.mul_sum]
      _ ≤ ∑ j, ∑ s, ∑ t, (u s * v t) * |p s j - p t j| :=
        Finset.sum_le_sum fun j _ => hcoord j
      _ = ∑ s, ∑ t, (u s * v t) * (∑ j, |p s j - p t j|) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
      _ ≤ ∑ s, ∑ t, (u s * v t) * (2 * q) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hp s t) (mul_nonneg (hu s) (hv t))
      _ = ∑ s, (u s * m) * (2 * q) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.sum_mul, ← Finset.mul_sum, hmv]
      _ = (2 * q) * m * m := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change m * m * (2 * q) = _
        ring
  have hscaled : m * (∑ j, |∑ s, w s * p s j|) ≤
      m * (q * ∑ s, |w s|) := by
    calc
      _ ≤ (2 * q) * m * m := htotal
      _ = _ := by rw [habssum]; ring
  by_contra h
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left (lt_of_not_ge h) hmpos)

/-- The exact universal contraction factors are precisely the nonnegative
numbers bounding half the pairwise L1 row diameter. -/
theorem row_distance_iff_contraction (P : A → FinDist B) (q : ℝ) (hq : 0 ≤ q) :
    (∀ s t, l1 (P s) (P t) ≤ 2 * q) ↔
    (∀ μ ν : FinDist A,
      l1 (FinDist.finMixture μ P) (FinDist.finMixture ν P) ≤ q * l1 μ ν) := by
  constructor
  · intro h μ ν
    have hz : (∑ s, (μ.pmf s - ν.pmf s)) = 0 := by
      rw [Finset.sum_sub_distrib, μ.sum_one, ν.sum_one, sub_self]
    have hb := signed_pairwise_bound (fun s => μ.pmf s - ν.pmf s)
      (fun s j => (P s).pmf j) q hz h
    unfold l1
    simpa only [FinDist.finMixture_pmf, sub_mul, Finset.sum_sub_distrib] using hb
  · intro h s t
    classical
    have hb := h (FinDist.pure s) (FinDist.pure t)
    rw [FinDist.finMixture_pure_left, FinDist.finMixture_pure_left] at hb
    calc
      l1 (P s) (P t) ≤ q * l1 (FinDist.pure s) (FinDist.pure t) := hb
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (l1_le_two _ _) hq
      _ = 2 * q := mul_comm _ _

/-- Pairwise row overlap at one horizon gives the full stationary-law
theorem without the need for a single common accessible state. -/
theorem exists_unique_stationary_of_pairwise [Nonempty A]
    (P : A → FinDist A) (k : ℕ) (_hk : 0 < k) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrows : ∀ s t, l1 (rowPower P k s) (rowPower P k t) ≤ 2 * q) :
    ∃ π : FinDist A, FinDist.finMixture π P = π ∧
      (∀ ν : FinDist A, FinDist.finMixture ν P = ν → ν = π) ∧
      ∀ (μ : FinDist A) (n : ℕ), l1 (iterStep P n μ) π ≤ 2 * q ^ (n / k) := by
  have hstep (μ ν : FinDist A) : l1 (step P μ) (step P ν) ≤ l1 μ ν :=
    FinDist.sum_abs_finMixture_sub_le μ ν P
  have hblock (μ ν : FinDist A) :
      l1 ((step P)^[k] μ) ((step P)^[k] ν) ≤ q * l1 μ ν := by
    change l1 (iterStep P k μ) (iterStep P k ν) ≤ _
    rw [iterStep_eq_finMixture_rowPower P μ k, iterStep_eq_finMixture_rowPower P ν k]
    exact (row_distance_iff_contraction (rowPower P k) q hq0).mp hrows μ ν
  obtain ⟨π, hπ⟩ := CesaroPilot.exists_stationary P
  refine ⟨π, hπ, ?_, ?_⟩
  · intro ν hν
    exact MarkovBlockResearch.block_fixed_unique (step P) l1 q k hq1
      l1_nonneg eq_of_l1_zero hblock ν π hν hπ
  · intro μ n
    have h := MarkovBlockResearch.block_trajectory_bound (step P) l1 q k hq0
      hstep hblock μ π n
    change l1 (iterStep P n μ) (iterStep P n π) ≤ q ^ (n / k) * l1 μ π at h
    rw [(stationary_iff_iterStep P π).mp hπ n] at h
    calc
      _ ≤ q ^ (n / k) * l1 μ π := h
      _ ≤ q ^ (n / k) * 2 :=
        mul_le_mul_of_nonneg_left (l1_le_two μ π) (pow_nonneg hq0 _)
      _ = _ := mul_comm _ _

#print axioms signed_pairwise_bound
#print axioms row_distance_iff_contraction
#print axioms exists_unique_stationary_of_pairwise

end MarkovPairwiseResearch
