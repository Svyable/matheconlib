/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MarkovPairwiseDobrushin

/-!
# Finite coalescence and quantitative robustness

An independently written fork-only extension of the certified sharp
pairwise-contraction theorem. Different pairs of states may first overlap
at different horizons. Finiteness and nonexpansiveness synchronize them.
The results are classical finite-chain mathematics, not a priority claim.
-/

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.Markov
open MarkovFiniteResearch MarkovPairwiseResearch
open scoped BigOperators

namespace MarkovOverlapResearch

variable {S : Type*} [Fintype S]

/-- L1 distance is two minus twice the common probability mass. -/
theorem l1_eq_two_sub_overlap (μ ν : FinDist S) :
    l1 μ ν = 2 - 2 * ∑ a, min (μ.pmf a) (ν.pmf a) := by
  calc
    l1 μ ν = ∑ a, (μ.pmf a + ν.pmf a - 2 * min (μ.pmf a) (ν.pmf a)) := by
      unfold l1
      apply Finset.sum_congr rfl
      intro a _
      rcases le_total (μ.pmf a) (ν.pmf a) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
        ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        μ.sum_one, ν.sum_one]
      ring

/-- Strictly submaximal distance is exactly a common positive atom. -/
theorem l1_lt_two_iff_overlap (μ ν : FinDist S) :
    l1 μ ν < 2 ↔ ∃ a, 0 < μ.pmf a ∧ 0 < ν.pmf a := by
  classical
  rw [l1_eq_two_sub_overlap]
  constructor
  · intro h
    by_contra hn
    have hz (a : S) : min (μ.pmf a) (ν.pmf a) = 0 := by
      have h0 : 0 ≤ min (μ.pmf a) (ν.pmf a) := le_min (μ.nonneg a) (ν.nonneg a)
      by_contra hne
      have hp : 0 < min (μ.pmf a) (ν.pmf a) :=
        lt_of_le_of_ne h0 (Ne.symm hne)
      exact hn ⟨a, hp.trans_le (min_le_left _ _), hp.trans_le (min_le_right _ _)⟩
    have hs : (∑ a, min (μ.pmf a) (ν.pmf a)) = 0 := by simp only [hz, Finset.sum_const_zero]
    linarith
  · rintro ⟨a, ha, hb⟩
    have hp : 0 < min (μ.pmf a) (ν.pmf a) := lt_min ha hb
    have hs : min (μ.pmf a) (ν.pmf a) ≤ ∑ b, min (μ.pmf b) (ν.pmf b) :=
      Finset.single_le_sum (fun b _ => le_min (μ.nonneg b) (ν.nonneg b))
        (Finset.mem_univ a)
    linarith

/-- Once two rows overlap, their distance can never increase at later times. -/
theorem row_distance_antitone (P : S → FinDist S) (s t : S) :
    Antitone (fun n : ℕ => l1 (rowPower P n s) (rowPower P n t)) := by
  classical
  apply antitone_nat_of_succ_le
  intro n
  change l1 (iterStep P (n + 1) (FinDist.pure s))
      (iterStep P (n + 1) (FinDist.pure t)) ≤
      l1 (iterStep P n (FinDist.pure s)) (iterStep P n (FinDist.pure t))
  simp only [iterStep_succ, step_eq_finMixture]
  exact FinDist.sum_abs_finMixture_sub_le _ _ P

/-- A finite collection of strict bounds has a common strict factor. -/
private theorem finite_uniform_factor {T : Type*} [Fintype T] (d : T → ℝ)
    (hd : ∀ a, d a < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a, d a ≤ 2 * q := by
  classical
  have aux (F : Finset T) :
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a ∈ F, d a ≤ 2 * q := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, by norm_num, by simp⟩
    | @insert a F ha ih =>
      obtain ⟨q, hq0, hq1, hF⟩ := ih
      refine ⟨max q (d a / 2), hq0.trans (le_max_left _ _), ?_, ?_⟩
      · have hda : d a / 2 < 1 := by linarith [hd a]
        rcases le_total q (d a / 2) with h | h
        · rw [max_eq_right h]
          exact hda
        · rw [max_eq_left h]
          exact hq1
      · intro t ht
        rcases Finset.mem_insert.mp ht with hta | ht
        · rw [hta]
          have hm : d a / 2 ≤ max q (d a / 2) := le_max_right _ _
          linarith
        · have h := hF t ht
          have hm := le_max_left q (d a / 2)
          linarith
  obtain ⟨q, hq0, hq1, h⟩ := aux Finset.univ
  exact ⟨q, hq0, hq1, fun a => h a (Finset.mem_univ a)⟩

/-- Pair-dependent times and atoms are equivalent to one strictly
contracting block. No common horizon or common atom is assumed. -/
theorem eventual_overlap_iff_uniform_block (P : S → FinDist S) :
    (∀ s t, ∃ (n : ℕ) (a : S),
      0 < (rowPower P n s).pmf a ∧ 0 < (rowPower P n t).pmf a) ↔
    (∃ (k : ℕ) (q : ℝ), 0 < k ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ s t, l1 (rowPower P k s) (rowPower P k t) ≤ 2 * q) := by
  classical
  constructor
  · intro h
    have hn : ∀ a : S × S, ∃ n : ℕ,
        l1 (rowPower P n a.1) (rowPower P n a.2) < 2 := by
      intro a
      obtain ⟨n, j, hj₁, hj₂⟩ := h a.1 a.2
      exact ⟨n, (l1_lt_two_iff_overlap _ _).2 ⟨j, hj₁, hj₂⟩⟩
    choose N hN using hn
    let k : ℕ := 1 + ∑ a : S × S, N a
    have hk : 0 < k := by dsimp [k]; omega
    have hle (a : S × S) : N a ≤ k := by
      have hs : N a ≤ ∑ b : S × S, N b :=
        Finset.single_le_sum (fun b _ => Nat.zero_le (N b)) (Finset.mem_univ a)
      dsimp [k]
      omega
    let d : S × S → ℝ := fun a => l1 (rowPower P k a.1) (rowPower P k a.2)
    have hd (a : S × S) : d a < 2 :=
      lt_of_le_of_lt (row_distance_antitone P a.1 a.2 (hle a)) (hN a)
    obtain ⟨q, hq0, hq1, hq⟩ := finite_uniform_factor d hd
    exact ⟨k, q, hk, hq0, hq1, fun s t => hq (s, t)⟩
  · rintro ⟨k, q, hk, hq0, hq1, hq⟩ s t
    have hd : l1 (rowPower P k s) (rowPower P k t) < 2 := by
      linarith [hq s t]
    obtain ⟨a, ha, hb⟩ := (l1_lt_two_iff_overlap _ _).1 hd
    exact ⟨k, a, ha, hb⟩

/-- The pairwise reachability condition alone implies a unique equilibrium
and a global geometric rate, uniformly in the initial law. -/
theorem stationary_of_eventual_overlap [Nonempty S] (P : S → FinDist S)
    (h : ∀ s t, ∃ (n : ℕ) (a : S),
      0 < (rowPower P n s).pmf a ∧ 0 < (rowPower P n t).pmf a) :
    ∃ (k : ℕ) (q : ℝ) (π : FinDist S),
      0 < k ∧ 0 ≤ q ∧ q < 1 ∧ FinDist.finMixture π P = π ∧
      (∀ ν : FinDist S, FinDist.finMixture ν P = ν → ν = π) ∧
      ∀ (μ : FinDist S) (n : ℕ), l1 (iterStep P n μ) π ≤ 2 * q ^ (n / k) := by
  obtain ⟨k, q, hk, hq0, hq1, hrows⟩ := (eventual_overlap_iff_uniform_block P).1 h
  obtain ⟨π, hπ, huniq, hrate⟩ :=
    exists_unique_stationary_of_pairwise P k hk q hq0 hq1 hrows
  exact ⟨k, q, π, hk, hq0, hq1, hπ, huniq, hrate⟩

/-- Equilibrium sensitivity to transition-model error. Only the reference
kernel must contract. The numerator weights block-row error by the other
model's actual stationary law, rather than a worst-state maximum. -/
theorem stationary_perturbation_weighted (P Q : S → FinDist S)
    (k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrows : ∀ s t, l1 (rowPower P k s) (rowPower P k t) ≤ 2 * q)
    (π ρ : FinDist S) (hπ : FinDist.finMixture π P = π)
    (hρ : FinDist.finMixture ρ Q = ρ) :
    l1 π ρ ≤ (∑ s, ρ.pmf s * l1 (rowPower P k s) (rowPower Q k s)) / (1 - q) := by
  have hπk := (stationary_iff_iterStep P π).mp hπ k
  have hρk := (stationary_iff_iterStep Q ρ).mp hρ k
  have hc := (row_distance_iff_contraction (rowPower P k) q hq0).1 hrows π ρ
  rw [← iterStep_eq_finMixture_rowPower P π k,
    ← iterStep_eq_finMixture_rowPower P ρ k, hπk] at hc
  have he := FinDist.sum_abs_finMixture_sub_le_weighted ρ (rowPower P k) (rowPower Q k)
  change l1 (FinDist.finMixture ρ (rowPower P k))
    (FinDist.finMixture ρ (rowPower Q k)) ≤
      ∑ s, ρ.pmf s * l1 (rowPower P k s) (rowPower Q k s) at he
  rw [← iterStep_eq_finMixture_rowPower P ρ k,
    ← iterStep_eq_finMixture_rowPower Q ρ k, hρk] at he
  have ht := l1_triangle π (iterStep P k ρ) ρ
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  nlinarith

#print axioms l1_eq_two_sub_overlap
#print axioms l1_lt_two_iff_overlap
#print axioms row_distance_antitone
#print axioms eventual_overlap_iff_uniform_block
#print axioms stationary_of_eventual_overlap
#print axioms stationary_perturbation_weighted

end MarkovOverlapResearch
