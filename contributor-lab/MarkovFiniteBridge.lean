/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.Markov
import MathEconLib.Probability.FinDist.MixtureStability
import Mathlib.Tactic
import MarkovBlockContraction
import Cesaro

/-!
Fork-only integration experiment. The build stages the unmodified, credited
MixtureStability leaf from #480 at ea753c5e and the already-certified Cesaro
proof from 0ca9bb52; see the dedicated workflow for exact pins.
No new probability carrier or adaptation of Econlib's Markov proofs.

The key hypothesis is a positive total lower envelope of a finite power.
One uniformly accessible state suffices; neither irreducibility nor
strictly positive rows are required.
-/

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.Markov
open scoped BigOperators

namespace MarkovFiniteResearch

variable {S : Type*} [Fintype S]

/-- Rows of a finite transition power, using the existing iteration API. -/
noncomputable def rowPower (P : S → FinDist S) (n : ℕ) (s : S) : FinDist S := by
  classical
  exact iterStep P n (FinDist.pure s)

theorem iterStep_eq_finMixture_rowPower (P : S → FinDist S)
    (μ : FinDist S) (n : ℕ) :
    iterStep P n μ = FinDist.finMixture μ (rowPower P n) := by
  classical
  induction n with
  | zero =>
    have hrow : rowPower P 0 = (fun s => FinDist.pure s) := by
      funext s
      change iterStep P 0 (FinDist.pure s) = FinDist.pure s
      exact iterStep_zero P _
    rw [iterStep_zero, hrow, FinDist.finMixture_pure_right]
  | succ n ih =>
    calc
      iterStep P (n + 1) μ = FinDist.finMixture (iterStep P n μ) P :=
        iterStep_succ P n μ
      _ = FinDist.finMixture (FinDist.finMixture μ (rowPower P n)) P :=
        congrArg (fun d => FinDist.finMixture d P) ih
      _ = FinDist.finMixture μ (fun s => FinDist.finMixture (rowPower P n s) P) :=
        FinDist.finMixture_assoc μ (rowPower P n) P
      _ = FinDist.finMixture μ (rowPower P (n + 1)) := by
        apply congrArg (fun R : S → FinDist S => FinDist.finMixture μ R)
        funext s
        exact (iterStep_succ P n (FinDist.pure s)).symm

/-- L1 mass discrepancy, twice the conventional finite total variation. -/
noncomputable def l1 (μ ν : FinDist S) : ℝ :=
  ∑ s, |μ.pmf s - ν.pmf s|

theorem l1_nonneg (μ ν : FinDist S) : 0 ≤ l1 μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem eq_of_l1_zero (μ ν : FinDist S) (h : l1 μ ν = 0) : μ = ν := by
  apply FinDist.ext
  intro s
  have hs : |μ.pmf s - ν.pmf s| ≤ l1 μ ν :=
    Finset.single_le_sum (fun t _ => abs_nonneg (μ.pmf t - ν.pmf t)) (Finset.mem_univ s)
  rw [h] at hs
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs (abs_nonneg _)))

theorem l1_le_two (μ ν : FinDist S) : l1 μ ν ≤ 2 := by
  calc
    l1 μ ν ≤ ∑ s, (μ.pmf s + ν.pmf s) := by
      unfold l1
      apply Finset.sum_le_sum
      intro s _
      apply abs_le.mpr
      constructor <;> linarith [μ.nonneg s, ν.nonneg s]
    _ = 2 := by rw [Finset.sum_add_distrib, μ.sum_one, ν.sum_one] <;> norm_num

theorem l1_triangle (μ ν ξ : FinDist S) : l1 μ ξ ≤ l1 μ ν + l1 ν ξ := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  calc
    |μ.pmf s - ξ.pmf s| = |(μ.pmf s - ν.pmf s) + (ν.pmf s - ξ.pmf s)| := by
      congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _

theorem block_floor_contract (P : S → FinDist S) (k : ℕ) (l : S → ℝ)
    (hfloor : ∀ s t, l t ≤ (rowPower P k s).pmf t) (μ ν : FinDist S) :
    l1 (iterStep P k μ) (iterStep P k ν) ≤ (1 - ∑ t, l t) * l1 μ ν := by
  rw [iterStep_eq_finMixture_rowPower P μ k, iterStep_eq_finMixture_rowPower P ν k]
  exact FinDist.sum_abs_finMixture_sub_le_of_lowerBound μ ν (rowPower P k) l hfloor

/-- The finite law normalization supplies the upper bound on envelope mass. -/
theorem floor_mass_le_one [Nonempty S] (P : S → FinDist S) (k : ℕ) (l : S → ℝ)
    (hfloor : ∀ s t, l t ≤ (rowPower P k s).pmf t) : (∑ t, l t) ≤ 1 := by
  let s : S := Classical.choice inferInstance
  calc
    (∑ t, l t) ≤ ∑ t, (rowPower P k s).pmf t :=
      Finset.sum_le_sum fun t _ => hfloor s t
    _ = 1 := (rowPower P k s).sum_one

/-- A positive common lower envelope at a fixed horizon gives existence,
uniqueness and a uniform all-horizon geometric estimate. -/
theorem exists_unique_stationary_of_block_floor [Nonempty S]
    (P : S → FinDist S) (k : ℕ) (_hk : 0 < k) (l : S → ℝ)
    (hfloor : ∀ s t, l t ≤ (rowPower P k s).pmf t) (hmass : 0 < ∑ t, l t) :
    ∃ π : FinDist S, FinDist.finMixture π P = π ∧
      (∀ ν : FinDist S, FinDist.finMixture ν P = ν → ν = π) ∧
      ∀ (μ : FinDist S) (n : ℕ),
        l1 (iterStep P n μ) π ≤ 2 * (1 - ∑ t, l t) ^ (n / k) := by
  let q : ℝ := 1 - ∑ t, l t
  have hq0 : 0 ≤ q := sub_nonneg.mpr (floor_mass_le_one P k l hfloor)
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hstep (μ ν : FinDist S) : l1 (step P μ) (step P ν) ≤ l1 μ ν :=
    FinDist.sum_abs_finMixture_sub_le μ ν P
  have hblock (μ ν : FinDist S) :
      l1 ((step P)^[k] μ) ((step P)^[k] ν) ≤ q * l1 μ ν :=
    block_floor_contract P k l hfloor μ ν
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
      l1 (iterStep P n μ) π ≤ q ^ (n / k) * l1 μ π := h
      _ ≤ q ^ (n / k) * 2 :=
        mul_le_mul_of_nonneg_left (l1_le_two μ π) (pow_nonneg hq0 _)
      _ = 2 * (1 - ∑ t, l t) ^ (n / k) := mul_comm _ _

/-- One uniformly accessible atom is sufficient; all other columns may have zeros. -/
theorem exists_unique_stationary_of_common_atom [Nonempty S]
    (P : S → FinDist S) (k : ℕ) (hk : 0 < k) (a : S) (ε : ℝ)
    (hε : 0 < ε) (ha : ∀ s, ε ≤ (rowPower P k s).pmf a) :
    ∃ π : FinDist S, FinDist.finMixture π P = π ∧
      (∀ ν : FinDist S, FinDist.finMixture ν P = ν → ν = π) ∧
      ∀ (μ : FinDist S) (n : ℕ), l1 (iterStep P n μ) π ≤ 2 * (1 - ε) ^ (n / k) := by
  classical
  let l : S → ℝ := fun t => if t = a then ε else 0
  have hm : (∑ t, l t) = ε := by simp [l]
  have hf (s t : S) : l t ≤ (rowPower P k s).pmf t := by
    by_cases ht : t = a
    · subst t
      simpa [l] using ha s
    · simpa [l, ht] using (rowPower P k s).nonneg t
  have hmass : 0 < ∑ t, l t := by rw [hm]; exact hε
  simpa only [hm] using exists_unique_stationary_of_block_floor P k hk l hf hmass

/-- A posteriori certificate: a computed law with small block residual is
provably close to a stationary law, with the same envelope mass. -/
theorem stationary_error_le_block_residual
    (P : S → FinDist S) (k : ℕ) (l : S → ℝ)
    (hfloor : ∀ s t, l t ≤ (rowPower P k s).pmf t) (hmass : 0 < ∑ t, l t)
    (μ π : FinDist S) (hπ : FinDist.finMixture π P = π) :
    l1 μ π ≤ l1 μ (iterStep P k μ) / (∑ t, l t) := by
  have hb := block_floor_contract P k l hfloor μ π
  rw [(stationary_iff_iterStep P π).mp hπ k] at hb
  have ht := l1_triangle μ (iterStep P k μ) π
  apply (le_div_iff₀ hmass).2
  nlinarith

#print axioms iterStep_eq_finMixture_rowPower
#print axioms exists_unique_stationary_of_block_floor
#print axioms exists_unique_stationary_of_common_atom
#print axioms stationary_error_le_block_residual

end MarkovFiniteResearch
