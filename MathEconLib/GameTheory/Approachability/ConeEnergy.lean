/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import MathEconLib.GameTheory.Approachability.Cone
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Actual-stage energy for cone approachability

This is the quantitative follow-up suggested in MathEconLib #1869 by
Bo Cowgill. Instead of bounding every increment by one uniform radius,
retain the squared norms of the actual supplied stage gains.
The proof reuses the cone projection and averaging argument from #1705.
It does not change the timing or interpretation of gains.
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.GameTheory.Approachability

variable {E : Type*} [NormedAddCommGroup E]
  {K : Set E}

/-- Sum the actual one-stage squared norm charges, starting at round zero. -/
theorem cone_energy_bound (hz : 0 ∈ K)
    (S g : ℕ → E) (h0 : S 0 = 0)
    (step : ∀ n, (⨅ w : K, ‖S (n + 1) - w‖) ^ 2 ≤
      (⨅ w : K, ‖S n - w‖) ^ 2 + ‖g n‖ ^ 2)
    (T : ℕ) :
    (⨅ w : K, ‖S T - w‖) ^ 2 ≤ ∑ n ∈ Finset.range T, ‖g n‖ ^ 2 := by
  have : Nonempty K := ⟨⟨0, hz⟩⟩
  induction T with
  | zero =>
    have he : (⨅ w : K, ‖S 0 - w‖) = 0 := by
      refine le_antisymm ?_ (le_ciInf fun _ ↦ norm_nonneg _)
      have hl : (⨅ w : K, ‖S 0 - w‖) ≤ ‖S 0 - (0 : E)‖ :=
        ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨0, hz⟩ : K)
      simpa [h0] using hl
    simp [he]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (step n).trans (add_le_add_left ih _)

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual-stage energy bound for the average; the witness uses the old projection. -/
theorem cone_average_energy_bound (hc : Convex ℝ K) (hcl : IsClosed K) (hz : 0 ∈ K)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (S g : ℕ → E) (h0 : S 0 = 0)
    (step : ∀ n, (⨅ w : K, ‖S (n + 1) - w‖) ^ 2 ≤
      (⨅ w : K, ‖S n - w‖) ^ 2 + ‖g n‖ ^ 2)
    {T : ℕ} (hT : 0 < T) :
    ∃ v ∈ K, ‖(T : ℝ)⁻¹ • S T - v‖ ≤
      Real.sqrt (∑ n ∈ Finset.range T, ‖g n‖ ^ 2) / (T : ℝ) := by
  have : Nonempty K := ⟨⟨0, hz⟩⟩
  obtain ⟨u, hu, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hcl.isComplete hc (S T)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨_, hs (T : ℝ)⁻¹ (inv_nonneg.mpr ht.le) u hu, ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hp]
  have hb := Real.le_sqrt_of_sq_le (cone_energy_bound hz S g h0 step T)
  simpa only [div_eq_inv_mul] using
    mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)

end MathEconLib.GameTheory.Approachability
