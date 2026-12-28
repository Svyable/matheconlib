/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.MarginalOrders
import Mathlib.Tactic.Ring

/-!
# Discovery value under random arrival orders

The finite coalition obtains a single discovery reward whenever at least one
of its members succeeds. On each state and arrival order precisely the first
successful member contributes the reward. Random-order marginal sharing
therefore prices the joint event of own success and failure of one's predecessors,
without any independence assumption among discoveries. Efficiency does not
require a convex game; stability of the allocation is not asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathEconLib.Examples.DiscoverySharing

open MathEconLib.Probability MarginalOrders Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

/-- Expected reward for at least one discovery by the coalition. -/
noncomputable def discoveryValue (μ : FinDist Ω) (success : I → Ω → Bool)
    (H : ℝ) (S : Finset I) : ℝ := by
  classical
  exact μ.expect (fun w => if ∃ j ∈ S, success j w = true then H else 0)

/-- The marginal reward in the realized state: own success before any
successful predecessor. -/
noncomputable def firstDiscovery (success : I → Ω → Bool) (H : ℝ)
    (r : OrderOf I) (i : I) (w : Ω) : ℝ := by
  classical
  exact if success i w = true ∧
    ¬ ∃ j ∈ prior (fun k => (r k).val) univ i, success j w = true then H else 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem discoveryValue_empty (μ : FinDist Ω) (success : I → Ω → Bool) (H : ℝ) :
    discoveryValue μ success H ∅ = 0 := by
  simp [discoveryValue, FinDist.expect_const]

/-- Exact marginal contribution of a lab at any arrival order is its expected
first-discovery reward under the joint success law. -/
theorem pay_eq_expect_firstDiscovery (μ : FinDist Ω) (success : I → Ω → Bool)
    (H : ℝ) (r : OrderOf I) (i : I) :
    pay (discoveryValue μ success H) r i =
      μ.expect (firstDiscovery success H r i) := by
  classical
  unfold pay
  let P := prior (fun k => (r k).val) univ i
  change discoveryValue μ success H (insert i P) - discoveryValue μ success H P = _
  unfold discoveryValue
  rw [← FinDist.expect_sub]
  congr 1
  funext w
  change (if ∃ j ∈ insert i P, success j w = true then H else 0) -
    (if ∃ j ∈ P, success j w = true then H else 0) =
      (if success i w = true ∧ ¬ ∃ j ∈ P, success j w = true then H else 0)
  have he : (∃ j ∈ insert i P, success j w = true) ↔
      success i w = true ∨ ∃ j ∈ P, success j w = true := by
    constructor
    · rintro ⟨j, hj, hsuccess⟩
      rcases mem_insert.mp hj with hji | hj
      · exact Or.inl (hji ▸ hsuccess)
      · exact Or.inr ⟨j, hj, hsuccess⟩
    · rintro (hi | ⟨j, hj, hsuccess⟩)
      · exact ⟨i, mem_insert_self _ _, hi⟩
      · exact ⟨j, mem_insert_of_mem hj, hsuccess⟩
  by_cases hP : ∃ j ∈ P, success j w = true
  · have hI := he.mpr (Or.inr hP)
    simp [hI, hP]
  · by_cases hi : success i w = true
    · have hI := he.mpr (Or.inl hi)
      simp [hI, hP, hi]
    · have hI : ¬ ∃ j ∈ insert i P, success j w = true :=
        fun hh => (he.mp hh).elim hi hP
      simp [hI, hP, hi]

/-- Averaging over any independent arrival-order lottery commutes with
averaging over the possibly correlated discovery outcomes. -/
theorem expected_pay_eq_firstDiscovery (μ : FinDist Ω) (d : FinDist (OrderOf I))
    (success : I → Ω → Bool) (H : ℝ) (i : I) :
    d.expect (fun r => pay (discoveryValue μ success H) r i) =
      μ.expect (fun w => d.expect (fun r => firstDiscovery success H r i w)) := by
  simp_rw [pay_eq_expect_firstDiscovery]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro r _
  ring

/-- Uniform random orders give the Shapley random-order allocation of
the discovery game, with each share equal to an expected first-discovery
reward. The game need not be supermodular. -/
theorem shapley_eq_firstDiscovery (μ : FinDist Ω) (success : I → Ω → Bool) (H : ℝ) (i : I) :
    letI : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
    (FinDist.uniform (α := OrderOf I)).expect
      (fun r => pay (discoveryValue μ success H) r i) =
      μ.expect (fun w => (FinDist.uniform (α := OrderOf I)).expect
        (fun r => firstDiscovery success H r i w)) := by
  let _ : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
  exact expected_pay_eq_firstDiscovery μ FinDist.uniform success H i

/-- Efficiency of the marginal lottery for a discovery game follows from
telescoping, without assuming supermodularity or a core allocation. -/
theorem expected_pay_efficient (μ : FinDist Ω) (d : FinDist (OrderOf I))
    (success : I → Ω → Bool) (H : ℝ) :
    (∑ i, d.expect (fun r => pay (discoveryValue μ success H) r i)) =
      discoveryValue μ success H univ := by
  have he : (∑ i, d.expect (fun r => pay (discoveryValue μ success H) r i)) =
      d.expect (fun r => ∑ i, pay (discoveryValue μ success H) r i) := by
    simp only [FinDist.expect_eq_sum, smul_sum]
    rw [sum_comm]
  rw [he]
  have ht (r : OrderOf I) :
      ∑ i, pay (discoveryValue μ success H) r i = discoveryValue μ success H univ := by
    simpa only [pay, discoveryValue_empty, sub_zero] using
      telescope (discoveryValue μ success H) (fun j => (r j).val)
        (Fin.val_injective.comp r.injective) univ
  simp only [ht, FinDist.expect_const]

/-- Nonnegative discovery rewards give nonnegative marginal shares under
every arrival-order lottery. -/
theorem expected_pay_nonneg (μ : FinDist Ω) (d : FinDist (OrderOf I))
    (success : I → Ω → Bool) {H : ℝ} (hH : 0 ≤ H) (i : I) :
    0 ≤ d.expect (fun r => pay (discoveryValue μ success H) r i) := by
  rw [expected_pay_eq_firstDiscovery]
  apply μ.expect_nonneg
  intro w
  apply d.expect_nonneg
  intro r
  unfold firstDiscovery
  split <;> simp [hH]

end MathEconLib.Examples.DiscoverySharing
