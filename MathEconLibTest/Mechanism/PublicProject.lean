/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Mechanism.PublicProject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Public project funding comparison
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.MarginalOrders
open MathEconLib.Examples.PublicProject MathEconLib.Mechanism Finset

namespace MathEconLibTest.PublicProject

private noncomputable def r0 : OrderOf (Fin 2) := finCongr (Fintype.card_fin 2).symm
private noncomputable def r1 : OrderOf (Fin 2) := (Equiv.swap 0 1).trans r0

private theorem r0_ne_r1 : r0 ≠ r1 := by
  intro h
  have he := congrArg (fun r : OrderOf (Fin 2) => (r 0).val) h
  norm_num [r0, r1] at he

private theorem all_orders (r : OrderOf (Fin 2)) : r = r0 ∨ r = r1 := by
  have ha : (r 0).val < 2 := by simpa using (r 0).isLt
  have hb : (r 1).val < 2 := by simpa using (r 1).isLt
  have hn : (r 0).val ≠ (r 1).val := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (r.injective (Fin.ext h))
  by_cases h : (r 0).val = 0
  · have h1 : (r 1).val = 1 := by omega
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · apply Fin.ext
      simpa [r0] using h
    · apply Fin.ext
      simpa [r0] using h1
  · have h0 : (r 0).val = 1 := by omega
    have h1 : (r 1).val = 0 := by omega
    right
    apply Equiv.ext
    intro i
    fin_cases i
    · apply Fin.ext
      simpa [r1, r0] using h0
    · apply Fin.ext
      simpa [r1, r0] using h1

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def fair : FinDist (OrderOf (Fin 2)) :=
  FinDist.mixture half (FinDist.pure r0) (FinDist.pure r1)

private noncomputable instance : Nonempty (OrderOf (Fin 2)) := ⟨r0⟩

/-- The two equally likely arrival orders form the native uniform order law. -/
theorem fair_is_uniform : fair = FinDist.uniform := by
  classical
  have hall : (univ : Finset (OrderOf (Fin 2))) = {r0, r1} := by
    ext r
    simp [all_orders r]
  have hc : Fintype.card (OrderOf (Fin 2)) = 2 := by
    rw [← card_univ, hall]
    simp [r0_ne_r1]
  apply FinDist.ext
  intro r
  rw [FinDist.uniform_pmf, hc]
  rcases all_orders r with rfl | rfl
  · norm_num [fair, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf, r0_ne_r1, Ne.symm r0_ne_r1]
  · norm_num [fair, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf, r0_ne_r1, Ne.symm r0_ne_r1]

private theorem prior00 : prior (fun j => (r0 j).val) univ 0 = ∅ := by
  ext j
  fin_cases j <;> norm_num [prior, r0]

private theorem prior01 : prior (fun j => (r0 j).val) univ 1 = {0} := by
  ext j
  fin_cases j <;> norm_num [prior, r0]

private theorem prior10 : prior (fun j => (r1 j).val) univ 0 = {1} := by
  ext j
  fin_cases j <;> norm_num [prior, r1, r0]

private theorem prior11 : prior (fun j => (r1 j).val) univ 1 = ∅ := by
  ext j
  fin_cases j <;> norm_num [prior, r1, r0]

private theorem share0 (v : Finset (Fin 2) → ℝ) :
    fair.expect (fun r => pay v r 0) =
      (v {0} - v ∅ + v {0,1} - v {1}) / 2 := by
  simp [fair, half, FinDist.expect_mixture, FinDist.expect_pure, pay, prior00, prior10]
  ring

private theorem share1 (v : Finset (Fin 2) → ℝ) :
    fair.expect (fun r => pay v r 1) =
      (v {1} - v ∅ + v {0,1} - v {0}) / 2 := by
  simp [fair, half, FinDist.expect_mixture, FinDist.expect_pure, pay, prior01, prior11,
    Finset.pair_comm (1 : Fin 2) 0]
  ring


private def r : Fin 3 → ℝ := fun _ => 6

/-- A project worth six to each beneficiary and costing ten is efficient.
Pivot payments are four each, whereas uniform-order unanimity cost shares
are five each. The exact gross funding gap is two. -/
theorem funding_deficit :
    build 10 r = true ∧ (mechanism 10).payment 0 r = 4 ∧
    (mechanism 10).payment 1 r = 4 ∧
    10 - ((mechanism 10).payment 0 r + (mechanism 10).payment 1 r) = 2 ∧
    (∀ i, FinDist.uniform.expect (fun p => pay (unanimityCost 10) p i) = 5) := by
  have hb : build 10 r = true := by
    unfold build
    rw [total_build]
    norm_num [r]
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [payment_of_build 10 r hb, others_build]
    norm_num [r]
  · rw [payment_of_build 10 r hb, others_build]
    norm_num [r]
  · rw [funding_gap 10 r] <;> norm_num [r]
  · intro i
    rw [← fair_is_uniform]
    fin_cases i
    · change fair.expect (fun p => pay (unanimityCost 10) p 0) = 5
      rw [share0]
      have h0 : ({0} : Finset (Fin 2)) ≠ univ := by decide
      have h1 : ({1} : Finset (Fin 2)) ≠ univ := by decide
      have he : (∅ : Finset (Fin 2)) ≠ univ := by decide
      have hp : ({0,1} : Finset (Fin 2)) = univ := by decide
      rw [show unanimityCost 10 {0} = 0 by simp only [unanimityCost, ite_eq_right h0],
        show unanimityCost 10 {1} = 0 by simp only [unanimityCost, ite_eq_right h1],
        show unanimityCost 10 ∅ = 0 by simp only [unanimityCost, ite_eq_right he],
        show unanimityCost 10 {0,1} = 10 by rw [hp]; simp [unanimityCost]]
      norm_num
    · change fair.expect (fun p => pay (unanimityCost 10) p 1) = 5
      rw [share1]
      have h0 : ({0} : Finset (Fin 2)) ≠ univ := by decide
      have h1 : ({1} : Finset (Fin 2)) ≠ univ := by decide
      have he : (∅ : Finset (Fin 2)) ≠ univ := by decide
      have hp : ({0,1} : Finset (Fin 2)) = univ := by decide
      rw [show unanimityCost 10 {0} = 0 by simp only [unanimityCost, ite_eq_right h0],
        show unanimityCost 10 {1} = 0 by simp only [unanimityCost, ite_eq_right h1],
        show unanimityCost 10 ∅ = 0 by simp only [unanimityCost, ite_eq_right he],
        show unanimityCost 10 {0,1} = 10 by rw [hp]; simp [unanimityCost]]
      norm_num

end MathEconLibTest.PublicProject

#print axioms MathEconLib.Examples.PublicProject.efficient
#print axioms MathEconLib.Examples.PublicProject.removal_maximizes
#print axioms MathEconLib.Examples.PublicProject.truthful
#print axioms MathEconLib.Examples.PublicProject.payment_of_build
#print axioms MathEconLib.Examples.PublicProject.funding_gap
#print axioms MathEconLib.Examples.PublicProject.cost_shares_fund
#print axioms MathEconLibTest.PublicProject.fair_is_uniform
#print axioms MathEconLibTest.PublicProject.funding_deficit
