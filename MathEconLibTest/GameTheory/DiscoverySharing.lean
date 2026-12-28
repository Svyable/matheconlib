/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.GameTheory.DiscoverySharing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two labs: duplicate and independent research

Both labs have success probability one-half. With perfectly correlated
success, the discovery probability is one-half and both Shapley shares are
one-quarter. With independent successes, discovery probability rises to
three-quarters and each share is three-eighths.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.MarginalOrders
open MathEconLib.Examples.DiscoverySharing Finset

namespace MathEconLibTest.DiscoverySharing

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

private noncomputable def μ : FinDist (Fin 4) := FinDist.uniform
private def dup (_ : Fin 2) (w : Fin 4) : Bool := w < 2
private def ind (i : Fin 2) (w : Fin 4) : Bool :=
  if i = 0 then w < 2 else w = 0 ∨ w = 2
private noncomputable def vd := discoveryValue μ dup 1
private noncomputable def vi := discoveryValue μ ind 1

private theorem vd0 : vd {0} = 1 / 2 := by
  norm_num [vd, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, dup,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

private theorem vd1 : vd {1} = 1 / 2 := by
  norm_num [vd, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, dup,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

private theorem vd01 : vd {0,1} = 1 / 2 := by
  norm_num [vd, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, dup,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

private theorem vi0 : vi {0} = 1 / 2 := by
  norm_num [vi, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, ind,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

private theorem vi1 : vi {1} = 1 / 2 := by
  norm_num [vi, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, ind,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

private theorem vi01 : vi {0,1} = 3 / 4 := by
  norm_num [vi, discoveryValue, FinDist.expect, μ, FinDist.uniform_pmf, ind,
    Fin.sum_univ_succ, Fin.exists_fin_two, smul_eq_mul]

/-- Standalone success chances are identical, but complementary independent
research raises coalition discovery and both random-order allocations. -/
theorem duplicate_vs_independent :
    vd {0} = vi {0} ∧ vd {1} = vi {1} ∧
    vd {0,1} = 1 / 2 ∧ vi {0,1} = 3 / 4 ∧
    (∀ i, fair.expect (fun r => pay vd r i) = 1 / 4) ∧
    (∀ i, fair.expect (fun r => pay vi r i) = 3 / 8) := by
  refine ⟨vd0.trans vi0.symm, vd1.trans vi1.symm, vd01, vi01, ?_, ?_⟩
  · intro i
    fin_cases i
    · change fair.expect (fun r => pay vd r 0) = 1 / 4
      rw [share0, vd0, vd1, vd01, show vd ∅ = 0 from discoveryValue_empty μ dup 1]
      norm_num
    · change fair.expect (fun r => pay vd r 1) = 1 / 4
      rw [share1, vd0, vd1, vd01, show vd ∅ = 0 from discoveryValue_empty μ dup 1]
      norm_num
  · intro i
    fin_cases i
    · change fair.expect (fun r => pay vi r 0) = 3 / 8
      rw [share0, vi0, vi1, vi01, show vi ∅ = 0 from discoveryValue_empty μ ind 1]
      norm_num
    · change fair.expect (fun r => pay vi r 1) = 3 / 8
      rw [share1, vi0, vi1, vi01, show vi ∅ = 0 from discoveryValue_empty μ ind 1]
      norm_num

end MathEconLibTest.DiscoverySharing

#print axioms MathEconLib.Examples.DiscoverySharing.pay_eq_expect_firstDiscovery
#print axioms MathEconLib.Examples.DiscoverySharing.expected_pay_eq_firstDiscovery
#print axioms MathEconLib.Examples.DiscoverySharing.shapley_eq_firstDiscovery
#print axioms MathEconLib.Examples.DiscoverySharing.expected_pay_efficient
#print axioms MathEconLib.Examples.DiscoverySharing.expected_pay_nonneg
#print axioms MathEconLibTest.DiscoverySharing.fair_is_uniform
#print axioms MathEconLibTest.DiscoverySharing.duplicate_vs_independent
