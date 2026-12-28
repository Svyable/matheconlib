/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.Groves
public import MathEconLibExamples.GameTheory.MarginalOrders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Public project: cooperative cost attribution versus Clarke externalities

A fixed-cost public project has two beneficiaries and a provider (index 2)
whose valuation is the negative construction cost. The provider's report is
ignored. The removal comparison for each beneficiary retains that cost.
Unanimity cost attribution divides the project cost in expectation; Clarke
externality charges need not recover that cost. The latter statement concerns
gross beneficiary charges, not the library's transfer-only no-deficit concept.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PublicProject
open MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Examples.MarginalOrders MathEconLib.Probability Finset

/-- Project cost borne by a distinguished provider, with private beneficiary values. -/
def environment (C : ℝ) : QuasilinearEnvironment (Fin 3) (fun _ => ℝ) Bool :=
  .ofPrivate fun i t build => if build then (if i = 2 then -C else t) else 0

/-- Efficient project selection, with construction at a tie. -/
def build (C : ℝ) (r : Fin 3 → ℝ) : Bool :=
  decide (0 ≤ (environment C).totalValue r true)

/-- Each removal market chooses whether to construct using the remaining welfare. -/
def without (C : ℝ) (i : Fin 3) (r : Fin 3 → ℝ) : Bool :=
  decide (0 ≤ (environment C).welfareExcl i r true)

/-- Native Clarke pivot mechanism with explicit resource cost. -/
def mechanism (C : ℝ) : DirectMechanism (Fin 3) (fun _ => ℝ) Bool :=
  clarkePivot (environment C) (build C) (without C)

theorem total_build (C : ℝ) (r : Fin 3 → ℝ) :
    (environment C).totalValue r true = r 0 + r 1 - C := by
  simp [environment, QuasilinearEnvironment.totalValue, Fin.sum_univ_succ]
  ring

theorem total_cancel (C : ℝ) (r : Fin 3 → ℝ) :
    (environment C).totalValue r false = 0 := by
  simp [environment, QuasilinearEnvironment.totalValue]

theorem others_cancel (C : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    (environment C).welfareExcl i r false = 0 := by
  have h := (environment C).value_add_welfareExcl i r false
  rw [total_cancel] at h
  change 0 + _ = 0 at h
  simpa using h

theorem others_build (C : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    (environment C).welfareExcl i r true =
      if i = 0 then r 1 - C else if i = 1 then r 0 - C else r 0 + r 1 := by
  have h := (environment C).value_add_welfareExcl i r true
  rw [total_build] at h
  change (if i = 2 then -C else r i) + _ = _ at h
  fin_cases i <;> norm_num at h ⊢ <;> linarith

/-- Actual allocation maximizes welfare net of construction cost. -/
theorem efficient (C : ℝ) :
    DirectMechanism.IsTotalValueMaximizingOn (environment C) (mechanism C) Set.univ := by
  rw [DirectMechanism.isTotalValueMaximizingOn_iff]
  intro r
  refine ⟨Set.mem_univ _, ?_⟩
  intro o _
  change (environment C).totalValue r o ≤ (environment C).totalValue r (build C r)
  by_cases h : 0 ≤ (environment C).totalValue r true
  · simp only [build, h, decide_true]
    cases o
    · rw [total_cancel]
      exact h
    · exact le_rfl
  · simp only [build, h, decide_false]
    cases o
    · exact le_rfl
    · rw [total_cancel]
      exact le_of_not_ge h

theorem removal_maximizes (C : ℝ) (i : Fin 3) (r : Fin 3 → ℝ) :
    without C i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      ((environment C).welfareExcl i r)) Set.univ := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro o _
  change (environment C).welfareExcl i r o ≤
    (environment C).welfareExcl i r (without C i r)
  by_cases h : 0 ≤ (environment C).welfareExcl i r true
  · simp only [without, h, decide_true]
    cases o
    · rw [others_cancel]
      exact h
    · exact le_rfl
  · simp only [without, h, decide_false]
    cases o
    · exact le_rfl
    · rw [others_cancel]
      exact le_of_not_ge h

/-- Truthfulness comes from the existing Groves theorem, not cost sharing. -/
theorem truthful (C : ℝ) :
    DirectMechanism.IsDSIC (environment C) (mechanism C) :=
  isDSIC_clarkePivot (environment C) (build C) (without C) Set.univ
    (fun _ => Set.univ) (QuasilinearEnvironment.isPrivateValues_ofPrivate _)
    (efficient C) (removal_maximizes C)

/-- At an efficient build the pivot payment is the negative part of others' build welfare. -/
theorem payment_of_build (C : ℝ) (r : Fin 3 → ℝ) (hb : build C r = true)
    (i : Fin 3) :
    (mechanism C).payment i r = max 0 (-(environment C).welfareExcl i r true) := by
  rw [mechanism, payment_clarkePivot, hb]
  by_cases h : 0 ≤ (environment C).welfareExcl i r true
  · simp only [without, h, decide_true, sub_self, max_eq_left (neg_nonpos.mpr h)]
  · simp only [without, h, decide_false, others_cancel, zero_sub]
    exact (max_eq_right (by linarith)).symm

/-- If neither beneficiary alone can fund the project, their total Clarke
charges fall short by exactly the project's surplus. -/
theorem funding_gap (C : ℝ) (r : Fin 3 → ℝ)
    (h0 : r 0 ≤ C) (h1 : r 1 ≤ C) (hbuild : C ≤ r 0 + r 1) :
    C - ((mechanism C).payment 0 r + (mechanism C).payment 1 r) =
      r 0 + r 1 - C := by
  have hb : build C r = true := by
    simp only [build, total_build, sub_nonneg.mpr hbuild, decide_true]
  rw [payment_of_build C r hb, payment_of_build C r hb, others_build, others_build]
  norm_num
  rw [max_eq_right (by linarith : 0 ≤ C - r 1),
    max_eq_right (by linarith : 0 ≤ C - r 0)]
  ring

/-- Cost game of the two required contributors. The cost is incurred once
both have joined; its marginal contribution is the pivotal arrival cost. -/
def unanimityCost (C : ℝ) (S : Finset (Fin 2)) : ℝ :=
  if S = univ then C else 0

/-- Every arrival order allocates the entire construction cost once.
Averaging any order law preserves this exact funding total. -/
theorem cost_shares_fund (C : ℝ) (d : FinDist (OrderOf (Fin 2))) :
    (∑ i, d.expect fun r => pay (unanimityCost C) r i) = C := by
  have ht (r : OrderOf (Fin 2)) : ∑ i, pay (unanimityCost C) r i = C := by
    have h := telescope (unanimityCost C) (fun i => (r i).val)
      (Fin.val_injective.comp r.injective) univ
    have hne : (∅ : Finset (Fin 2)) ≠ univ := by decide
    have hu : unanimityCost C univ = C := by
      simp only [unanimityCost, ite_eq_left rfl]
    have he : unanimityCost C ∅ = 0 := by
      simp only [unanimityCost, ite_eq_right hne]
    rw [hu, he, sub_zero] at h
    exact h
  have he : (∑ i, d.expect fun r => pay (unanimityCost C) r i) =
      d.expect (fun r => ∑ i, pay (unanimityCost C) r i) := by
    simp only [FinDist.expect_eq_sum, smul_sum]
    rw [sum_comm]
  rw [he]
  simp only [ht, FinDist.expect_const]

end MathEconLib.Examples.PublicProject
