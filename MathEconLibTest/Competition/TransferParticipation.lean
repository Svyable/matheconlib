/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Competition.TransferParticipation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Sharp multilateral loss obstruction despite positive gross surplus -/

@[expose] public noncomputable section

open MathEconLib.Competition.TransferParticipation

namespace MathEconLibTest.Competition.TransferParticipation

def source : Fin 2 → Fin 3 := fun e ↦ if e = 0 then 0 else 1

def target : Fin 2 → Fin 3 := fun e ↦ if e = 0 then 1 else 2

def gains : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 0 else -1

def cap : Fin 2 → ℝ := fun _ ↦ 4

def network : Matrix (Fin 3) (Fin 2) ℝ :=
  incidence source target (fun _ ↦ 1 / 2)

def flow : Fin 2 → ℝ := fun e ↦ if e = 0 then 22 / 7 else 12 / 7

def prices : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 7 else if i = 1 then 2 / 7 else 4 / 7

theorem gross_positive : ∑ i, gains i = 2 := by
  norm_num [gains, Fin.sum_univ_succ]

theorem exact_plan : Pays network gains cap (1 / 7) flow := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [flow, cap]
  · intro i
    fin_cases i <;>
      norm_num [network, incidence, source, target, flow, gains, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]

theorem exact_price : (∀ i, 0 ≤ prices i) ∧ (∑ i, prices i) = 1 ∧
    bill network gains cap prices = -(1 / 7) := by
  have he (e : Fin 2) : edgeCharge network prices e = 0 := by
    unfold network
    rw [edgeCharge_incidence]
    fin_cases e <;> norm_num [source, target, prices]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [prices]
  · norm_num [prices, Fin.sum_univ_succ]
  · simp only [bill, dotProduct, he, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num [gains, prices, Fin.sum_univ_succ]

/-- Despite positive aggregate gross surplus, at least one seventh must be added to every
agent's gross gain for participation feasibility. The actual routed plan attains it. -/
theorem exact_minimum :
    Pays network gains cap (1 / 7) flow ∧
      ∀ m x, Pays network gains cap m x → 1 / 7 ≤ m := by
  refine ⟨exact_plan, fun m x hx ↦ ?_⟩
  have hp := topup_lower_bound hx prices exact_price.1 (exact_price.2.1.le)
  rw [exact_price.2.2] at hp
  linarith

theorem no_payment_only : ¬ ∃ x, Pays network gains cap 0 x := by
  rintro ⟨x, hx⟩
  have := exact_minimum.2 0 x hx
  norm_num at this

end MathEconLibTest.Competition.TransferParticipation
