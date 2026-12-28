/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.KellyGrowth

/-!
# Logarithmic growth controls

A deterministic true outcome and fair reference odds have optimal growth
log 2, whereas using the reference allocation grows by zero. A zero
allocation on the true positive-mass outcome has infinite opportunity loss.
Zero allocation on a null outcome is harmless.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.Decision.Kelly
open scoped ENNReal

namespace MathEconLibTest.Decision.Kelly

/-- The deterministic true law is supported by the fair reference. -/
theorem support_pure_subset_uniform :
    (FinDist.pure true).support ⊆ (FinDist.uniform : FinDist Bool).support := by
  intro i hi
  rw [FinDist.support_pure, Finset.mem_singleton] at hi
  subst i
  rw [FinDist.mem_support, FinDist.uniform_pmf, Fintype.card_bool]
  norm_num

/-- A full true-law allocation achieves exactly log 2 above the fair reference. -/
theorem log_two_gain :
    growth (FinDist.pure true) FinDist.uniform (FinDist.pure true)
      support_pure_subset_uniform (Finset.Subset.refl _) -
    growth (FinDist.pure true) FinDist.uniform FinDist.uniform
      support_pure_subset_uniform support_pure_subset_uniform = Real.log 2 := by
  rw [growth_loss_eq]
  simp only [FinDist.klDivReal, Fintype.sum_bool, FinDist.pure_pmf, FinDist.uniform_pmf,
    Fintype.card_bool]
  norm_num

/-- The wrong singleton allocation destroys wealth with positive probability. -/
theorem ruin_not_free :
    growthLoss (FinDist.pure true) FinDist.uniform (FinDist.pure false)
      support_pure_subset_uniform = ⊤ := by
  rw [growthLoss_top_iff]
  exact ⟨true, by simp [FinDist.pure_pmf], by simp [FinDist.pure_pmf]⟩

/-- The correct singleton allocation has a null coordinate but no loss. -/
theorem null_coordinate_no_loss :
    growthLoss (FinDist.pure true) FinDist.uniform (FinDist.pure true)
      support_pure_subset_uniform = 0 := by
  rw [growthLoss_eq_klDiv, FinDist.klDiv_self]

end MathEconLibTest.Decision.Kelly
