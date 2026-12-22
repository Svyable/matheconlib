/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of the equality case of log-regret data processing:
positive, boundary (identity, constant, zero-mass), strict-loss, and falsifier
controls. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret
  MathEconLib.Probability.GarblingKernel

namespace MathEconLibTest.FinDistLogRegretEquality

/-- Positive control: the characterization in both directions, and its strict
form, under support. -/
theorem equality_iff_ratio (K : Bool → FinDist Bool) (μ ν : FinDist Bool)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    (logRegret (garble K μ) (garble K ν) = logRegret μ ν ↔ RatioPreserved K μ ν)
      ∧ (logRegret (garble K μ) (garble K ν) < logRegret μ ν
          ↔ ¬ RatioPreserved K μ ν) :=
  ⟨logRegret_garble_eq_iff K μ ν hsupp, logRegret_garble_lt_iff K μ ν hsupp⟩

/-- Robustness control: the ratio condition gives equality with no support
hypothesis at all. -/
theorem ratio_gives_equality_unconditionally (K : Bool → FinDist Bool)
    (μ ν : FinDist Bool) (h : RatioPreserved K μ ν) :
    logRegret (garble K μ) (garble K ν) = logRegret μ ν :=
  logRegret_garble_eq_of_ratio K μ ν h

/-- Boundary control (identity): the identity kernel satisfies the ratio
condition for every pair, including pairs violating support, and equality
follows from the characterization. -/
theorem identity_kernel_preserves (μ ν : FinDist Bool) :
    logRegret (garble FinDist.pure μ) (garble FinDist.pure ν) = logRegret μ ν :=
  logRegret_garble_eq_of_ratio _ μ ν (ratioPreserved_pure μ ν)

/-- Boundary control (constant): a constant kernel preserves log regret iff the
laws agree, so the uniform law against a point mass loses strictly. -/
theorem constant_kernel_strict (ν₀ : FinDist Bool) :
    logRegret (garble (fun _ => ν₀) (FinDist.pure true))
        (garble (fun _ => ν₀) (FinDist.uniform (α := Bool)))
      < logRegret (FinDist.pure true) (FinDist.uniform (α := Bool)) := by
  have hsupp : ∀ y, (FinDist.uniform (α := Bool)) y = 0 → (FinDist.pure true) y = 0 := by
    intro y hy
    simp at hy
  refine lt_of_le_of_ne (logRegret_garble_le _ _ _ hsupp) fun heq => ?_
  have hEq := (logRegret_garble_const_eq_iff ν₀ _ _ hsupp).mp heq
  have h := congrArg (fun d : FinDist Bool => d false) hEq
  simp at h

/-- Boundary control (zero mass, equal ratios): on `Fin 3` with
`μ = (½, ½, 0)` and `ν = (¼, ¼, ½)`, merging the two signals that share the
ratio `2` and keeping the `μ`-null signal apart preserves log regret. -/
theorem equal_ratios_merge_losslessly :
    ∃ μ ν : FinDist (Fin 3),
      logRegret (garble (fun i => FinDist.pure (decide (i = 2))) μ)
          (garble (fun i => FinDist.pure (decide (i = 2))) ν)
        = logRegret μ ν := by
  let μ : FinDist (Fin 3) := ⟨![1 / 2, 1 / 2, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num⟩
  let ν : FinDist (Fin 3) := ⟨![1 / 4, 1 / 4, 1 / 2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num⟩
  have hμ : ∀ i, μ i = (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) i := fun _ => rfl
  have hν : ∀ i, ν i = (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) i := fun _ => rfl
  refine ⟨μ, ν, logRegret_garble_eq_of_ratio _ μ ν ?_⟩
  intro y z hK
  fin_cases y <;> cases z <;>
    simp_all [garble_apply, Fin.sum_univ_three] <;> norm_num

/-- Falsifier control: the forward direction needs support. -/
theorem support_needed_for_forward :
    ∃ (K : Fin 4 → FinDist Unit) (μ ν : FinDist (Fin 4)),
      (¬ ∀ y, ν y = 0 → μ y = 0)
        ∧ logRegret (garble K μ) (garble K ν) = logRegret μ ν
        ∧ ¬ RatioPreserved K μ ν :=
  logRegret_garble_eq_iff_support_necessary

end MathEconLibTest.FinDistLogRegretEquality
