/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ReportMomentFeasibility
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-! # Common report kernel regressions: incompatible individual moments and null reports -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Probability.FinDist BigOperators Matrix

namespace MathEconLibTest.Probability.ReportMomentFeasibility

/-- Fair prior and report law. -/
def fair : FinDist (Fin 2) := FinDist.uniform

/-- Two distinct state indicators. -/
def statistic (k s : Fin 2) : ℝ := if k = s then 1 else 0

/-- The same requested profile for each statistic: one on report zero,
zero on report one. -/
def target (r : Fin 2) (_ : Fin 2) : ℝ := if r = 0 then 1 else 0

/-- Individually each statistic's full conditional target is feasible, preserving
both marginal laws. The implementing kernels for the two statistic choices differ. -/
theorem individual_feasible (k : Fin 2) :
    ∃ j : FinDist (Fin 2 × Fin 2),
      ImplementsMoments fair fair (fun _ : Unit ↦ statistic k) (fun r _ ↦ target r k) j := by
  apply (exists_implementation_iff_rows _ _ _ _).2
  let x : Fin 2 × Fin 2 → ℝ := fun z ↦ if (z.1 = k ↔ z.2 = 0) then 1/2 else 0
  refine ⟨x, fun z ↦ ?_, ?_⟩
  · dsimp [x]
    split_ifs <;> norm_num
  · funext a
    rcases a with a | a
    · fin_cases k <;> fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, fair, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases a with a | ⟨a, u⟩
    · fin_cases k <;> fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, fair, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, fair, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two, statistic, target]

/-- A single kernel cannot make two disjoint state indicators each have mean one
on the same positive-mass report. -/
theorem jointly_impossible :
    ¬ ∃ j : FinDist (Fin 2 × Fin 2), ImplementsMoments fair fair statistic target j := by
  rintro ⟨j, _, _, hm⟩
  have hp : 0 < fair.pmf 0 := by norm_num [fair, FinDist.uniform_pmf]
  have h0 := hm 0 hp 0
  have h1 := hm 0 hp 1
  let c := j.conditionalOnOrSelf {z | z.2 = 0}
  change c.expect (fun z ↦ statistic 0 z.1) = 1 at h0
  change c.expect (fun z ↦ statistic 1 z.1) = 1 at h1
  have he : (fun z : Fin 2 × Fin 2 ↦ statistic 0 z.1) +
      (fun z : Fin 2 × Fin 2 ↦ statistic 1 z.1) = fun _ ↦ (1 : ℝ) := by
    funext z
    rcases z with ⟨s,r⟩
    fin_cases s <;> norm_num [statistic, Pi.add_apply]
  have hh := c.expect_add (fun z ↦ statistic 0 z.1) (fun z ↦ statistic 1 z.1)
  rw [he, c.expect_const, h0, h1] at hh
  norm_num at hh

/-- A strict separating price exists for the impossible common specification. -/
theorem obstruction_exists :
    ∃ q : Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ,
      (∀ z, 0 ≤ ((reportMomentMatrix statistic).transpose.mulVec q) z) ∧
      dotProduct (reportMomentTarget fair fair target) q < 0 :=
  (not_implements_iff_obstruction fair fair statistic target).1 jointly_impossible

/-- A concrete certificate: one unit for report zero and minus one for each
of its two requested indicator moments. The column bill is nonnegative
but the prescribed target bill is minus one half. -/
theorem explicit_obstruction :
    ∃ q : Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ,
      (∀ z, 0 ≤ ((reportMomentMatrix statistic).transpose.mulVec q) z) ∧
      dotProduct (reportMomentTarget fair fair target) q = -(1/2) := by
  let q : Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun r ↦ if r = 0 then 1 else 0)
      (fun z ↦ if z.1 = 0 then -1 else 0))
  refine ⟨q, ?_, ?_⟩
  · rintro ⟨s,r⟩
    fin_cases s <;> fin_cases r <;>
      norm_num [q, reportMomentMatrix, statistic, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  · norm_num [q, reportMomentTarget, target, fair, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Report one has zero mass. -/
def onlyZero : FinDist (Fin 2) := FinDist.pure 0

/-- A fictitious target of 999 on a null event must not obstruct implementation. -/
theorem null_target_ignored :
    ∃ j : FinDist (Fin 2 × Fin 2), ImplementsMoments fair onlyZero
      (fun _ : Unit ↦ statistic 0) (fun r _ ↦ if r = 0 then 1/2 else 999) j := by
  apply (exists_implementation_iff_rows _ _ _ _).2
  let x : Fin 2 × Fin 2 → ℝ := fun z ↦ if z.2 = 0 then 1/2 else 0
  refine ⟨x, fun z ↦ ?_, ?_⟩
  · dsimp [x]
    split_ifs <;> norm_num
  · funext a
    rcases a with a | a
    · fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, fair, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases a with a | ⟨a,u⟩
    · fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, onlyZero, FinDist.pure_pmf,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    · fin_cases a <;>
        norm_num [x, reportMomentMatrix, reportMomentTarget, onlyZero, FinDist.pure_pmf,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, statistic]

end MathEconLibTest.Probability.ReportMomentFeasibility

