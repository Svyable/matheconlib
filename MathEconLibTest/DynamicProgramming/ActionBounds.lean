/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Two projects have the same downturn risk. Separate score bounds lose this fact. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- Half the time both projects enter the downturn (none). Otherwise the
-- next state records the project. Only project true pays one up front.
private noncomputable def projects : Model (Option Bool) Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ a := if a then 1 else 0
  row _ a := FinDist.mixture half (FinDist.pure none) (FinDist.pure (some a))

private noncomputable def cap : Option Bool → ℝ
  | none => 8
  | some _ => 4

private theorem project_score (v : Option Bool → ℝ) (s : Option Bool) (a : Bool) :
    score projects (1 / 2) v s a =
      (if a then 1 else 0) + (v none + v (some a)) / 4 := by
  simp [score, projects, FinDist.expect_mixture, FinDist.expect_pure, half]
  ring

-- Independent lower and upper evaluations give 1 against 3.
example (s : Option Bool) :
    score projects (1 / 2) 0 s true = 1 ∧ score projects (1 / 2) cap s false = 3 := by
  norm_num [project_score, cap]

private theorem discount_lt : (1 / 2 : ℝ≥0) < 1 := by norm_num

-- The common downturn cancels. At the worst corner the two projects tie.
private theorem worst_gap (s : Option Bool) :
    gap projects (1 / 2) (gapCorner projects 0 cap s true false) s true false = 0 := by
  rw [gap, project_score, project_score]
  norm_num [gapCorner, projects, cap, half, FinDist.mixture_pmf,
    FinDist.pure_pmf, ← FinDist.pmf_eq_coe]

example (s : Option Bool) :
    score projects (1 / 2) (valueFunction projects (1 / 2) discount_lt) s true =
      valueFunction projects (1 / 2) discount_lt s := by
  refine optimal_of_gapCorner projects (1 / 2) discount_lt (l := 0) (u := cap) ?_ ?_ s true
    (Finset.mem_univ _) ?_
  · intro i
    apply le_trans _ (score_le_bellman projects (1 / 2) 0 i (a := true) (Finset.mem_univ _))
    norm_num [project_score]
  · intro i
    obtain ⟨a, _, he⟩ := attained projects (1 / 2) cap i
    rw [he, project_score]
    cases i <;> cases a <;> norm_num [cap]
  · intro b _
    cases b
    · exact (worst_gap s).ge
    · exact sub_nonneg.mpr le_rfl
