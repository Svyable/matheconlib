/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.DynamicProgramming.AddressSurvey
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Uniform address-survey regression controls -/

public section

open MathEconLib.DynamicProgramming.AdaptiveObservation
open MathEconLibExamples.AddressSurvey

namespace AddressSurveyTest

/-- At fee 1/8, fixed acquisition gains 1/8 beyond baseline 1/2. -/
theorem fixed_eighth : IsGreatest (fixedResults (1/8)) (1/8) := by
  have h := fixed_best (1/8) (by norm_num)
  norm_num [max_def] at h
  exact h

/-- The two-test contingent survey attains absolute net payoff 3/4. -/
theorem adaptive_eighth :
    (3/4 : ℝ) ∈ payoffs stop menu (fee (1/8)) response next 2 empty := by
  have h := adaptive_attains (1/8)
  norm_num at h
  exact h

/-- Every fixed two-query budget plan earns strictly less at this fee. -/
theorem eighth_strict :
    ∀ g ∈ fixedResults (1/8), (1/2 : ℝ) + g < 3/4 := by
  intro g hg
  have h := fixed_eighth.2 hg
  linarith

/-- At the one-step price boundary, immediate action and a specialist tie. -/
theorem quarter_stop :
    IsGreatest (payoffs stop menu (fee (1/4)) response next 1 empty) (stop empty) :=
  (one_query_stop_iff (1/4)).mpr (by norm_num)

/-- Above the fixed price cutoff the best fixed gain is zero. -/
theorem expensive_fixed : IsGreatest (fixedResults (1/3)) 0 := by
  have h := fixed_best (1/3) (by norm_num)
  norm_num [max_def] at h
  exact h

end AddressSurveyTest
