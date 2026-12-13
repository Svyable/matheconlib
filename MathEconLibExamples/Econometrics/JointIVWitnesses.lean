/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.JointIV
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-form joint sensitivity bounds and their extremal populations

The table has enough slack to move all defiers between a unit gain and a unit loss,
and to place the entire direct effect on compliers. In this region the two notions
of a direct-effect cap give exactly the same interval.

The twelve rows below consist of two always-takers, two never-takers, two defiers
and six compliers. Each row is a response type, shared across instrument arms.
The parameter t is the defier mass with a positive treatment gain, and j is the
mass with a positive direct effect. The remaining defiers have a negative gain and
the remaining affected units have a negative direct effect. Pair the baseline
successes among unaffected compliers using the smaller of their two margins.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.JointIV

noncomputable section

/-- Sufficient observable inequalities for the twelve-row construction. They
describe a region of sharpness, not a necessary condition for compatibility. -/
structure Slack (T : Table) (F δ : ℝ) : Prop where
  first : 0 < T.s
  defiers : 0 ≤ F
  direct : 0 ≤ δ
  alwaysOne : F ≤ T.a
  alwaysZero : F ≤ T.p - T.a
  neverOne : F ≤ T.b
  neverZero : F ≤ 1 - T.p - T.s - T.b
  treated : δ ≤ T.v
  treatedRoom : T.v + δ ≤ T.s
  untreated : 0 ≤ T.w
  untreatedRoom : T.w + δ ≤ T.s

/-- Rows are (D₀, D₁, Y₀₀, Y₀₁, Y₁₀, Y₁₁). Only the last two violate exclusion. -/
def rows : Fin 12 → Response :=
  ![⟨true, true, false, false, true, true⟩,
    ⟨true, true, false, false, false, false⟩,
    ⟨false, false, true, true, false, false⟩,
    ⟨false, false, false, false, false, false⟩,
    ⟨true, false, false, false, true, true⟩,
    ⟨true, false, true, true, false, false⟩,
    ⟨false, true, true, true, true, true⟩,
    ⟨false, true, false, false, true, true⟩,
    ⟨false, true, true, true, false, false⟩,
    ⟨false, true, false, false, false, false⟩,
    ⟨false, true, false, false, false, true⟩,
    ⟨false, true, false, false, true, false⟩]

variable {T : Table} {F δ t j : ℝ}

/-- Explicit row masses with overlap chosen to match both complier success margins. -/
def masses (T : Table) (F δ t j : ℝ) : Fin 12 → ℝ :=
  let x := min (T.v + t - j) (T.w + F - t)
  ![T.a - t, T.p - F - T.a + t, T.b - F + t, 1 - T.p - T.s - T.b - t,
    t, F - t, x, T.v + t - j - x, T.w + F - t - x, T.s - T.v - T.w - δ + j + x,
    j, δ - j]

/-- The masses are nonnegative and sum to one, including at zero caps. -/
def weights (h : Slack T F δ) (ht : t ∈ Set.Icc 0 F) (hj : j ∈ Set.Icc 0 δ) : FinDist (Fin 12) :=
  ⟨masses T F δ t j, by
    rcases h with ⟨_, _, _, ha, ha', hb, hb', hv, hv', hw, hw'⟩
    obtain ⟨ht0, htF⟩ := ht
    obtain ⟨hj0, hjδ⟩ := hj
    intro i
    fin_cases i
    · exact sub_nonneg.mpr (htF.trans ha)
    · change 0 ≤ T.p - F - T.a + t
      linarith
    · change 0 ≤ T.b - F + t
      linarith
    · change 0 ≤ 1 - T.p - T.s - T.b - t
      linarith
    · exact ht0
    · exact sub_nonneg.mpr htF
    · exact le_min (show 0 ≤ T.v + t - j by linarith) (show 0 ≤ T.w + F - t by linarith)
    · exact sub_nonneg.mpr (min_le_left (T.v + t - j) (T.w + F - t))
    · exact sub_nonneg.mpr (min_le_right (T.v + t - j) (T.w + F - t))
    · change 0 ≤ T.s - T.v - T.w - δ + j + min (T.v + t - j) (T.w + F - t)
      rw [min_def]
      split <;> linarith
    · exact hj0
    · exact sub_nonneg.mpr hjδ
  , by
    simp [masses, Fin.sum_univ_succ]
    ring⟩

/-- Population on the full type space, obtained by mixing the twelve rows. -/
def population (h : Slack T F δ) (ht : t ∈ Set.Icc 0 F) (hj : j ∈ Set.Icc 0 δ) :
    FinDist Response :=
  FinDist.finMixture (weights h ht hj) (fun i ↦ FinDist.pure (rows i))

private theorem population_expect (h : Slack T F δ) (ht : t ∈ Set.Icc 0 F)
    (hj : j ∈ Set.Icc 0 δ) (f : Response → ℝ) :
    (population h ht hj).expect f =
      ∑ i, masses T F δ t j i * f (rows i) := by
  rw [population, FinDist.expect_finMixture]
  simp only [FinDist.expect_pure]
  rfl

/-- All six observable coordinates and both caps are checked on one population. -/
theorem population_fits (h : Slack T F δ) (ht : t ∈ Set.Icc 0 F)
    (hj : j ∈ Set.Icc 0 δ) (k : Cap) : Fits T F δ k (population h ht hj) := by
  unfold Fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_8 =>
    cases k with
    | share => simp [population_expect, Fin.sum_univ_succ, rows, masses, affected, bit]
    | mean =>
      apply abs_le.mpr
      constructor <;>
        simp [population_expect, Fin.sum_univ_succ, rows, masses, direct, bit] <;>
        linarith [hj.1, hj.2]
  all_goals
    rw [population_expect]
    simp [Fin.sum_univ_succ, rows, masses, t0, t1, u0, u1, defier, bit]
  all_goals ring_nf

/-- Both the size of the complier group and its total gain vary with the defier cap. -/
theorem population_ratio (h : Slack T F δ) (ht : t ∈ Set.Icc 0 F)
    (hj : j ∈ Set.Icc 0 δ) :
    (population h ht hj).expect gain / (population h ht hj).expect complier =
      (T.v - T.w + 2 * t - F + δ - 2 * j) / (T.s + F) := by
  congr 1 <;> rw [population_expect] <;>
    simp [Fin.sum_univ_succ, rows, masses, gain, complier, bit] <;> ring

/-- Explicit lower-endpoint population. All defiers lose, all direct effects are positive. -/
def lowerLaw (h : Slack T F δ) : FinDist Response :=
  population h (t := 0) ⟨le_rfl, h.defiers⟩ (j := δ) ⟨h.direct, le_rfl⟩

/-- Explicit upper-endpoint population. All defiers gain, all direct effects are negative. -/
def upperLaw (h : Slack T F δ) : FinDist Response :=
  population h (t := F) ⟨h.defiers, le_rfl⟩ (j := 0) ⟨le_rfl, h.direct⟩

/-- Joint sharpness under either version of the direct-effect restriction. -/
theorem closed_form (h : Slack T F δ) (k : Cap) :
    identified T F δ k = Set.Icc (lo T F δ) (hi T F δ) := by
  refine sharp_of_witnesses (l := lowerLaw h) (u := upperLaw h) h.first
    (population_fits h _ _ k) (population_fits h _ _ k) ?_ ?_
  · rw [lowerLaw, population_ratio, lo]
    ring
  · rw [upperLaw, population_ratio, hi]
    ring

end

end MathEconLib.Examples.Econometrics.JointIV
