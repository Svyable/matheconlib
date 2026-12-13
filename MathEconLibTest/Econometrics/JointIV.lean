/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.JointIVWitnesses
import Mathlib.Tactic.NormNum

/-!
# Joint IV sensitivity regressions

The same table is tested with neither violation, each separately, and both together.
A second compatible table has the same first stage and reduced form, but zero untreated
successes at baseline. It excludes the negative endpoint attained by the first table.
-/

open MathEconLib.Examples.Econometrics.JointIV

namespace MathEconLibTest.Econometrics.JointIV

noncomputable section

/-- A table with room for both violations to bind. -/
@[expose] public def sample : Table := ⟨1/4, 1/2, 1/8, 1/4, 1/8, 1/8⟩

private theorem caps : Slack sample (1/8) (1/8) := by
  constructor <;> norm_num [sample]

example (k : Cap) : identified sample 0 0 k = {1/4} := by
  rw [closed_form (by constructor <;> norm_num [sample])]
  norm_num [lo, hi, sample]

example (k : Cap) : identified sample (1/8) 0 k = Set.Icc 0 (2/5) := by
  rw [closed_form (by constructor <;> norm_num [sample])]
  norm_num [lo, hi, sample]

example (k : Cap) : identified sample 0 (1/8) k = Set.Icc 0 (1/2) := by
  rw [closed_form (by constructor <;> norm_num [sample])]
  norm_num [lo, hi, sample]

/-- Adding the two separate deviations from 1/4 would give [-1/4, 13/20].
Both spurious endpoints lie strictly outside the joint interval. -/
public theorem nonadditive (k : Cap) :
    identified sample (1/8) (1/8) k = Set.Icc (-1/5) (3/5) ∧
    (-1/4 : ℝ) ∉ identified sample (1/8) (1/8) k ∧
    (13/20 : ℝ) ∉ identified sample (1/8) (1/8) k := by
  rw [closed_form caps]
  norm_num [sample, lo, hi, Set.mem_Icc]

example (k : Cap) :
    Fits sample (1/8) (1/8) k (lowerLaw caps) ∧ Fits sample (1/8) (1/8) k (upperLaw caps) ∧
    (lowerLaw caps).expect gain / (lowerLaw caps).expect complier = -1/5 ∧
    (upperLaw caps).expect gain / (upperLaw caps).expect complier = 3/5 := by
  refine ⟨population_fits caps _ _ k, population_fits caps _ _ k, ?_, ?_⟩
  · rw [lowerLaw, population_ratio]
    norm_num [sample]
  · rw [upperLaw, population_ratio]
    norm_num [sample]

private def boundary : Table := ⟨1/4, 1/2, 0, 1/8, 0, 0⟩

example (k : Cap) :
    sample.s = boundary.s ∧ sample.v - sample.w = boundary.v - boundary.w ∧
    (identified boundary (1/8) (1/8) k).Nonempty ∧
    (-1/5 : ℝ) ∈ identified sample (1/8) (1/8) k ∧
    (-1/5 : ℝ) ∉ identified boundary (1/8) (1/8) k := by
  refine ⟨rfl, by norm_num [sample, boundary], ?_, ?_, ?_⟩
  · have h : Slack boundary 0 0 := by constructor <;> norm_num [boundary]
    have hz : Fits boundary 0 0 k (lowerLaw h) := population_fits h _ _ k
    have hf : Fits boundary (1/8) (1/8) k (lowerLaw h) := by
      obtain ⟨a, b, c, d, e, f, g, hk⟩ := hz
      refine ⟨a, b, c, d, e, f, g.trans (by norm_num), ?_⟩
      cases k <;> exact le_trans hk (by norm_num)
    exact ⟨_, lowerLaw h, hf, complier_pos h.first hf, rfl⟩
  · rw [closed_form caps]
    norm_num [sample, lo, hi, Set.mem_Icc]
  · intro hin
    have he := nonneg_of_no_untreated_success (by norm_num [boundary]) hin
    norm_num [Set.mem_Ici] at he

end

end MathEconLibTest.Econometrics.JointIV
