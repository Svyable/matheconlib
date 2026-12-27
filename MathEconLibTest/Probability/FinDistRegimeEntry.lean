/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.RegimeEntry
import Mathlib.Tactic.NormNum

/-!
# Risk resolved on leaving training

Training earns zero. The absorbing jobs pay two and six respectively.
The initial forecast is four with zero dispersion. Regime selection adds
four units of variance at the first transition and none thereafter.
-/

open MathEconLib.Probability FinDist Filter Topology

-- These are regression tests only.
set_option linter.privateModule false

namespace RegimeEntryTest

private noncomputable def jobs : Option Bool → FinDist (Option Bool)
  | none => mixture ⟨1 / 2, by constructor <;> norm_num⟩
      (FinDist.pure (some false)) (FinDist.pure (some true))
  | some i => FinDist.pure (some i)

private noncomputable def wage : Option Bool → ℝ
  | none => 0
  | some false => 2
  | some true => 6

private noncomputable def gain : Option Bool → ℝ
  | none => 4
  | some i => wage (some i)

private noncomputable def bias : Option Bool → ℝ
  | none => -4
  | some _ => 0

private noncomputable def second : Option Bool → ℝ
  | none => 20
  | some i => wage (some i) ^ 2

private theorem harmonic (i : Option Bool) : (jobs i).expect gain = gain i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, gain, wage]

private theorem equation (i : Option Bool) :
    wage i + ((jobs i).expect bias - bias i) = gain i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, gain, wage, bias]

private theorem harmonic₂ (i : Option Bool) : (jobs i).expect second = second i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, second, wage]

private theorem equation₂ (i : Option Bool) :
    gain i ^ 2 + ((jobs i).expect bias - bias i) = second i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, gain, wage, bias, second]

example (d : ℕ → FinDist (Option Bool)) (hd : ∀ n, finMixture (d n) jobs = d (n + 1))
    (start : d 0 = FinDist.pure none) :
    Tendsto (fun n : ℕ ↦ cumulativeRisk (d 0) jobs wage n / (n : ℝ) ^ 2 -
        ((∑ t ∈ Finset.range n, (d t).expect wage) / n) ^ 2) atTop (𝓝 4) ∧
    Tendsto (fun N ↦ ∑ t ∈ Finset.range N,
      (d t).expect fun i ↦ (jobs i).expect fun j ↦ (gain j - gain i) ^ 2)
      atTop (𝓝 4) := by
  have e : (d 0).expect (fun i ↦ second i - gain i ^ 2) = 4 := by
    norm_num [start, expect_pure, second, gain]
  have z : (d 0).expect (fun i ↦ (gain i - (d 0).expect gain) ^ 2) = 0 := by
    norm_num [start, expect_pure]
  constructor
  · simpa only [z, e, zero_add] using
      regime_average_variance harmonic equation harmonic₂ equation₂ d hd
  · simpa only [e] using regime_entry_limit harmonic harmonic₂ equation₂ d hd

example : (jobs none).expect (fun j ↦ (gain j - gain none) ^ 2) = 4 ∧
    ∀ i, (jobs (some i)).expect (fun j ↦ (gain j - gain (some i)) ^ 2) = 0 := by
  constructor
  · norm_num [jobs, expect_mixture, expect_pure, gain, wage]
  · intro i
    norm_num [jobs, expect_pure]

end RegimeEntryTest
