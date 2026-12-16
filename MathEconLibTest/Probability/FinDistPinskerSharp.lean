/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked controls for Pinsker sharpness: positive (the quantitative quartic bound at a
concrete `ε`), falsifier (no constant or radius beats `2`), and boundary (`ε = 0` exact
recovery, ratio pinched to `2` from both sides). -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret

namespace MathEconLibTest.FinDistPinskerSharp

/-- Positive control: at `ε = 1 / 4`, `TV = 1 / 4` exactly and log regret is at most
`2 / 16 + 16 / 3 / 256 = 7 / 48`, while Pinsker gives the matching lower bound `1 / 8`. -/
theorem bern_quarter_pinched :
    tv (bernLaw (1 / 4) (by norm_num) (by norm_num)) (bernLaw 0 le_rfl (by norm_num)) = 1 / 4
      ∧ (1 : ℝ) / 8 ≤ logRegret (bernLaw (1 / 4) (by norm_num) (by norm_num))
          (bernLaw 0 le_rfl (by norm_num))
      ∧ logRegret (bernLaw (1 / 4) (by norm_num) (by norm_num))
          (bernLaw 0 le_rfl (by norm_num)) ≤ 7 / 48 := by
  refine ⟨tv_bernLaw_fair _ _ _, ?_, ?_⟩
  · have h := two_mul_tv_sq_le_logRegret
      (bernLaw (1 / 4) (by norm_num) (by norm_num)) (bernLaw 0 le_rfl (by norm_num))
      (by intro a ha; simp at ha)
    rw [tv_bernLaw_fair] at h
    norm_num at h ⊢
    linarith
  · have h := logRegret_bernLaw_le (1 / 4) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith

/-- Falsifier control: no constant `c > 2` works in Pinsker's inequality on `Bool`,
even with full support. -/
theorem no_better_pinsker_constant :
    ¬ ∃ c : ℝ, 2 < c ∧ ∀ μ ν : FinDist Bool,
      (∀ a, ν a = 0 → μ a = 0) → c * (tv μ ν) ^ 2 ≤ logRegret μ ν :=
  pinsker_constant_two_sharp

/-- Falsifier control, radius form: `η = √(Δ / 2)` is the best log-score recovery radius. -/
theorem no_better_log_radius :
    ¬ ∃ c : ℝ, 2 < c ∧ ∀ (μ ν : FinDist Bool) (Δ : ℝ),
      (∀ a, ν a = 0 → μ a = 0) → logRegret μ ν ≤ Δ →
      tv μ ν ≤ Real.sqrt (Δ / c) :=
  not_exists_better_log_radius

/-- Boundary control `ε = 0`: the extremal pair collapses to exact recovery,
`TV = 0` and log regret `0`. -/
theorem bern_zero_boundary :
    tv (bernLaw 0 le_rfl (by norm_num)) (bernLaw 0 le_rfl (by norm_num)) = 0
      ∧ logRegret (bernLaw 0 le_rfl (by norm_num)) (bernLaw 0 le_rfl (by norm_num)) = 0 :=
  ⟨tv_self _, logRegret_self _⟩

end MathEconLibTest.FinDistPinskerSharp
