/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.ShortfallBraid
import Mathlib.Tactic.NormNum

/-! # The braid on sure payoffs: slack 2, attained at full mass -/

open MathEconLib.Probability MathEconLib.Probability.FinDist

-- The greatest bottom-mass difference between sure 3 and sure 1 is exactly 2.
example : IsGreatest {v : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1,
    v = (FinDist.pure ()).bottomMass (fun _ : Unit => (3 : ℝ)) p -
      (FinDist.pure ()).bottomMass (fun _ : Unit => (1 : ℝ)) p} 2 := by
  have h := shortfallSlack_isGreatest_bottomMass (FinDist.pure ())
    (fun _ : Unit => (3 : ℝ)) (FinDist.pure ()) (fun _ : Unit => (1 : ℝ))
  norm_num [shortfallSlack_const] at h
  exact h

-- The attaining mass level is explicit: the full mass `p = 1`, where the
-- bottom masses are the sure payoffs themselves.
example : ∃ p ∈ Set.Icc (0 : ℝ) 1, p = 1 ∧
    (FinDist.pure ()).bottomMass (fun _ : Unit => (3 : ℝ)) p -
      (FinDist.pure ()).bottomMass (fun _ : Unit => (1 : ℝ)) p = 2 := by
  obtain ⟨p, hp, _i, hpeq, -, hbm⟩ := shortfallSlack_bottomMass_attained
    (FinDist.pure ()) (fun _ : Unit => (3 : ℝ)) (FinDist.pure ()) (fun _ : Unit => (1 : ℝ))
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hpeq]
    simp [probEvent_eq_sum_filter]
  · rw [← hbm, shortfallSlack_const]
    norm_num
