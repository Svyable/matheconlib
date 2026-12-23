/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# When should a decision maker use noisy advice?

Let `p` and `q` be the sums of probability-weighted payoff gaps on reports favoring
actions true and false respectively. A recommendation flips with rates `a` on the
true side and `b` on the false side. Tied reports add nothing to either sum.
The identities extend algebraically beyond nonnegative gaps and feasible rates.
-/

@[expose] public section

namespace MathEconLib.Decision

/-- Minimum regret relative to observing the original report. The first minimum
prices the received true message and the second prices the received false message. -/
def adviceLoss (p q a b : ℝ) : ℝ :=
  min ((1 - a) * p) (b * q) + min (a * p) ((1 - b) * q)

/-- The four policies are constant false, follow, invert and constant true. -/
theorem adviceLoss_eq (p q a b : ℝ) :
    adviceLoss p q a b =
      min (min p (a * p + b * q)) (min ((1 - a) * p + (1 - b) * q) q) := by
  unfold adviceLoss
  rw [min_add, add_min, add_min, min_min_min_comm]
  congr 2 <;> ring

/-- Advice improves on the better constant action exactly when following or
inverting it beats both constant policies. -/
theorem adviceLoss_lt_blind_iff (p q a b : ℝ) :
    adviceLoss p q a b < min p q ↔
      a * p + b * q < min p q ∨ (1 - a) * p + (1 - b) * q < min p q := by
  rw [adviceLoss_eq]
  simp only [min_lt_iff, not_lt.mpr (min_le_left p q), not_lt.mpr (min_le_right p q),
    false_or, or_false]

/-- For equal flip rates the smaller gap share sets the cutoff on usable noise. -/
theorem adviceLoss_symmetric_lt_iff (p q e : ℝ) (h : 0 < p + q) :
    adviceLoss p q e e < min p q ↔ min e (1 - e) < min p q / (p + q) := by
  rw [adviceLoss_lt_blind_iff, min_lt_iff, lt_div_iff₀ h, lt_div_iff₀ h, mul_add, mul_add]

-- A balanced error rate below one half can still leave the optimal action constant.
example : adviceLoss 9 1 (1 / 5) (1 / 5) = 1 := by norm_num [adviceLoss]

-- A consistently reversed recommendation is fully informative.
example : adviceLoss 9 1 1 1 = 0 := by norm_num [adviceLoss]

end MathEconLib.Decision
