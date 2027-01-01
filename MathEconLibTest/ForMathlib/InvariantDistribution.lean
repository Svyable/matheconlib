/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.InvariantDistribution

/-!
# Finite sublevel compactness on a noncompact state space

The finite-radius hypothesis in the invariant-measure theorem is genuinely weaker
than compactness of the state space. The absolute-value Lyapunov function on the
real line meets it, whereas the sublevel at infinity is the entire real line.
-/

open Set
open scoped ENNReal

@[expose] public section

namespace MathEconLibTest.InvariantDistribution

/-- The absolute-value Lyapunov function on the real line has compact finite sublevels. -/
theorem real_abs_finite_sublevels (r : ℝ≥0∞) (hr : r ≠ ∞) :
    IsCompact {x : ℝ | ENNReal.ofReal |x| ≤ r} := by
  have h : {x : ℝ | ENNReal.ofReal |x| ≤ r} = Icc (-r.toReal) r.toReal := by
    ext x
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_iff_le_toReal hr, abs_le, mem_Icc]
  rw [h]
  exact isCompact_Icc

/-- The same function has a noncompact sublevel at infinity. -/
theorem real_abs_infinite_sublevel_not_compact :
    ¬ IsCompact {x : ℝ | ENNReal.ofReal |x| ≤ ∞} := by
  simpa using (noncompact_univ ℝ)

end MathEconLibTest.InvariantDistribution
