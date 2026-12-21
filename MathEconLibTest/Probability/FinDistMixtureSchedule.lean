/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! # Sharpness after a reset and with a zero-length schedule -/

set_option linter.privateModule false

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S] [Nonempty S]

example (P : ℕ → S → FinDist S) (μ ν : ℕ → FinDist S)
    (n : ℕ) (hμ : ∀ i < n, μ (i + 1) = finMixture (μ i) (P i))
    (hν : ∀ i < n, ν (i + 1) = finMixture (ν i) (P i))
    (k : ℕ) (hk : k < n) (hz : dobrushin (P k) = 0) :
    (∑ s, |(μ n).pmf s - (ν n).pmf s|) = 0 := by
  have h : (∏ i ∈ Finset.range n, dobrushin (P i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hk) hz
  exact ((schedule_contraction_eq_iff P μ ν n hμ hν).2 (Or.inl h)).trans
    (by rw [h, zero_mul])

example (P : ℕ → S → FinDist S) (μ ν : ℕ → FinDist S) :
    (∑ s, |(μ 0).pmf s - (ν 0).pmf s|) =
      (∏ i ∈ Finset.range 0, dobrushin (P i)) * ∑ s, |(μ 0).pmf s - (ν 0).pmf s| :=
  (schedule_contraction_eq_iff P μ ν 0 (by simp) (by simp)).2 (Or.inr (by simp))

#print axioms schedule_contraction_eq_iff

end MathEconLib.Probability.FinDist
