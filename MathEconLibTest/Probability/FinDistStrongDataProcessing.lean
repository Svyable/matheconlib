/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of strong data processing for garbling kernels:
positive controls, the erasure channel where the Doeblin and Dobrushin factors are
attained, and a kernel where the Dobrushin coefficient is strictly below the
Doeblin coefficient, so that only the Dobrushin bound gives log-regret
contraction. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret
  MathEconLib.Probability.GarblingKernel

namespace MathEconLibTest.FinDistStrongDataProcessing

/-- Positive control: the three contraction statements for one kernel. -/
theorem contractions (π : FinDist Bool) (P : Bool → FinDist (Fin 3))
    (K : Fin 3 → FinDist Bool) (μ ν : FinDist (Fin 3)) (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    tv (garble K μ) (garble K ν) ≤ dobrushin K * tv μ ν
      ∧ logRegret (garble K μ) (garble K ν) ≤ doeblinCoeff K * logRegret μ ν
      ∧ mutualInfo π (fun θ => garble K (P θ)) ≤ doeblinCoeff K * mutualInfo π P
      ∧ dobrushin K ≤ doeblinCoeff K :=
  ⟨tv_garble_le_dobrushin_mul K μ ν, logRegret_garble_le_doeblinCoeff K μ ν hsupp,
    mutualInfo_garble_le_doeblinCoeff π P K, dobrushin_le_doeblinCoeff K⟩

/-- Equality control: erasing a fair coin half of the time halves its log regret,
for every pair of laws. -/
theorem half_erasure (μ ν : FinDist Bool) :
    logRegret (garble (erasure (1 / 2) (by norm_num) (by norm_num)) μ)
        (garble (erasure (1 / 2) (by norm_num) (by norm_num)) ν)
      = logRegret μ ν / 2 := by
  rw [logRegret_garble_erasure]
  ring

/-- Sharpness control: for erasure on a two-point signal set, `1 - ε` is the least
log-regret contraction factor. -/
theorem erasure_factor_least (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsLeast {η : ℝ | ∀ μ ν : FinDist Bool, (∀ y, ν y = 0 → μ y = 0) →
      logRegret (garble (erasure ε h0 h1) μ) (garble (erasure ε h0 h1) ν)
        ≤ η * logRegret μ ν} (1 - ε) :=
  isLeast_logRegret_contraction_erasure ε h0 h1

/-- The kernel on three signals whose row `i` is uniform on the other two. -/
noncomputable def other : Fin 3 → FinDist (Fin 3) := fun i =>
  ⟨fun j => if j = i then 0 else 1 / 2, by
    constructor
    · intro j
      change 0 ≤ if j = i then (0 : ℝ) else 1 / 2
      split_ifs <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- Entries of `other`. -/
theorem other_apply (i j : Fin 3) : other i j = if j = i then 0 else 1 / 2 := rfl

/-- Gap control: the rows of `other` share no mass, so its Doeblin coefficient is
one and the Doeblin bound gives no contraction. -/
theorem other_doeblinCoeff : doeblinCoeff other = 1 := by
  have h0 : ∀ z, doeblinFloor other z = 0 := by
    intro z
    refine le_antisymm ?_ ((isMinorization_doeblinFloor other).1 z)
    have := (isMinorization_doeblinFloor other).2 z z
    simpa [other_apply] using this
  simp [doeblinCoeff, h0]

/-- Gap control: any two rows of `other` are at total variation distance at most
one half, so its Dobrushin coefficient is one half. -/
theorem other_dobrushin : dobrushin other = 1 / 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ => ?_) ?_
  · obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;>
      simp [tv, other_apply, Fin.sum_univ_three]
  · refine le_trans ?_ (tv_le_dobrushin other 0 1)
    simp [tv, other_apply, Fin.sum_univ_three]

/-- Positive control for the Cohen–Kemperman–Zbăganu factor: log regret and mutual
information both contract by the Dobrushin coefficient. -/
theorem dobrushin_contractions (π : FinDist Bool) (P : Bool → FinDist (Fin 3))
    (K : Fin 3 → FinDist Bool) (μ ν : FinDist (Fin 3)) (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) ≤ dobrushin K * logRegret μ ν
      ∧ mutualInfo π (fun θ => garble K (P θ)) ≤ dobrushin K * mutualInfo π P :=
  ⟨logRegret_garble_le_dobrushin K μ ν hsupp, mutualInfo_garble_le_dobrushin π P K⟩

/-- Gap control, the payoff: the Doeblin bound says nothing for `other`, but the
Dobrushin bound halves its log regret. -/
theorem other_halves_logRegret (μ ν : FinDist (Fin 3)) (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble other μ) (garble other ν) ≤ logRegret μ ν / 2 := by
  have := logRegret_garble_le_dobrushin other μ ν hsupp
  rw [other_dobrushin] at this
  linarith

/-- Sharpness control: for erasure on a two-point signal set, the Dobrushin
coefficient is `1 - ε` and is the least log-regret contraction factor. -/
theorem erasure_dobrushin_least (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    dobrushin (erasure (Y := Bool) ε h0 h1) = 1 - ε ∧
      IsLeast {η : ℝ | ∀ μ ν : FinDist Bool, (∀ y, ν y = 0 → μ y = 0) →
        logRegret (garble (erasure ε h0 h1) μ) (garble (erasure ε h0 h1) ν)
          ≤ η * logRegret μ ν} (dobrushin (erasure (Y := Bool) ε h0 h1)) :=
  ⟨dobrushin_erasure ε h0 h1, isLeast_logRegret_contraction_erasure_dobrushin ε h0 h1⟩

end MathEconLibTest.FinDistStrongDataProcessing
