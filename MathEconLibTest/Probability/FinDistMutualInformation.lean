/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of mutual information and its data processing:
positive, boundary (uninformative experiment, degenerate prior, lossless merge),
strict-loss, and falsifier controls. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.ScoreRegret
  MathEconLib.Probability.GarblingKernel

namespace MathEconLibTest.FinDistMutualInformation

/-- Positive control: the chain rule, data processing, and the exact equality
case, all with no hypotheses. -/
theorem chain_rule_and_processing (π : FinDist Bool) (P Q : Bool → FinDist (Fin 3))
    (K : Fin 3 → FinDist Bool) :
    logRegret (joint π P) (joint π Q) = ∑ θ, π θ * logRegret (P θ) (Q θ)
      ∧ mutualInfo π (fun θ => garble K (P θ)) ≤ mutualInfo π P
      ∧ (mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
          ↔ PosteriorPreserved π P K) :=
  ⟨logRegret_joint_eq_sum π P Q, mutualInfo_garble_le π P K,
    mutualInfo_garble_eq_iff π P K⟩

/-- Positive control (Blackwell form): at a full-support prior, no loss iff the
garbling can be undone, and the verdict is the same at every full-support
prior. -/
theorem blackwell_form {π π' : FinDist Bool} (hπ : ∀ θ, π θ ≠ 0)
    (hπ' : ∀ θ, π' θ ≠ 0) (P : Bool → FinDist (Fin 3)) (K : Fin 3 → FinDist Bool) :
    (mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
        ↔ IsGarblingOf P (fun θ => garble K (P θ)))
      ∧ (mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
        ↔ mutualInfo π' (fun θ => garble K (P θ)) = mutualInfo π' P) :=
  ⟨mutualInfo_garble_eq_iff_isGarblingOf hπ P K,
    mutualInfo_garble_eq_iff_prior_free hπ hπ' P K⟩

/-- Boundary control (lossless merge): merging two fine signals whose masses
agree in every state loses no mutual information at any prior. The Bayes
reverse channel splits the merged signal back evenly. -/
theorem equal_masses_merge_losslessly (π : FinDist Bool) (P : Bool → FinDist (Fin 3))
    (h : ∀ θ, P θ 0 = P θ 1) :
    mutualInfo π (fun θ => garble (fun i => FinDist.pure (decide (i = 2))) (P θ))
      = mutualInfo π P := by
  let half : FinDist (Fin 3) := ⟨![1 / 2, 1 / 2, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num⟩
  have hhalf : ∀ i, half i = (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) i := fun _ => rfl
  refine mutualInfo_garble_eq_of_isGarblingOf π P _
    ⟨fun b => if b then FinDist.pure 2 else half, fun θ => ?_⟩
  apply FinDist.ext
  intro y
  have h0 := h θ
  fin_cases y <;>
    simp [garble_apply, Fin.sum_univ_three, hhalf] <;>
    linarith

/-- Boundary control: an uninformative experiment carries no information, and no
experiment carries information at a degenerate prior. -/
theorem boundaries (π : FinDist Bool) (ν : FinDist (Fin 3)) (P : Bool → FinDist (Fin 3)) :
    mutualInfo π (fun _ => ν) = 0 ∧ mutualInfo (FinDist.pure true) P = 0 :=
  ⟨mutualInfo_const π ν, mutualInfo_pure_prior true P⟩

/-- Strict-loss control: the fully informative binary experiment carries
`log 2` at the uniform prior, and its constant garbling carries `0`. -/
theorem perfect_binary_value :
    mutualInfo (FinDist.uniform (α := Bool)) (fun θ : Bool => FinDist.pure θ)
      = Real.log 2 := by
  have hm : signalMarginal (FinDist.uniform (α := Bool)) (fun θ : Bool => FinDist.pure θ)
      = FinDist.uniform (α := Bool) := by
    apply FinDist.ext
    intro y
    cases y <;> simp
  rw [mutualInfo_eq_sum, hm]
  simp [logRegret]

theorem constant_garbling_strict :
    mutualInfo (FinDist.uniform (α := Bool))
        (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ))
      < mutualInfo (FinDist.uniform (α := Bool)) (fun θ : Bool => FinDist.pure θ) := by
  have hc : (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ))
      = fun _ : Bool => FinDist.pure () := funext fun θ => garble_const _ _
  rw [hc, mutualInfo_const, perfect_binary_value]
  exact Real.log_pos (by norm_num)

/-- Falsifier control: the Blackwell form needs a full-support prior. -/
theorem full_support_needed :
    mutualInfo (FinDist.pure true)
        (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ))
        = mutualInfo (FinDist.pure true) (fun θ : Bool => FinDist.pure θ)
      ∧ ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
          (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ)) :=
  mutualInfo_garble_eq_iff_isGarblingOf_support_necessary

end MathEconLibTest.FinDistMutualInformation
