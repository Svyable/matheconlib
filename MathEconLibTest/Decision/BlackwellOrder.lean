/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Checked applications of the finite Blackwell theorem: the converse used on a
concrete pair of experiments, the sufficiency direction against perfect
information, the single-prior equivalence, and the zero-mass falsifier. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.GarblingKernel
  MathEconLib.Decision.BlackwellOrder

namespace MathEconLibTest.BlackwellOrder

/-- The uniform prior on `Bool` has full support. -/
theorem uniform_bool_pos (θ : Bool) : 0 < (FinDist.uniform : FinDist Bool) θ := by
  rw [FinDist.uniform_apply]
  positivity

/-- Converse application: since the revealing experiment is not a garbling of
the uninformative one, the converse produces a decision problem, with actions
`Bool`, in which revealing the state is strictly more valuable at the uniform
prior. -/
theorem revealing_strictly_beats_uninformative :
    ∃ u : Bool → Bool → ℝ,
      decisionValue FinDist.uniform (fun _ : Bool => FinDist.pure ()) u
        < decisionValue FinDist.uniform (fun θ : Bool => FinDist.pure θ) u :=
  exists_decisionValue_lt_of_not_isGarblingOf FinDist.uniform uniform_bool_pos _ _
    not_isGarblingOf_state_dependent

/-- Sufficiency application: every experiment is a garbling of perfect
information, so no experiment beats perfect information at any prior, for any
action set and payoff. -/
theorem perfect_information_dominates (π : FinDist Bool) (Q : Bool → FinDist (Fin 3))
    (u : Bool → Fin 2 → ℝ) :
    decisionValue π Q u ≤ decisionValue π (fun θ : Bool => FinDist.pure θ) u :=
  decisionValue_le_of_isGarblingOf π
    ⟨Q, fun θ => (FinDist.finMixture_pure_left θ Q).symm⟩ u

/-- Equivalence application: at the uniform prior, garbling and dominance in
every finite decision problem are interchangeable, and dominance at the uniform
prior transfers to every other prior. -/
theorem uniform_prior_equivalence (P Q : Bool → FinDist Bool)
    (h : IsGarblingOf Q P) (ρ : FinDist Bool) (u : Bool → Fin 5 → ℝ) :
    IsGarblingOf Q P ∧ decisionValue ρ Q u ≤ decisionValue ρ P u := by
  have hdom := (isGarblingOf_iff_forall_decisionValue_le FinDist.uniform
    uniform_bool_pos P Q).mp h
  refine ⟨(isGarblingOf_iff_forall_decisionValue_le FinDist.uniform
    uniform_bool_pos P Q).mpr hdom, ?_⟩
  exact decisionValue_le_of_forall_decisionValue_le FinDist.uniform uniform_bool_pos
    P Q (fun v => hdom Bool v) ρ u

/-- Falsifier: with all prior mass on `false`, the weighted converse still
produces a kernel matching the joint law, but the global garbling fails. Full
support is necessary for the unweighted converse. -/
theorem zero_mass_weighted_only :
    (∃ K : Unit → FinDist Bool, ∀ θ z,
        (FinDist.pure false : FinDist Bool) θ * (FinDist.pure θ : FinDist Bool) z
          = (FinDist.pure false : FinDist Bool) θ * garble K (FinDist.pure ()) z)
      ∧ ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
          (fun _ : Bool => FinDist.pure ()) :=
  ⟨exists_kernel_weighted_eq_of_forall_decisionValue_le _ _ _ fun u =>
      (not_isGarblingOf_of_zero_mass_prior.1 Bool u).le,
    not_isGarblingOf_of_zero_mass_prior.2⟩

end MathEconLibTest.BlackwellOrder
