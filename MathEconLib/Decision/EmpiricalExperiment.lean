/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BlackwellGarbling
public import MathEconLib.Probability.FinDist.Empirical

/-!
# The empirical experiment in Blackwell's order

Apply both explicit simulations to the finite comparison theorem of Blackwell (1951, 1953).
The simulations work state by state for an arbitrary parameter type. Only the value statement
requires finite states, a finite nonempty action space and real payoffs.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability FinDist.Empirical

variable {Θ X α A : Type*}

/-- View a family of finite probability laws as a Blackwell experiment. -/
def FiniteExperiment.ofFinDist [Fintype X] (q : Θ → FinDist X) : FiniteExperiment Θ X where
  kernel θ := (q θ).pmf
  kernel_nonneg θ := (q θ).nonneg
  kernel_sum_one θ := (q θ).sum_one

variable [Fintype α] (n : ℕ) (q : Θ → FinDist α)

/-- Report all the draws in order. -/
noncomputable def orderedExperiment : FiniteExperiment Θ (Fin n → α) :=
  FiniteExperiment.ofFinDist (fun θ ↦ iid n (q θ))

variable [DecidableEq α]

/-- Report only the count of each letter. -/
noncomputable def empiricalExperiment : FiniteExperiment Θ (Sym α n) :=
  FiniteExperiment.ofFinDist (fun θ ↦ compress (iid n (q θ)))

/-- Counting is a deterministic garbling. -/
theorem empirical_isGarbling :
    IsGarbling (orderedExperiment n q) (empiricalExperiment n q) :=
  ⟨fun w ↦ (FinDist.pure (histogram w)).pmf, fun w ↦ (FinDist.pure (histogram w)).nonneg,
    fun w ↦ (FinDist.pure (histogram w)).sum_one, fun _ _ ↦ rfl⟩

/-- The same uniform decoder recovers the ordered experiment in every state. -/
theorem ordered_isGarbling :
    IsGarbling (empiricalExperiment n q) (orderedExperiment n q) := by
  refine ⟨fun t ↦ (reconstruct t).pmf, fun t ↦ (reconstruct t).nonneg,
    fun t ↦ (reconstruct t).sum_one, fun θ w ↦ ?_⟩
  exact congrArg (fun d : FinDist (Fin n → α) ↦ d.pmf w) (reconstruct_iid n (q θ)).symm

/-- No finite decision problem can distinguish these two experiments in value. -/
theorem empirical_value_eq [Fintype Θ] [Fintype A] [Nonempty A] (p : Θ → ℝ)
    (u : Θ → A → ℝ) :
    experimentValue p (empiricalExperiment n q) u = experimentValue p (orderedExperiment n q) u :=
  le_antisymm (experimentValue_le_of_isGarbling p u (empirical_isGarbling n q))
    (experimentValue_le_of_isGarbling p u (ordered_isGarbling n q))

end MathEconLib.Decision
