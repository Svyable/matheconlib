/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.AggregationMixedPolicy
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Hidden-action and exact conditional-policy controls

The observable bit is replaced by the chosen action; the hidden bit stays
unchanged. Actionwise aggregation is exact. A policy using the hidden bit
can give different coarse successor laws at the same visible state.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman

namespace MathEconLibTest.AggregationMixedPolicy

/-- The fine model replaces its visible bit by the chosen action. -/
def fineModel : Model (Bool × Bool) Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ a := if a then 1 else 0
  row s a := FinDist.pure (a, s.2)

/-- The visible model uses the identical action set and reward. -/
def coarseModel : Model Bool Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ a := if a then 1 else 0
  row _ a := FinDist.pure a

/-- Actionwise aggregation holds exactly. -/
theorem exact_aggregation : IsStateAggregation fineModel coarseModel Prod.fst := by
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  intro s a _
  simp [fineModel, coarseModel, FinDist.map_eq_finMixture, FinDist.finMixture_pure_left]

/-- A fine policy chooses the unobserved bit as the action. -/
def hiddenPolicy (s : Bool × Bool) : FinDist Bool := FinDist.pure s.2

/-- All actions available, including those the hidden-state policy chooses. -/
theorem hidden_feasible : MixedFeasible fineModel hiddenPolicy := by
  intro s a _
  simp [fineModel]

private theorem projected_pure_step (b : Bool) :
    (mixedLawStep fineModel (FinDist.pure (false, b)) hiddenPolicy).map Prod.fst =
      FinDist.pure b := by
  simp [mixedLawStep, hiddenPolicy, fineModel, FinDist.finMixture_pure_left,
    FinDist.map_eq_finMixture]

/-- Exact actionwise aggregation does not provide a single coarse policy
valid for all starting laws when the fine policy uses the hidden bit. -/
theorem no_common_policy :
    ¬ ∃ κ : Bool → FinDist Bool, ∀ μ : FinDist (Bool × Bool),
      (mixedLawStep fineModel μ hiddenPolicy).map Prod.fst =
        mixedLawStep coarseModel (μ.map Prod.fst) κ := by
  rintro ⟨κ, hκ⟩
  have h0 := hκ (FinDist.pure (false, false))
  have h1 := hκ (FinDist.pure (false, true))
  rw [projected_pure_step] at h0 h1
  simp only [FinDist.map_eq_finMixture, FinDist.finMixture_pure_left] at h0 h1
  have he : (FinDist.pure false : FinDist Bool) = FinDist.pure true := h0.trans h1.symm
  have hf := congrArg (fun d : FinDist Bool ↦ d.pmf true) he
  simp at hf

/-- Half the starting population in each hidden type, with a single visible
state, produces the fair visible successor law. -/
def halfHidden : FinDist (Bool × Bool) :=
  FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
    (FinDist.pure (false, false)) (FinDist.pure (false, true))

/-- The actual conditional coarse policy reproduces the fine successor
law, whose mass at true is exactly one half. -/
theorem half_hidden_successor :
    (mixedLawStep coarseModel (halfHidden.map Prod.fst)
      (conditionalAction halfHidden Prod.fst hiddenPolicy)).pmf true = 1 / 2 := by
  rw [← exact_aggregation.mixedLawStep_map halfHidden hidden_feasible]
  rw [mixedLawStep, halfHidden, FinDist.finMixture_mixture,
    FinDist.map_eq_finMixture, FinDist.finMixture_mixture]
  simp only [hiddenPolicy, fineModel, FinDist.finMixture_pure_left]
  rw [FinDist.mixture_pmf]
  norm_num [FinDist.pure_pmf]

end MathEconLibTest.AggregationMixedPolicy
