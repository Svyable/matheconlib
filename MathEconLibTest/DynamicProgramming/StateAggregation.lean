/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib
import Mathlib.Tactic

/-! Actual finite controls for state aggregation. The visible-bit example is
the model of Hopf research 011-C with hidden-flip probability 1/10 and
visible-flip probabilities 0 and 9/10. The second model tests the distinction
between preserving all action scores and preserving their maximum. -/

noncomputable section

open MathEconLib.Probability NNReal
open MathEconLib.DynamicProgramming.StochasticBellman

namespace MathEconLibTest.StateAggregation

private def hiddenModel : Model (Bool × Bool) Unit where
  menu _ := {()}
  available _ := by simp
  reward _ _ := 0
  row s _ := FinDist.mixture (⟨1 / 10, by constructor <;> norm_num⟩ : unitInterval)
    (FinDist.pure (s.1, !s.2))
    (FinDist.pure (if s.2 then (!s.1, s.2) else s))

private def visibleValue : Bool → ℝ := fun x => if x then 1 else 0

/-- At discount zero, even every visible continuation ignores the hidden row mismatch. -/
theorem hidden_zero_discount (v : Bool → ℝ) :
    score hiddenModel 0 (v ∘ Prod.fst) (false, false) () =
      score hiddenModel 0 (v ∘ Prod.fst) (false, true) () := by
  simp [score, hiddenModel]

/-- At discount 1/2 the same visible test separates the two hidden states by 9/20. -/
theorem hidden_positive_gap :
    score hiddenModel (1 / 2) (visibleValue ∘ Prod.fst) (false, true) () -
      score hiddenModel (1 / 2) (visibleValue ∘ Prod.fst) (false, false) () = 9 / 20 := by
  norm_num [score, hiddenModel, FinDist.expect_mixture, FinDist.expect_pure,
    smul_eq_mul, Function.comp_def, visibleValue]

/-- No exact visible-state model can reproduce the full controlled dynamics. -/
theorem hidden_no_aggregate :
    ¬ ∃ Q : Model Bool Unit, IsStateAggregation hiddenModel Q Prod.fst := by
  rintro ⟨Q, h⟩
  have h₀ := h.score_comp (1 / 2) visibleValue (false, false) () (by simp [hiddenModel])
  have h₁ := h.score_comp (1 / 2) visibleValue (false, true) () (by simp [hiddenModel])
  change _ = score Q (1 / 2) visibleValue false () at h₀ h₁
  linarith [hidden_positive_gap]

private def hiddenOnlyModel : Model (Bool × Bool) Unit where
  menu _ := {()}
  available _ := by simp
  reward s _ := visibleValue s.1
  row s _ := FinDist.mixture (⟨1 / 10, by constructor <;> norm_num⟩ : unitInterval)
    (FinDist.pure (s.1, !s.2)) (FinDist.pure s)

private def coarseStay : Model Bool Unit where
  menu _ := {()}
  available _ := by simp
  reward s _ := visibleValue s
  row s _ := FinDist.pure s

/-- If visible flip probabilities coincide at zero, hidden motion is harmless:
the actual coarse model has one stationary visible state per fiber. -/
theorem hiddenOnly_exact_aggregation : IsStateAggregation hiddenOnlyModel coarseStay Prod.fst := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro s a _
  refine ((score_comp_iff (M := hiddenOnlyModel) (Q := coarseStay) (q := Prod.fst)
    (β := 1) (by norm_num) s a).mp ?_).2
  intro v
  simp [score, hiddenOnlyModel, coarseStay, Function.comp_def, FinDist.expect_map,
    FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul] <;> ring

/-- The actual two-state aggregate gives the four-state optimal value. -/
theorem hiddenOnly_value (β : ℝ≥0) (hβ : β < 1) :
    valueFunction hiddenOnlyModel β hβ = valueFunction coarseStay β hβ ∘ Prod.fst :=
  hiddenOnly_exact_aggregation.valueFunction_comp β hβ

private def envelopeModel (flipped : Bool) : Model Bool (Fin 3) where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ a := if a = 2 then -1 else 0
  row _ a := FinDist.pure (if a = 2 then flipped else decide (a = 1))

private theorem envelope_eq_max (flipped : Bool) (β : ℝ≥0) (v : Bool → ℝ) (s : Bool) :
    bellman (envelopeModel flipped) β v s =
      max ((β : ℝ) * v false) ((β : ℝ) * v true) := by
  have h₀ : (β : ℝ) * v false ≤ bellman (envelopeModel flipped) β v s := by
    simpa [score, envelopeModel, FinDist.expect_pure] using
      score_le_bellman (envelopeModel flipped) β v s (a := 0) (by simp [envelopeModel])
  have h₁ : (β : ℝ) * v true ≤ bellman (envelopeModel flipped) β v s := by
    simpa [score, envelopeModel, FinDist.expect_pure] using
      score_le_bellman (envelopeModel flipped) β v s (a := 1) (by simp [envelopeModel])
  refine le_antisymm ?_ (max_le h₀ h₁)
  obtain ⟨a, _, he⟩ := attained (envelopeModel flipped) β v s
  rw [he]
  fin_cases a
  · simpa [score, envelopeModel, FinDist.expect_pure] using
      le_max_left ((β : ℝ) * v false) ((β : ℝ) * v true)
  · simpa [score, envelopeModel, FinDist.expect_pure] using
      le_max_right ((β : ℝ) * v false) ((β : ℝ) * v true)
  · cases flipped <;> norm_num [score, envelopeModel, FinDist.expect_pure] <;>
      linarith [le_max_left ((β : ℝ) * v false) ((β : ℝ) * v true),
        le_max_right ((β : ℝ) * v false) ((β : ℝ) * v true)]

/-- Changing an always-dominated action's transition leaves every Bellman update unchanged. -/
theorem dominated_same_bellman (β : ℝ≥0) (v : Bool → ℝ) :
    bellman (envelopeModel false) β v = bellman (envelopeModel true) β v := by
  funext s
  rw [envelope_eq_max, envelope_eq_max]

/-- The models nevertheless fail actionwise aggregation under the identity map. -/
theorem dominated_not_aggregation :
    ¬ IsStateAggregation (envelopeModel false) (envelopeModel true) id := by
  intro h
  have he := h.score_comp 1 visibleValue false 2 (by simp [envelopeModel])
  norm_num [score, envelopeModel, FinDist.expect_pure, Function.comp_def, visibleValue] at he

end MathEconLibTest.StateAggregation

open MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLibTest.StateAggregation

#print axioms aggregateModel_isStateAggregation
#print axioms IsStateAggregation.fiberCompatible
#print axioms exists_isStateAggregation_iff
#print axioms score_comp_iff
#print axioms IsStateAggregation.bellman_comp
#print axioms IsStateAggregation.valueFunction_comp
#print axioms IsStateAggregation.optimalScore_iff
#print axioms hidden_zero_discount
#print axioms hidden_positive_gap
#print axioms hidden_no_aggregate
#print axioms hiddenOnly_exact_aggregation
#print axioms hiddenOnly_value
#print axioms dominated_same_bellman
#print axioms dominated_not_aggregation
