/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib
import Mathlib.Tactic

/-! The mixture tariff can be strictly better than every pure-action tariff.
The span bound and the positive-discount identification premise are tested
on actual finite-state stochastic decision models. -/

noncomputable section

open MathEconLib.Probability NNReal
open MathEconLib.DynamicProgramming.StochasticBellman

namespace MathEconLibTest.ActionPruning

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem half_coe : (half : ℝ) = 1 / 2 := rfl

private theorem half_row_coordinate (b : Bool) :
    (FinDist.mixture half (FinDist.pure false) (FinDist.pure true)) b = 1 / 2 := by
  change (FinDist.mixture half (FinDist.pure false) (FinDist.pure true)).pmf b = _
  rw [FinDist.mixture_pmf]
  cases b <;> norm_num [half, FinDist.pure_pmf]

private def mixtureModel : Model Bool (Fin 3) where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ a := if a = 2 then 1 else 0
  row _ a := if a = 0 then FinDist.pure false else if a = 1 then FinDist.pure true
    else FinDist.mixture half (FinDist.pure false) (FinDist.pure true)

private def keep : Finset (Fin 3) := {0, 1}
private theorem keep_nonempty : keep.Nonempty := ⟨0, by simp [keep]⟩
private def keepZero : ↥keep := ⟨0, by simp [keep]⟩
private def keepOne : ↥keep := ⟨1, by simp [keep]⟩
private def keepMix : FinDist ↥keep :=
  FinDist.mixture half (FinDist.pure keepZero) (FinDist.pure keepOne)

/-- At discount 1/2 and span 2 the mixture pays exactly 1,
whereas each retained pure action pays 3/2. -/
theorem mixture_strictly_better :
    deletionTariff mixtureModel (1 / 2) false 2 keep 2 keepMix = 1 ∧
      deletionTariff mixtureModel (1 / 2) false 2 keep 2 (FinDist.pure keepZero) = 3 / 2 ∧
      deletionTariff mixtureModel (1 / 2) false 2 keep 2 (FinDist.pure keepOne) = 3 / 2 := by
  norm_num [deletionTariff, mixtureModel, keepMix, keepZero, keepOne, half_coe, half_row_coordinate,
    FinDist.finMixture_mixture, FinDist.finMixture_pure_left, FinDist.expect_mixture,
    FinDist.expect_pure, smul_eq_mul, tv, Fintype.sum_bool, FinDist.pure_pmf, FinDist.mixture_pmf]

/-- The better mixture certificate is tight at the zero continuation. -/
theorem mixture_gap_attained :
    deletionGap mixtureModel (1 / 2) false 2 keep keep_nonempty (fun _ => 0) = 1 := by
  have hzero (b : Fin 3) (hb : b ∈ keep) :
      score mixtureModel (1 / 2) (fun _ => 0) false b = 0 := by
    have hb' : b = 0 ∨ b = 1 := by simpa [keep] using hb
    rcases hb' with rfl | rfl <;> norm_num [score, mixtureModel, FinDist.expect_const]
  have hmax : keep.sup' keep_nonempty (score mixtureModel (1 / 2) (fun _ => 0) false) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => (hzero j hj).le) ?_
    have h := Finset.le_sup' (score mixtureModel (1 / 2) (fun _ => 0) false)
      (show 0 ∈ keep by simp [keep])
    rw [hzero 0 (by simp [keep])] at h
    exact h
  rw [deletionGap, hmax]
  norm_num [score, mixtureModel, FinDist.expect_const]

private def splitModel : Model Bool Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ _ := 0
  row _ a := FinDist.pure a

private def keepFalse : Finset Bool := {false}
private theorem keepFalse_nonempty : keepFalse.Nonempty := ⟨false, by simp [keepFalse]⟩
private def onlyFalse : FinDist ↥keepFalse := FinDist.pure ⟨false, by simp [keepFalse]⟩
private def wideValue : Bool → ℝ := fun x => if x then 4 else 0

/-- Without the bounded-span premise the same tariff understates the one-step loss. -/
theorem span_falsifier :
    ¬ BoundedSpan wideValue 1 ∧
      deletionTariff splitModel (1 / 2) false true keepFalse 1 onlyFalse <
        deletionGap splitModel (1 / 2) false true keepFalse keepFalse_nonempty wideValue := by
  constructor
  · intro h
    have h' := h true false
    norm_num [wideValue] at h'
  · norm_num [deletionGap, deletionTariff, keepFalse, onlyFalse, splitModel,
      score, wideValue, FinDist.expect_pure, FinDist.finMixture_pure_left,
      tv, Fintype.sum_bool, FinDist.pure_pmf]

/-- At zero discount, zero tariff does not identify the deleted transition row. -/
theorem zero_discount_row_blind :
    deletionTariff splitModel 0 false true keepFalse 1 onlyFalse = 0 ∧
      splitModel.row false true ≠ onlyFalse.finMixture (fun b => splitModel.row false b.1) := by
  constructor
  · norm_num [deletionTariff, splitModel, onlyFalse, FinDist.expect_pure]
  · intro h
    have hh := congrArg (fun d : FinDist Bool => d.pmf true) h
    norm_num [splitModel, onlyFalse, FinDist.finMixture_pure_left, FinDist.pure_pmf] at hh

end MathEconLibTest.ActionPruning

open MathEconLibTest.ActionPruning

#print axioms expect_sub_le_tv_box
#print axioms expect_sub_eq_tv_mask
#print axioms deletionGap_le_tariff
#print axioms deletionTariff_attained
#print axioms pruneMenus_value_error
#print axioms mixture_strictly_better
#print axioms mixture_gap_attained
#print axioms span_falsifier
#print axioms zero_discount_row_blind
