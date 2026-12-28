/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Statistics.NestedPanelVariation
import Mathlib.Tactic.NormNum

/-!
# Unequal-strata regression control

The rows have outcomes 0, 1, 3 and fine group sizes one and two.
Within-group variation is 2; coarse variation is 14/3; the reduction is 8/3.
Unweighted fine-centroid deviations instead sum to 20/9.
-/

set_option linter.privateModule false

open MathEconLib.Statistics.Panel Finset

namespace MathEconLibTest.NestedPanelVariation

private def fine (r : Fin 3) : Bool := r = 0
private def coarse (_ : Bool) : Unit := ()
private noncomputable def y : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 3]

private theorem univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private theorem mean_first : unitMean fine y true = 0 := by
  have hs : ({r | fine r = true} : Finset (Fin 3)) = {0} := by decide
  norm_num [unitMean, hs, y]

private theorem mean_second : unitMean fine y false = 2 := by
  have hs : ({r | fine r = false} : Finset (Fin 3)) = {1, 2} := by decide
  norm_num [unitMean, hs, y]

private theorem mean_coarse : unitMean (coarse ∘ fine) y () = 4 / 3 := by
  norm_num [unitMean, univ3, fine, coarse, y]

/-- Exact variation reduction for unequal strata. -/
theorem unequal_strata_exact :
    (∑ r, (unitDemean fine y r) ^ 2) = 2 ∧
    (∑ r, (unitDemean (coarse ∘ fine) y r) ^ 2) = 14 / 3 := by
  constructor
  · have h0 : unitDemean fine y 0 = 0 := by
      rw [unitDemean_apply]
      change y 0 - unitMean fine y true = 0
      rw [mean_first]
      norm_num [y]
    have h1 : unitDemean fine y 1 = -1 := by
      rw [unitDemean_apply]
      change y 1 - unitMean fine y false = -1
      rw [mean_second]
      norm_num [y]
    have h2 : unitDemean fine y 2 = 1 := by
      rw [unitDemean_apply]
      change y 2 - unitMean fine y false = 1
      rw [mean_second]
      norm_num [y]
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  · have h (r : Fin 3) : unitDemean (coarse ∘ fine) y r = y r - 4 / 3 := by
      rw [unitDemean_apply]
      change y r - unitMean (coarse ∘ fine) y () = _
      rw [mean_coarse]
    simp only [h, Fin.sum_univ_three]
    norm_num [y]

/-- Unweighted centroids do not give the reduction in row-level residual variation. -/
theorem equal_centroid_weights_false :
    (∑ r, (unitDemean (coarse ∘ fine) y r) ^ 2) -
      (∑ r, (unitDemean fine y r) ^ 2) ≠
        (unitMean fine y true - unitMean (coarse ∘ fine) y ()) ^ 2 +
        (unitMean fine y false - unitMean (coarse ∘ fine) y ()) ^ 2 := by
  rw [unequal_strata_exact.1, unequal_strata_exact.2,
    mean_first, mean_second, mean_coarse]
  norm_num

end MathEconLibTest.NestedPanelVariation

#print axioms MathEconLib.Statistics.Panel.nested_unitDemean_sum_sq
#print axioms MathEconLib.Statistics.Panel.nested_unitDemean_sum_sq_le
#print axioms MathEconLib.Statistics.Panel.nested_unitDemean_sum_sq_eq_iff
#print axioms MathEconLibTest.NestedPanelVariation.unequal_strata_exact
#print axioms MathEconLibTest.NestedPanelVariation.equal_centroid_weights_false
