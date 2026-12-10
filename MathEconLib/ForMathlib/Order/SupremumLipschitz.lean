/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for suprema of real objectives

For a fixed nonempty menu, a uniform pointwise error bound passes to the
supremum of the objective values. Only boundedness above is required;
a maximizing action need not exist. In particular, a common Lipschitz
constant passes to the supremum over the menu.

This is a mathematical helper for deterministic and stochastic Bellman
comparisons (MathEconLib issue #488), independent of decision data.
-/

public section

namespace MathEconLib.Order

variable {A X : Type*}

private theorem sSup_image_sub_le (menu : Set A) (f g : A → ℝ) (C : ℝ)
    (hne : menu.Nonempty) (hg : BddAbove (g '' menu))
    (h : ∀ a ∈ menu, f a - g a ≤ C) :
    sSup (f '' menu) - sSup (g '' menu) ≤ C := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (hne.image f)
  rintro _ ⟨a, ha, rfl⟩
  have hga : g a ≤ sSup (g '' menu) := le_csSup hg ⟨a, ha, rfl⟩
  linarith [h a ha]

/-- Uniform error bounds on a fixed nonempty menu pass to its supremum,
without assuming attainment. Both images must be bounded above. -/
theorem abs_sSup_image_sub_sSup_image_le (menu : Set A) (f g : A → ℝ) (C : ℝ)
    (hne : menu.Nonempty) (hf : BddAbove (f '' menu)) (hg : BddAbove (g '' menu))
    (h : ∀ a ∈ menu, |f a - g a| ≤ C) :
    |sSup (f '' menu) - sSup (g '' menu)| ≤ C := by
  have hfg := sSup_image_sub_le menu f g C hne hg fun a ha ↦ (abs_le.mp (h a ha)).2
  have hgf := sSup_image_sub_le menu g f C hne hf fun a ha ↦ by
    linarith [(abs_le.mp (h a ha)).1]
  exact abs_le.mpr ⟨by linarith, hfg⟩

/-- Taking a supremum over a fixed nonempty menu preserves a common Lipschitz
constant, provided the objective values are bounded above at every input. -/
theorem lipschitzWith_sSup_image [PseudoMetricSpace X] (menu : Set A)
    (objective : X → A → ℝ) (K : NNReal) (hne : menu.Nonempty)
    (hbdd : ∀ x, BddAbove (objective x '' menu))
    (h : ∀ a ∈ menu, LipschitzWith K (fun x ↦ objective x a)) :
    LipschitzWith K (fun x ↦ sSup (objective x '' menu)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_sSup_image_sub_sSup_image_le menu (objective x) (objective y) _
    hne (hbdd x) (hbdd y)
  intro a ha
  simpa only [Real.dist_eq] using (h a ha).dist_le_mul x y

end MathEconLib.Order
