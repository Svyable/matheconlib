/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Tactic.Linarith

/-!
# Topkis's theorem in two worked applications

`complementaryInputs` is a firm choosing two complementary inputs `(a, b)` from the box
`[0, 10] × [0, 10]` in `ℤ × ℤ`. Its profit is `a * b + t * a`, where `t` is a signed net return
per unit of the first input. The profit is supermodular in the inputs and has increasing
differences in the first input and `t`, so `strongSetLE_ofValue_of_supermodular` shows that the
sets of optimal input bundles rise in the strong set order with `t`. For instance, `(10, 10)` is
optimal at `t = -9`, while at `t = -11` it is not and `(0, 0)` is.

The second application takes the objective `x * t` on `[0, 10]` in `ℤ`, which is jointly
supermodular in the action and the parameter, and applies
`strongSetLE_ofValue_of_supermodular_prod`.

## Main statements

* `complementaryInputs_strongSetLE`: optimal input bundles rise with the net return `t`.

## References

Donald M. Topkis (1978), *Minimizing a Submodular Function on a Lattice*, *Operations Research*
**26**(2), 305–321. [DOI: 10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305).

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).

## Tags

monotone comparative statics, supermodularity, complementary inputs, Topkis
-/

@[expose] public section

namespace MathEconLibExamples.ComparativeStatics.Topkis

open MathEconLib.ComparativeStatics MathEconLib.Choice

/-- Profit from input levels `x = (a, b)` when the first input earns the signed net return `t` per
unit: the inputs are complements, through the term `a * b`, and the first input earns `t * a`. -/
def complementaryInputs (x : ℤ × ℤ) (t : ℤ) : ℤ := x.1 * x.2 + t * x.1

/-- The feasible input bundles: both inputs between `0` and `10`. -/
def inputBox : Set (ℤ × ℤ) := Set.Icc (0, 0) (10, 10)

/-- The profit is supermodular in the input bundle at every net return. -/
theorem complementaryInputs_supermodular (t : ℤ) (x y : ℤ × ℤ) :
    complementaryInputs x t + complementaryInputs y t ≤
      complementaryInputs (x ⊔ y) t + complementaryInputs (x ⊓ y) t := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [complementaryInputs, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hbd, inf_eq_left.mpr hac,
      inf_eq_left.mpr hbd]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hdb, inf_eq_left.mpr hac,
      inf_eq_right.mpr hdb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hdb)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hbd, inf_eq_right.mpr hca,
      inf_eq_left.mpr hbd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hbd)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hdb, inf_eq_right.mpr hca,
      inf_eq_right.mpr hdb]
    linarith

/-- The profit has increasing differences in the input bundle and the net return. -/
theorem complementaryInputs_increasingDifferences ⦃x y : ℤ × ℤ⦄ ⦃t t' : ℤ⦄ (hxy : x ≤ y)
    (ht : t ≤ t') :
    complementaryInputs y t + complementaryInputs x t' ≤
      complementaryInputs y t' + complementaryInputs x t := by
  simp only [complementaryInputs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.1) (sub_nonneg.mpr ht)]

/-- A higher net return raises the optimal input bundles in the strong set order. -/
theorem complementaryInputs_strongSetLE {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (complementaryInputs · t) inputBox)
      (ChoiceFunction.ofValue (complementaryInputs · t') inputBox) :=
  strongSetLE_ofValue_of_supermodular complementaryInputs_supermodular
    complementaryInputs_increasingDifferences ht (strongSetLE_Icc le_rfl le_rfl)

/-- A jointly supermodular objective on `ℤ × ℤ`: the action `x` and the parameter `t` are
complements. -/
example {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t) (Set.Icc 0 10))
      (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t') (Set.Icc 0 10)) := by
  refine strongSetLE_ofValue_of_supermodular_prod (g := fun p : ℤ × ℤ ↦ p.1 * p.2)
    (fun ⟨a, s⟩ ⟨c, r⟩ ↦ ?_) ht (strongSetLE_Icc le_rfl le_rfl)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total s r with hsr | hrs
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hsr, inf_eq_left.mpr hac,
      inf_eq_left.mpr hsr]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hrs, inf_eq_left.mpr hac,
      inf_eq_right.mpr hrs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hrs)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hsr, inf_eq_right.mpr hca,
      inf_eq_left.mpr hsr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hsr)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hrs, inf_eq_right.mpr hca,
      inf_eq_right.mpr hrs]
    linarith

end MathEconLibExamples.ComparativeStatics.Topkis
