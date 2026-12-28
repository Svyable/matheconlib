/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Product-maximizing transfers use the actual bilateral feasibility carrier.
Gross surplus may rank physical changes differently from the product under
lossy transfers. -/

set_option linter.privateModule false

open MathEconLib.Competition.BilateralBargaining

noncomputable section

/-- Gross payoffs (6,-1) yield surplus five, against a balanced change (2,2)
of surplus four. At half delivery, the higher-surplus choice has best product
two; the lower-surplus choice has best product four. -/
example :
    (6 : ℝ) + (-1) > 2 + 2 ∧
    IsGreatest (gainProduct (1 / 2) 6 (-1) '' {t | LeftIR (1 / 2) 6 (-1) t} ∪
      gainProduct (1 / 2) (-1) 6 '' {t | LeftIR (1 / 2) (-1) 6 t}) 2 ∧
    IsGreatest (gainProduct (1 / 2) 2 2 '' {t | LeftIR (1 / 2) 2 2 t} ∪
      gainProduct (1 / 2) 2 2 '' {t | LeftIR (1 / 2) 2 2 t}) 4 := by
  refine ⟨by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · left
    exact ⟨4, by norm_num [LeftIR], by norm_num [gainProduct]⟩
  · intro z hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hh := gainProduct_gap_lower (η := 1 / 2) (x := 6) (y := -1)
        (by norm_num) ht.1
      norm_num [productTransfer, gainProduct] at hh
      nlinarith only [hh, sq_nonneg (t - 4)]
    · have h : 0 ≤ t ∧ 0 ≤ -1 - t := ⟨ht.1, ht.2.1⟩
      linarith only [h.1, h.2]
  · left
    exact ⟨0, by norm_num [LeftIR], by norm_num [gainProduct]⟩
  · intro z hz
    have hmax (t : ℝ) (ht : LeftIR (1 / 2) 2 2 t) :
        gainProduct (1 / 2) 2 2 t ≤ 4 := by
      have hh := gainProduct_gap_lower (η := 1 / 2) (x := 2) (y := 2)
        (by norm_num) ht.1
      norm_num [productTransfer, gainProduct] at hh ⊢
      nlinarith only [hh, sq_nonneg t]
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> exact hmax t ht

/-- Frictionless money restores the gross-surplus ranking of product optima. -/
example : IsGreatest (gainProduct 1 6 (-1) '' {t | LeftIR 1 6 (-1) t} ∪
    gainProduct 1 (-1) 6 '' {t | LeftIR 1 (-1) 6 t}) (25 / 4) := by
  convert frictionless_product_optimum 6 (-1) (by norm_num) using 1 <;> norm_num

/-- Zero-delivery and exact-compensation boundary controls. -/
example : gainProduct 0 4 0 3 = gainProduct 0 4 0 0 := by norm_num [gainProduct]

example : productTransfer (3 / 4) 4 (-3) = 4 := by norm_num [productTransfer]
