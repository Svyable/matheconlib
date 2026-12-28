/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-umbrella regression for overpricing and positive-slope uniqueness. -/

set_option linter.privateModule false

open MathEconLib.Competition.CongestionPricing

noncomputable section

example : overpriceFactor 2 = (9 / 8 : ℝ) := by norm_num [overpriceFactor]

example :
    cost (fun e : Bool ↦ if e then 1 else 0) (fun e ↦ if e then 0 else 9 / 4)
      (fun e ↦ if e then 3 / 4 else 1 / 4) =
      overpriceFactor 2 *
      cost (fun e : Bool ↦ if e then 1 else 0) (fun e ↦ if e then 0 else 9 / 4)
      (fun e ↦ if e then 1 else 0) := by
  norm_num [cost, overpriceFactor, Fintype.sum_bool]

/-- Flat resources need not have uniquely determined loads, even under exact full quotes. -/
example :
    let a : Bool → ℝ := fun _ ↦ 0
    let b : Bool → ℝ := fun _ ↦ 1
    let x : Bool → ℝ := fun e ↦ if e then 1 else 0
    let y : Bool → ℝ := fun e ↦ if e then 0 else 1
    (∑ e, x e * quote a b (fun _ ↦ 1) x e) =
      (∑ e, y e * quote a b (fun _ ↦ 1) x e) ∧
    cost a b x = cost a b y ∧ x true ≠ y true := by
  norm_num [quote, cost, Fintype.sum_bool]
