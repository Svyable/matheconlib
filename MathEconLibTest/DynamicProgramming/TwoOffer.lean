/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.DynamicProgramming.TwoOffer
import Mathlib.Tactic.NormNum

/-! Tests for a historical sample, a tied first draw and the second applicant. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.TwoOffer MathEconLib.Probability

example {I J : Type*} [Fintype I] [Fintype J] (p : FinDist I) (q : FinDist J)
    (f : I → ℝ) (g : J → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ k, 0 ≤ g k) :
    q.expect (fun k => p.expect fun i => max (f i) (g k)) ≤
      2 * q.expect (fun k => p.expect fun i => p.expect fun j => payoff (f i) (f j) (g k)) :=
  prophet_le_twice_payoff p f q g hf hg

-- A sure zero followed by a sure unit offer attains the factor two.
example : max (0 : ℝ) 1 = 2 * payoff 0 0 1 := by norm_num [payoff]

-- Accepting every tie instead would earn zero in that same market.
example : 2 * (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 1) < max (0 : ℝ) 1 := by norm_num

-- Waiting on every tie fails when the sure offers are reversed.
example : 2 * (if (1 : ℝ) < 1 then (1 : ℝ) else 0) < max (1 : ℝ) 0 := by norm_num

-- A historical observation improves on a blind coin by 1/2.
example :
    let p := FinDist.uniform (α := Bool)
    let f := fun b : Bool => if b then (4 : ℝ) else 0
    (p.expect f + 2) / 2 = 2 ∧
      p.expect (fun i => p.expect fun j => payoff (f i) (f j) 2) = 5 / 2 ∧
      p.expect (fun i => max (f i) 2) = 3 := by
  simp only [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [payoff]
