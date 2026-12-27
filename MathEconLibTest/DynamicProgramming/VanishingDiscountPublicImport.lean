/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public vanishing-discount interface

Import only the library umbrella, so a missing public export cannot be supplied
by an internal module or by a worked example. These checks pin every public
declaration of `MathEconLib.DynamicProgramming.VanishingDiscount`.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal Filter
open scoped Topology

variable {S A : Type*} [Fintype S] (M : Model S A)

example (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) :
    score M β v s a =
      score M 1 v s a - (1 - (β : ℝ)) * (M.row s a).expect v :=
  score_eq_undiscounted_sub M β v s a

example (p q : FinDist S) : 0 ≤ tv p q :=
  tv_nonneg p q

example (β : ℝ≥0) (hβ : β < 1) {u : S → ℝ}
    (h : ∀ s, bellman M β u s ≤ u s) (s : S) :
    valueFunction M β hβ s ≤ u s :=
  valueFunction_le_of_bellman_le M β hβ h s

example (β : ℝ≥0) (hβ : β < 1) {u : S → ℝ}
    (h : ∀ s, u s ≤ bellman M β u s) (s : S) :
    u s ≤ valueFunction M β hβ s :=
  le_valueFunction_of_le_bellman M β hβ h s

example [Nonempty S] (β : ℝ≥0) (hβ : (β : ℝ) ≤ 1)
    (w : S → ℝ) (g l u : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (s : S) :
    w s + g - (1 - (β : ℝ)) * u ≤ bellman M β w s ∧
      bellman M β w s ≤ w s + g - (1 - (β : ℝ)) * l :=
  bellman_bias_bounds M β hβ w g l u sol hl hu s

example [Nonempty S] (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g l u : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (s : S) :
    |(1 - (β : ℝ)) * valueFunction M β hβ s - g| ≤ (1 - (β : ℝ)) * (u - l) :=
  discounted_gain_approx M β hβ w g l u sol hl hu s

example [Nonempty S] (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (s : S) :
    |(1 - (β : ℝ)) * valueFunction M β hβ s - g| ≤ (1 - (β : ℝ)) * D :=
  discounted_gain_approx_span M β hβ w g D sol hD s

example [Nonempty S] (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (hD : ∀ i j, w i - w j ≤ D)
    (s : S) :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then (1 - (β : ℝ)) * valueFunction M β hβ s else g)
      (𝓝[<] 1) (𝓝 g) :=
  discounted_gain_tendsto M w g D sol hD s

example (β : ℝ≥0) (w : S → ℝ) (g : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (s : S) :
    defect M w (β : ℝ) s = (1 - (β : ℝ)) * w s - (β : ℝ) * g :=
  defect_of_average_solution M β w g sol s

example (β : ℝ≥0) (hβ : (β : ℝ) ≤ 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (i j : S) :
    defect M w (β : ℝ) i - defect M w (β : ℝ) j ≤ (1 - (β : ℝ)) * D :=
  defect_span_of_average_solution M β hβ w g D sol hD i j

example {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (β : ℝ≥0) (hβ : β < 1) (hc : (β : ℝ) * k < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (x y : S) :
    (w x - (β : ℝ) * valueFunction M β hβ x) -
        (w y - (β : ℝ) * valueFunction M β hβ y) ≤
      (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) :=
  discounted_bias_span M hk mix β hβ hc w g D sol hD x y

example {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (β : ℝ≥0) (hβ : β < 1) (hβ0 : 0 < (β : ℝ)) (hc : (β : ℝ) * k < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (s o : S) :
    |(valueFunction M β hβ s - valueFunction M β hβ o) - (w s - w o)| ≤
      ((1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) +
        (1 - (β : ℝ)) * (D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k))) /
        (β : ℝ) :=
  discounted_bias_approx M hk mix β hβ hβ0 hc w g D sol hD hD0 s o

example [Nonempty S] {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (hD : ∀ i j, w i - w j ≤ D)
    (s o : S) :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then
          valueFunction M β hβ s - valueFunction M β hβ o
        else w s - w o)
      (𝓝[<] 1) (𝓝 (w s - w o)) :=
  discounted_bias_tendsto M hk hk1 mix w g D sol hD s o

example (τ D k m : ℝ) : stabilityThreshold τ D k m =
    if τ * D ≤ m then 0 else (τ * D - m) / (τ * D - m * k) :=
  rfl

example {τ D k m : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m) :
    0 ≤ stabilityThreshold τ D k m :=
  stabilityThreshold_nonneg hτ hD hk hk1 hm

example {τ D k m : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m) :
    stabilityThreshold τ D k m < 1 :=
  stabilityThreshold_lt_one hτ hD hk hk1 hm

example {τ D k m β : ℝ}
    (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthr : stabilityThreshold τ D k m ≤ β) :
    τ * ((1 - β) * D) ≤ m * (1 - β * k) :=
  margin_survives_of_threshold hτ hD hk hk1 hm hβ0 hβ1 hthr

example {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D m : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (hm : 0 < m)
    (s : S) (a b : A)
    (hgap : m ≤ gap M 1 w s a b)
    (hthr : stabilityThreshold (tv (M.row s a) (M.row s b)) D k m ≤ (β : ℝ)) :
    0 ≤ gap M β (valueFunction M β hβ) s a b :=
  greedy_discount_gap M hk hk1 mix β hβ w g D m sol hD hD0 hm s a b hgap hthr

example {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D m : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (hm : 0 < m)
    (π : S → A) (hπ : ∀ s, π s ∈ M.menu s)
    (hgap : ∀ s b, b ∈ M.menu s → b ≠ π s → m ≤ gap M 1 w s (π s) b)
    (hthr : ∀ s b, b ∈ M.menu s → b ≠ π s →
      stabilityThreshold (tv (M.row s (π s)) (M.row s b)) D k m ≤ (β : ℝ))
    (s : S) :
    policyStep M β π (valueFunction M β hβ) s =
      valueFunction M β hβ s :=
  policy_stable_on_interval M hk hk1 mix β hβ w g D m sol hD hD0 hm π hπ hgap hthr s

example {τ D k : ℝ} (h : 0 < τ * D) :
    stabilityThreshold τ D k 0 = 1 :=
  stabilityThreshold_zero_margin h
