/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib

/-!
# Restricted-overlap certificate through the public import

Compile-time pins for the main statements of
`MathEconLib.Probability.FinDist.OverlapCertificate`, reached only through the public root
`MathEconLib`. Changing a hypothesis or a conclusion, or dropping a declaration from the public
export, fails the build.
-/

open MathEconLib.Probability

variable {α ι : Type*} [Fintype α] (d : FinDist α) (S : Finset ι) (E : ι → Set α)
  [∀ i, DecidablePred (· ∈ E i)] (U : Set α) [DecidablePred (· ∈ U)]

example (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ) :
    (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 ≤
      d.probEvent U * ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) :=
  d.sq_sum_mul_probEvent_le S E U hU w

example (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ) :
    (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 /
        (∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j)) ≤ d.probEvent U :=
  d.sq_sum_mul_probEvent_div_le S E U hU w

example (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {μ C : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 < C) (hp : ∀ i ∈ S, μ ≤ d.probEvent (E i))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) ≤ C) :
    (∑ i ∈ S, w i) * μ ^ 2 / C ≤ d.probEvent U :=
  d.sum_mul_sq_div_le_probEvent_of_row_le S E U hU w hw hμ hC hp hrow

example (hU : ∀ i ∈ S, E i ⊆ U) {μ C : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hp : ∀ i ∈ S, μ ≤ d.probEvent (E i))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, d.probEvent (E i ∩ E j) ≤ C) :
    (S.card : ℝ) * μ ^ 2 / C ≤ d.probEvent U :=
  d.card_mul_sq_div_le_probEvent_of_row_le S E U hU hμ hC hp hrow

example (w v : ι → ℝ)
    (hsys : ∀ i ∈ S, ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) = d.probEvent (E i)) :
    (∑ i ∈ S, v i * d.probEvent (E i)) ^ 2 ≤
      (∑ i ∈ S, ∑ j ∈ S, v i * v j * d.probEvent (E i ∩ E j)) *
        ∑ i ∈ S, w i * d.probEvent (E i) :=
  d.sq_sum_mul_probEvent_le_of_overlap_system S E w v hsys
