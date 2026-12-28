/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public pins for compressed rule-list welfare gaps

Compile-time checks of the public statements in `MathEconLib.Decision.CompressedPolicyGap`,
through the public umbrella only. The donor theorem is Bo Cowgill's affine decision-list lower
bound, consumed unchanged from the pinned `affine-decision-lists` dependency. The final block
runs the dropped-premise control and audits the axioms of every named endpoint.
-/

open MathEconLib.Probability MathEconLib.Decision.CompressedPolicy
open AffineDecisionLists (Bits target Rule DistanceAtLeast xorDistance)

namespace MathEconLibTest.CompressedPolicyGap

variable {ι : Type} {n : ℕ}

-- The welfare gap is the probability of misclassification.
example (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) :
    welfareGap μ p π = ∑ x ∈ misclassified p π, μ.pmf x :=
  welfareGap_eq_sum μ p π

-- The fully informed policy is the unrestricted optimum and earns one.
example (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) :
    policyValue μ p π ≤ 1 :=
  (policyValue_le_informed μ p π).trans_eq (informedValue_eq_one μ p)

-- Exactness gap from Bo Cowgill's headline theorem: at least one atom.
example (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤) (rules : List (Rule ι))
    (hcov : Covers A offset rules) (hshort : 65536 * rules.length < xorDistance A p ^ 2)
    (d : Bool) (μ : FinDist (Bits n)) {m : ℝ} (hm : ∀ x, m ≤ μ.pmf x) :
    m ≤ welfareGap μ p (ruleListAction A offset rules d) :=
  minAtom_le_welfareGap A offset hp hspan rules hcov hshort d μ hm

-- Uniform client of the exactness gap.
example (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤) (rules : List (Rule ι))
    (hcov : Covers A offset rules) (hshort : 65536 * rules.length < xorDistance A p ^ 2)
    (d : Bool) :
    ((2 : ℝ) ^ n)⁻¹ ≤ welfareGap FinDist.uniform p (ruleListAction A offset rules d) :=
  inv_two_pow_le_welfareGap_uniform A offset hp hspan rules hcov hshort d

-- Coin-flip gap under uniformly distributed states.
example (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0) {ρ : ℕ}
    (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool) :
    (1727 / 4096 : ℝ) ≤ welfareGap FinDist.uniform p (ruleListAction A offset rules d) :=
  coinFlip_le_welfareGap_uniform A offset hp hρ rules hcov hshort d

-- Coin-flip gap under a full-support distribution with minimum atom `m`.
example (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0) {ρ : ℕ}
    (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool) (μ : FinDist (Bits n)) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ x, m ≤ μ.pmf x) :
    m * ((1727 / 4096 : ℝ) * 2 ^ n) ≤ welfareGap μ p (ruleListAction A offset rules d) :=
  coinFlip_minAtom_le_welfareGap A offset hp hρ rules hcov hshort d μ hm0 hm

-- The general share bound for lists with an explicit default.
example (A : ι → Bits n) {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rules : List (Rule ι)) (d : Bool) {s T : ℕ} (hs : 1 ≤ s) (hm : rules.length ≤ s ^ 2)
    (hT : 0 < T) (hTρ : T + T < ρ) :
    (Fintype.card (Bits n) : ℝ) * (1 / 2 - 5 * s / T - 1 / (T : ℝ) ^ 2) ≤
      ((misclassified p (AffineDecisionLists.evaluate A d rules)).card : ℝ) :=
  misclassified_fraction_of_default A hp hρ rules d hs hm hT hTρ

-- The regime is nonvacuous: 257 coordinate features put the all-ones parity at distance
-- 257, and a one-rule list sits inside `65536 L < ρ²`.
example : DistanceAtLeast (coordinateFeatures 257) (allOnes 257) 257 ∧
    65536 * (alwaysFalse (ι := Fin 257)).length < 257 ^ 2 :=
  ⟨coordinate_distance 257, fullSupport_premise_needed.1⟩

-- Dropped-premise control: the constant list misclassifies some state, yet its welfare gap
-- vanishes under a point mass on the origin.
example : ∃ x, ruleListAction (coordinateFeatures 257) 0 alwaysFalse false x ≠
      target (allOnes 257) x :=
  fullSupport_premise_needed.2.1

example : welfareGap (FinDist.pure 0) (allOnes 257)
    (ruleListAction (coordinateFeatures 257) 0 alwaysFalse false) = 0 :=
  fullSupport_premise_needed.2.2

-- The same control fails the full-support hypothesis of the exactness gap.
example : ¬ ∀ x : Bits 257, (2 : ℝ)⁻¹ ≤ (FinDist.pure (0 : Bits 257)).pmf x := by
  intro h
  obtain ⟨x, hx⟩ := fullSupport_premise_needed.2.1
  have hgap := (h x).trans (pmf_le_welfareGap _ _ _ hx)
  rw [fullSupport_premise_needed.2.2] at hgap
  norm_num at hgap

#print axioms welfareGap_eq_sum
#print axioms policyValue_le_informed
#print axioms exists_misclassified_of_covering
#print axioms exists_misclassified_of_distance
#print axioms minAtom_le_welfareGap
#print axioms inv_two_pow_le_welfareGap_uniform
#print axioms misclassified_fraction_of_default
#print axioms coinFlip_le_card_misclassified
#print axioms coinFlip_le_welfareGap_uniform
#print axioms coinFlip_minAtom_le_welfareGap
#print axioms coordinate_distance
#print axioms fullSupport_premise_needed

end MathEconLibTest.CompressedPolicyGap
