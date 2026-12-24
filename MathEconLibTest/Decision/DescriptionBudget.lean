/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public pins for description budgets and Kraft-budgeted model selection

Compile-time checks of the public statements in `MathEconLib.Decision.DescriptionLength`,
`MathEconLib.Decision.CompressedPolicyCodeLength`, `MathEconLib.Decision.KraftModelSelection`
and `MathEconLib.Decision.KraftModelSelectionHoeffding`, through the public umbrella only. The
last block audits the axioms of every named endpoint.
-/

open MeasureTheory ProbabilityTheory
open MathEconLib.Probability MathEconLib.Decision.DescriptionLength
open MathEconLib.Decision.CompressedPolicy MathEconLib.Decision.KraftModelSelection
open AffineDecisionLists (Bits Rule DistanceAtLeast)

namespace MathEconLibTest.DescriptionBudget

-- Shannon's bound for real lengths under Kraft.
example {α : Type} [Fintype α] {p ℓ : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hℓ : kraftSum ℓ ≤ 1) : entropyBits p ≤ ∑ a, p a * ℓ a :=
  entropyBits_le_mean_length hp hp1 hℓ

-- A literal message of `L` symbols costs at least `L · max 1 H(type)` bits.
example {α : Type} [Fintype α] [DecidableEq α] (c : α → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List α) :
    (xs.length : ℝ) * max 1 (entropyBits (typeOf xs)) ≤ messageLength c xs :=
  length_mul_max_le_messageLength c hc hdec xs

-- The integer floor does not transfer to ideal lengths.
example : ¬ ∀ ℓ : Unit → ℝ, kraftSum ℓ ≤ 1 →
    (([(), (), ()] : List Unit).length : ℝ) ≤ ([(), (), ()].map ℓ).sum := by
  intro h
  obtain ⟨ℓ, hK, -, hlt⟩ := ideal_length_below_symbol_count
  exact absurd (h ℓ hK.le) (not_le.mpr hlt)

-- Budget gap: a short literal description forces the coin-flip welfare gap.
example {ι R : Type} [Fintype R] {n : ℕ} (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ) (rule : R → Rule ι)
    (c : R → List Bool) (hdec : InformationTheory.IsUniquelyDecodable (Set.range c))
    (xs : List R) (hcov : Covers A offset (xs.map rule))
    (hbudget : 65536 * messageLength c xs < ρ ^ 2) (d : Bool) :
    (1727 / 4096 : ℝ) ≤ welfareGap FinDist.uniform p (ruleListAction A offset (xs.map rule) d) :=
  coinFlip_le_welfareGap_of_messageLength A offset hp hρ rule c hdec xs hcov hbudget d

-- Decodability is load-bearing: without it, an exact policy fits the budget.
example : ¬ ∀ (c : Bool → List Bool) (xs : List Bool),
    65536 * messageLength c xs < 1 ^ 2 → Covers oneBitFeature 0 (xs.map oneBitRule) →
    (1727 / 4096 : ℝ) ≤
      welfareGap FinDist.uniform oneBitTarget (ruleListAction oneBitFeature 0 (xs.map oneBitRule)
        false) := by
  intro h
  obtain ⟨-, -, hcov, hbudget, hgap⟩ := decodability_needed
  have := h _ _ hbudget hcov
  rw [hgap] at this
  norm_num at this

-- Regret with a Kraft-budgeted penalty, with literal code lengths.
example {M Ω : Type} [Fintype M] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : M → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) {δ : ℝ} (hδ : 0 ≤ δ)
    (R : M → ℝ) (Rhat : Ω → M → ℝ) (pen : M → ℝ)
    (htail : ∀ j, μ.real {ω | pen j < |Rhat ω j - R j|} ≤
      δ * (2 : ℝ) ^ (-((c j).length : ℝ)))
    (sel : Ω → M) (hsel : ∀ ω j, Rhat ω (sel ω) + pen (sel ω) ≤ Rhat ω j + pen j) :
    1 - δ ≤ μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i} :=
  one_sub_le_regret_event_literal μ c hc hdec hδ R Rhat pen htail sel hsel

-- Kraft is load-bearing for the confidence guarantee.
example : ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (ℓ R pen : Bool → ℝ)
    (Rhat : Unit → Bool → ℝ) (sel : Unit → Bool),
    1 < kraftSum ℓ ∧
    (∀ j, μ.real {ω | pen j < |Rhat ω j - R j|} ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-ℓ j)) ∧
    (∀ ω j, Rhat ω (sel ω) + pen (sel ω) ≤ Rhat ω j + pen j) ∧
    μ.real {ω | ∀ i, R (sel ω) ≤ R i + 2 * pen i} < 1 - 1 / 2 :=
  kraft_needed

#print axioms entropyBits_le_mean_length
#print axioms kraftSum_length_le_one
#print axioms messageCode_injective
#print axioms length_le_messageLength
#print axioms length_mul_entropyBits_le_messageLength
#print axioms length_mul_max_le_messageLength
#print axioms ideal_length_below_symbol_count
#print axioms coinFlip_le_welfareGap_of_messageLength
#print axioms coinFlip_le_welfareGap_of_entropy_budget
#print axioms coinFlip_minAtom_le_welfareGap_of_entropy_budget
#print axioms decodability_needed
#print axioms risk_le_of_deviation
#print axioms measureReal_iUnion_le_of_kraft
#print axioms one_sub_le_regret_event
#print axioms one_sub_le_regret_event_literal
#print axioms two_mul_exp_neg_radius
#print axioms kraft_needed
#print axioms measureReal_deviation_le
#print axioms one_sub_le_regret_event_hoeffding

end MathEconLibTest.DescriptionBudget
