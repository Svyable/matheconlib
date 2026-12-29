/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.IndexNumber.Bilateral
public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Tactic

/-!
# Transport bounds for price-index composition

The two bilateral price components are expectations of price relatives
under their respective base-price expenditure weights. A coupling
certifies the error caused by a change in basket composition, using
a supplied bound on relative-price variation along supported transport.
This is not an assertion about every price index or an estimate of inflation.

Uses Brian Quistorff's bilateral indices (MEL PR #619) and native FinDist.
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability

namespace MathEconLib.IndexNumber

variable {ι : Type*} [Fintype ι]

/-- Base-period expenditure shares are a probability law when prices and
quantities are nonnegative and total base expenditure is positive. -/
noncomputable def expenditureShares (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ht : 0 < expenditure p q) : FinDist ι :=
  ⟨fun i => p i * q i / expenditure p q,
    fun i => div_nonneg (mul_nonneg (hp i) (hq i)) ht.le, by
      rw [← Finset.sum_div]
      change expenditure p q / expenditure p q = 1
      exact div_self ht.ne'⟩

/-- The index is an expectation of price relatives, not quantity shares.
Strictly positive base prices are required for cancellation. -/
theorem expect_relative (p₀ p₁ q : ι → ℝ)
    (hp : ∀ i, 0 < p₀ i) (hq : ∀ i, 0 ≤ q i)
    (ht : 0 < expenditure p₀ q) :
    (expenditureShares p₀ q (fun i => (hp i).le) hq ht).expect
      (fun i => p₁ i / p₀ i) = expenditure p₁ q / expenditure p₀ q := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  calc
    _ = ∑ i, (p₁ i * q i) / expenditure p₀ q := by
      apply Finset.sum_congr rfl
      intro i _
      change p₀ i * q i / expenditure p₀ q * (p₁ i / p₀ i) =
        p₁ i * q i / expenditure p₀ q
      field_simp [ht.ne', (hp i).ne']
    _ = _ := by
      rw [← Finset.sum_div]
      rfl

variable [DecidableEq ι]

/-- For any supplied coupling of the two expenditure-share laws, the
Laspeyres–Paasche gap is bounded by the expected price-relative cost.
The pointwise variation bound is required only on positive-mass pairs. -/
theorem composition_gap_le (p₀ p₁ q₀ q₁ : ι → ℝ)
    (hp : ∀ i, 0 < p₀ i) (hq₀ : ∀ i, 0 ≤ q₀ i) (hq₁ : ∀ i, 0 ≤ q₁ i)
    (ht₀ : 0 < expenditure p₀ q₀) (ht₁ : 0 < expenditure p₀ q₁)
    (γ : FinDist (ι × ι)) (cost : ι × ι → ℝ)
    (h₀ : γ.map Prod.fst = expenditureShares p₀ q₀ (fun i => (hp i).le) hq₀ ht₀)
    (h₁ : γ.map Prod.snd = expenditureShares p₀ q₁ (fun i => (hp i).le) hq₁ ht₁)
    (hcost : ∀ z ∈ γ.support,
      |p₁ z.1 / p₀ z.1 - p₁ z.2 / p₀ z.2| ≤ cost z) :
    |priceLaspeyres p₀ p₁ q₀ q₁ - pricePaasche p₀ p₁ q₀ q₁| ≤ γ.expect cost := by
  have hL : priceLaspeyres p₀ p₁ q₀ q₁ =
      γ.expect (fun z => p₁ z.1 / p₀ z.1) := by
    change expenditure p₁ q₀ / expenditure p₀ q₀ = _
    rw [← expect_relative p₀ p₁ q₀ hp hq₀ ht₀, ← h₀, FinDist.expect_map]
    rfl
  have hP : pricePaasche p₀ p₁ q₀ q₁ =
      γ.expect (fun z => p₁ z.2 / p₀ z.2) := by
    change expenditure p₁ q₁ / expenditure p₀ q₁ = _
    rw [← expect_relative p₀ p₁ q₁ hp hq₁ ht₁, ← h₁, FinDist.expect_map]
    rfl
  rw [hL, hP, ← FinDist.expect_sub, abs_le]
  constructor
  · have h := γ.expect_mono_of_support (fun z => -cost z)
      (fun z => p₁ z.1 / p₀ z.1 - p₁ z.2 / p₀ z.2)
      (fun z hz => (abs_le.mp (hcost z hz)).1)
    have hn := γ.expect_smul (-1) cost
    change γ.expect (fun z => -1 * cost z) = -1 * γ.expect cost at hn
    simp only [neg_one_mul] at hn
    rwa [hn] at h
  · exact γ.expect_mono_of_support _ _ (fun z hz => (abs_le.mp (hcost z hz)).2)

/-- A Lipschitz price-relative bound gives a transport-distance tariff.
The supplied distance need not be a metric; only the pointwise inequality
on the actual coupling's support is used. -/
theorem composition_gap_le_lipschitz (p₀ p₁ q₀ q₁ : ι → ℝ)
    (hp : ∀ i, 0 < p₀ i) (hq₀ : ∀ i, 0 ≤ q₀ i) (hq₁ : ∀ i, 0 ≤ q₁ i)
    (ht₀ : 0 < expenditure p₀ q₀) (ht₁ : 0 < expenditure p₀ q₁)
    (γ : FinDist (ι × ι)) (dist : ι × ι → ℝ) (L : ℝ)
    (h₀ : γ.map Prod.fst = expenditureShares p₀ q₀ (fun i => (hp i).le) hq₀ ht₀)
    (h₁ : γ.map Prod.snd = expenditureShares p₀ q₁ (fun i => (hp i).le) hq₁ ht₁)
    (hLip : ∀ z ∈ γ.support,
      |p₁ z.1 / p₀ z.1 - p₁ z.2 / p₀ z.2| ≤ L * dist z) :
    |priceLaspeyres p₀ p₁ q₀ q₁ - pricePaasche p₀ p₁ q₀ q₁| ≤ L * γ.expect dist := by
  have h := composition_gap_le p₀ p₁ q₀ q₁ hp hq₀ hq₁ ht₀ ht₁ γ
    (fun z => L * dist z) h₀ h₁ hLip
  have he := γ.expect_smul L dist
  change γ.expect (fun z => L * dist z) = L * γ.expect dist at he
  rwa [he] at h

end MathEconLib.IndexNumber
