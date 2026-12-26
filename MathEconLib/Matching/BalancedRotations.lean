/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Marginals.Checks

/-!
# Balanced three-way rotation lotteries

A worker, a period and a project are three finite sets of the same size.
A deterministic rotation assigns one project to each worker in each period,
with every worker visiting each project exactly once and every period assigning
each project exactly once. These are Latin squares, using the carrier in
Emma Vine's prescribed-marginals development.

A lottery over complete rotations is an existing `FinDist`. Its marginal
assignment probabilities satisfy three families of unit line sums. Conversely,
Vine's even-order finite interior theorem guarantees exact realization near
the uniform array, with no asymptotic or approximate-feasibility premise.
The accompanying client checks a three-worker obstruction outside this region.

## References

* Emma Vine (2026), *Prescribing the marginals of a random Latin square*,
  Theorem 1.8(a) and the larger radius at the end of Section 5.
  <https://doi.org/10.5281/zenodo.25642089>.
  Lean source `emmavine/asymptotic-combinatorics`, pin
  `1c34ac9f98e24d4dc28f9fb3ab5b3979ed467dda`, under Apache-2.0;
  imports its finite Latin-square results and checks. This module does not
  formalize or claim the asymptotic theorems, incentives, or arbitrary capacities.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability Finset

namespace MathEconLib.Matching

variable {n : ℕ}

/-- Probability that worker i receives project k in period j in a lottery of
complete balanced rotations. -/
def rotationMarginal (d : FinDist (Marginals.LatinSquare n)) (i j k : Fin n) : ℝ :=
  ∑ L with L.1 i j = k, d.pmf L

theorem rotationMarginal_nonneg (d : FinDist (Marginals.LatinSquare n)) (i j k : Fin n) :
    0 ≤ rotationMarginal d i j k :=
  sum_nonneg fun L _ ↦ d.nonneg L

/-- All three balancing constraints are necessary. -/
theorem rotationMarginal_tristochastic (d : FinDist (Marginals.LatinSquare n)) :
    Marginals.Full.Tristochastic (rotationMarginal d) := by
  obtain ⟨h₁, h₂, h₃⟩ := Marginals.latin_necessary d.pmf d.sum_one
    (rotationMarginal d) (fun _ _ _ ↦ rfl)
  exact ⟨h₁, h₂, h₃⟩

/-- Translate the donor's normalized masses exactly into the existing FinDist
carrier; no second distribution structure or sampling approximation. -/
theorem exists_rotationLottery_iff_realizable (w : Fin n → Fin n → Fin n → ℝ) :
    (∃ d : FinDist (Marginals.LatinSquare n), ∀ i j k, rotationMarginal d i j k = w i j k) ↔
      Marginals.Full.Realizable w := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.pmf, d.nonneg, d.sum_one, hd⟩
  · rintro ⟨p, hp, hsum, hw⟩
    exact ⟨⟨p, hp, hsum⟩, hw⟩

/-- The explicit larger finite radius from Vine's proof: every such balanced
marginal table of even order has a lottery of complete feasible rotations. -/
theorem exists_rotationLottery_of_radius (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hbal : Marginals.Full.Tristochastic w)
    (hclose : ∀ i j k, |w i j k - 1 / n| ≤ (n : ℝ) ^ 2 / (8 * ((n : ℝ) - 1) ^ 3)) :
    ∃ d : FinDist (Marginals.LatinSquare n), ∀ i j k, rotationMarginal d i j k = w i j k :=
  (exists_rotationLottery_iff_realizable w).2
    (Marginals.latin_marginals_radius hn w hbal.symbol hbal.column hbal.row hclose)

/-- The advertised dimension-scaled bound of Theorem 1.8(a). -/
theorem exists_rotationLottery_of_near_uniform (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hbal : Marginals.Full.Tristochastic w) (hclose : ∀ i j k, |w i j k - 1 / n| ≤ 1 / (8 * n)) :
    ∃ d : FinDist (Marginals.LatinSquare n), ∀ i j k, rotationMarginal d i j k = w i j k :=
  (exists_rotationLottery_iff_realizable w).2
    (Marginals.latin_marginals hn w hbal.symbol hbal.column hbal.row hclose)

/-- In order two the larger radius is 1/2, so the local line constraints and
nonnegativity characterize exact realizability. -/
theorem exists_rotationLottery_two (w : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hbal : Marginals.Full.Tristochastic w) (hnonneg : ∀ i j k, 0 ≤ w i j k) :
    ∃ d : FinDist (Marginals.LatinSquare 2), ∀ i j k, rotationMarginal d i j k = w i j k := by
  apply exists_rotationLottery_of_radius (by decide) w hbal
  intro i j k
  have hle : w i j k ≤ 1 := by
    rw [← hbal.symbol i j]
    exact single_le_sum (fun t _ ↦ hnonneg i j t) (mem_univ k)
  norm_num [abs_le]
  constructor <;> linarith only [hle, hnonneg i j k]

/-- A positive-probability rotation cannot use an assignment whose reported
marginal is zero. This supports exact finite separation witnesses. -/
theorem pmf_le_rotationMarginal (d : FinDist (Marginals.LatinSquare n))
    (L : Marginals.LatinSquare n) (i j : Fin n) :
    d.pmf L ≤ rotationMarginal d i j (L.1 i j) :=
  single_le_sum (fun L' _ ↦ d.nonneg L') (by simp)

end MathEconLib.Matching
