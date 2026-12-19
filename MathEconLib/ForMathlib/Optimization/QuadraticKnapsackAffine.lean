/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack

/-!
# Capped allocation with affine-quadratic costs

This file extends `QuadraticKnapsack` to the separable cost
`∑ k, (η k * (v k) ^ 2 + b k * v k)` with positive weights `η` and arbitrary real linear
coefficients `b`, minimized over allocations with `0 ≤ v k ≤ c k` and `∑ k, v k = X`. The
optimum clips at both ends: at a real multiplier `θ`, each coordinate takes
`min (c k) (max 0 ((θ - b k) / (2 * η k)))`, the amount at which its marginal cost
`2 * η k * v k + b k` equals `θ`, clipped below at zero and above at its cap.

## Main results

* `affineCost_sub_affineCost_eq`: an exact cost-gap identity. For allocations `v`, `w` with the
  same total and any `θ`, `w` costs
  `∑ k, η k * (w k - v k) ^ 2 + ∑ k, (2 * η k * v k + b k - θ) * (w k - v k)` more than `v`.
* `affine_term_nonneg`: at the doubly clipped allocation, every term of the second sum is
  nonnegative for `0 ≤ w k ≤ c k`, so the multiplier certifies optimality
  (`isAffineOptimal_clippedAffine`), and the identity gives the exact loss of any other allocation.
* `exists_multiplier_affine`: for nonnegative caps and `0 ≤ X ≤ ∑ k, c k`, some real `θ` makes the
  doubly clipped allocation meet the target (intermediate value theorem).
* `isAffineOptimal_iff`, `existsUnique_isAffineOptimal`: for nonnegative caps, an allocation is
  optimal iff it is the doubly clipped allocation at a multiplier at which it meets the target, and
  exactly one allocation is optimal whenever one is feasible. The multiplier need not be unique.
* `isAffineOptimal_zero`, `isAffineOptimal_cap`: the endpoint targets, where the feasible set is a
  single allocation.
* `isAffineOptimal_zero_iff`, `clippedAffine_zero_two_mul`: with `b = 0` the problem is the
  quadratic knapsack of `QuadraticKnapsack`, and the multipliers correspond by `θ = 2 * μ`.
* `affineCost_const`, `isAffineOptimal_const_iff`: a common per-unit charge `β` adds `β * X` to
  every feasible cost and leaves the optimum unchanged.

Labels range over any finite type, including an empty one, and caps may be zero.

## Reading as optimal execution

Selling a fixed order of `X` shares over periods `k`, risk-neutrally, with known linear
temporary-impact coefficients `η k`, known per-share charges `b k ≥ 0` (fees or spreads), and
participation caps `c k`, is this problem. A period whose charge exceeds the common marginal cost
stays unused. The worked example is `MathEconLibExamples/Optimization/LiquidationFees.lean`.

## References

Peter Brucker (1984), *An O(n) algorithm for quadratic knapsack problems*,
*Operations Research Letters* **3**, 163–166.
[DOI: 10.1016/0167-6377(84)90010-5](https://doi.org/10.1016/0167-6377(84)90010-5).

Robert Almgren and Neil Chriss (2001), *Optimal execution of portfolio transactions*,
*Journal of Risk* **3**(2), 5–39, §1.5.
[DOI: 10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041).
-/

@[expose] public noncomputable section

namespace QuadraticKnapsack

open Finset

variable {ι : Type*}

/-- The doubly clipped allocation at multiplier `θ`: each coordinate takes the amount
`(θ - b k) / (2 * η k)` at which its marginal cost `2 * η k * v k + b k` equals `θ`, clipped below
at `0` and above at its cap `c k`. -/
def clippedAffine (η b c : ι → ℝ) (θ : ℝ) : ι → ℝ :=
  fun k ↦ min (c k) (max 0 ((θ - b k) / (2 * η k)))

theorem clippedAffine_apply (η b c : ι → ℝ) (θ : ℝ) (k : ι) :
    clippedAffine η b c θ k = min (c k) (max 0 ((θ - b k) / (2 * η k))) := rfl

theorem clippedAffine_le_cap (η b c : ι → ℝ) (θ : ℝ) (k : ι) :
    clippedAffine η b c θ k ≤ c k :=
  min_le_left _ _

theorem clippedAffine_nonneg {η b c : ι → ℝ} {θ : ℝ} (hc : ∀ k, 0 ≤ c k) (k : ι) :
    0 ≤ clippedAffine η b c θ k :=
  le_min (hc k) (le_max_left _ _)

/-- With no linear term, the doubly clipped allocation at `2 * μ` is the clipped allocation at
`μ ≥ 0`. -/
theorem clippedAffine_zero_two_mul {η c : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k) (hμ : 0 ≤ μ) :
    clippedAffine η 0 c (2 * μ) = clipped η c μ := by
  funext k
  have hk : (2 * μ - (0 : ι → ℝ) k) / (2 * η k) = μ / η k := by
    have := (hη k).ne'
    rw [Pi.zero_apply, sub_zero]
    field_simp
  rw [clippedAffine_apply, clipped_apply, hk, max_eq_right (div_nonneg hμ (hη k).le)]

variable [Fintype ι]

/-- The separable affine-quadratic cost `∑ k, (η k * (v k) ^ 2 + b k * v k)`. -/
def affineCost (η b v : ι → ℝ) : ℝ := ∑ k, (η k * v k ^ 2 + b k * v k)

/-- An allocation is optimal for the affine-quadratic cost if it is feasible and minimizes the
cost on the feasible set. -/
def IsAffineOptimal (η b c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  IsFeasible c X v ∧ IsMinOn (affineCost η b) {w | IsFeasible c X w} v

theorem isAffineOptimal_iff_forall {η b c v : ι → ℝ} {X : ℝ} :
    IsAffineOptimal η b c X v ↔
      IsFeasible c X v ∧ ∀ w, IsFeasible c X w → affineCost η b v ≤ affineCost η b w := by
  rw [IsAffineOptimal, isMinOn_iff]
  rfl

/-- An optimal allocation costs no more than any feasible allocation. -/
theorem IsAffineOptimal.affineCost_le {η b c v w : ι → ℝ} {X : ℝ}
    (hv : IsAffineOptimal η b c X v) (hw : IsFeasible c X w) :
    affineCost η b v ≤ affineCost η b w :=
  (isAffineOptimal_iff_forall.mp hv).2 w hw

/-- With no linear term, the affine-quadratic cost is the quadratic cost. -/
theorem affineCost_zero (η v : ι → ℝ) : affineCost η 0 v = cost η v := by
  simp [affineCost, cost]

/-- A common per-unit charge `β` adds `β` times the total to the quadratic cost. -/
theorem affineCost_const (η v : ι → ℝ) (β : ℝ) :
    affineCost η (fun _ ↦ β) v = cost η v + β * ∑ k, v k := by
  rw [affineCost, cost, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Exact cost-gap identity.** For any `θ` and allocations `v`, `w` with the same total, the
extra cost of `w` over `v` splits into a weighted squared distance and a multiplier term. This is
pure algebra; the bounds enter only when the multiplier term is shown nonnegative. -/
theorem affineCost_sub_affineCost_eq (η b v w : ι → ℝ) (θ : ℝ)
    (hsum : ∑ k, w k = ∑ k, v k) :
    affineCost η b w - affineCost η b v =
      ∑ k, η k * (w k - v k) ^ 2 + ∑ k, (2 * η k * v k + b k - θ) * (w k - v k) := by
  have hzero : ∑ k, θ * (w k - v k) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self, mul_zero]
  have hcost : affineCost η b w - affineCost η b v =
      ∑ k, η k * (w k - v k) ^ 2 + ∑ k, (2 * η k * v k + b k - θ) * (w k - v k) +
        ∑ k, θ * (w k - v k) := by
    unfold affineCost
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcost, hzero, add_zero]

/-- One coordinate's multiplier term is nonnegative at the doubly clipped amount when
`0 ≤ w ≤ c`. At the lower bound both factors are nonnegative, at the upper bound both are
nonpositive, and in between the first factor vanishes. -/
theorem affine_term_nonneg {η b c θ w : ℝ} (hη : 0 < η) (hw₀ : 0 ≤ w) (hw : w ≤ c) :
    0 ≤ (2 * η * min c (max 0 ((θ - b) / (2 * η))) + b - θ) *
      (w - min c (max 0 ((θ - b) / (2 * η)))) := by
  have h2η : 0 < 2 * η := by linarith
  set t := (θ - b) / (2 * η) with ht
  have hcancel : 2 * η * t = θ - b := by rw [ht]; field_simp
  have hc : 0 ≤ c := hw₀.trans hw
  rcases le_total t 0 with h0 | h0
  · -- Lower bound: the allocation is `0` and the charge exceeds the multiplier.
    rw [max_eq_left h0, min_eq_right hc]
    have hθ : θ - b ≤ 0 := by
      have := mul_le_mul_of_nonneg_left h0 h2η.le
      rw [hcancel, mul_zero] at this
      exact this
    exact mul_nonneg (by linarith) (by linarith)
  · rw [max_eq_right h0]
    rcases le_total c t with hct | hct
    · -- Upper bound: the allocation is the cap and the marginal cost is below the multiplier.
      rw [min_eq_left hct]
      have hθ : 2 * η * c ≤ θ - b := by
        rw [← hcancel]
        exact mul_le_mul_of_nonneg_left hct h2η.le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · -- Interior: the marginal cost equals the multiplier.
      rw [min_eq_right hct, hcancel]
      have : θ - b + b - θ = 0 := by ring
      rw [this, zero_mul]

/-- The loss of an allocation between `0` and the caps, relative to the doubly clipped allocation
with the same total, is at least its weighted squared distance from that allocation. -/
theorem sum_sq_le_affineCost_sub {η b c w : ι → ℝ} {θ : ℝ} (hη : ∀ k, 0 < η k)
    (hw₀ : ∀ k, 0 ≤ w k) (hw : ∀ k, w k ≤ c k)
    (hsum : ∑ k, w k = ∑ k, clippedAffine η b c θ k) :
    ∑ k, η k * (w k - clippedAffine η b c θ k) ^ 2 ≤
      affineCost η b w - affineCost η b (clippedAffine η b c θ) := by
  rw [affineCost_sub_affineCost_eq η b (clippedAffine η b c θ) w θ hsum]
  have hterm : 0 ≤ ∑ k, (2 * η k * clippedAffine η b c θ k + b k - θ) *
      (w k - clippedAffine η b c θ k) :=
    Finset.sum_nonneg fun k _ ↦ affine_term_nonneg (hη k) (hw₀ k) (hw k)
  linarith

/-- The doubly clipped allocation is feasible as soon as it meets the target. -/
theorem isFeasible_clippedAffine {η b c : ι → ℝ} {θ X : ℝ} (hc : ∀ k, 0 ≤ c k)
    (hX : ∑ k, clippedAffine η b c θ k = X) :
    IsFeasible c X (clippedAffine η b c θ) :=
  ⟨clippedAffine_nonneg hc, clippedAffine_le_cap η b c θ, hX⟩

/-- **Certificate of optimality.** A real multiplier `θ` at which the doubly clipped allocation
sums to `X` certifies that this allocation is optimal. -/
theorem isAffineOptimal_clippedAffine {η b c : ι → ℝ} {θ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX : ∑ k, clippedAffine η b c θ k = X) :
    IsAffineOptimal η b c X (clippedAffine η b c θ) := by
  refine isAffineOptimal_iff_forall.mpr ⟨isFeasible_clippedAffine hc hX, fun w hw ↦ ?_⟩
  have h := sum_sq_le_affineCost_sub hη hw.1 hw.2.1 (hw.2.2.trans hX.symm)
  have hnonneg : 0 ≤ ∑ k, η k * (w k - clippedAffine η b c θ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _)
  linarith

/-- Any allocation between `0` and the caps with the same total that differs from the doubly
clipped allocation costs strictly more. -/
theorem affineCost_clippedAffine_lt {η b c w : ι → ℝ} {θ : ℝ} (hη : ∀ k, 0 < η k)
    (hw₀ : ∀ k, 0 ≤ w k) (hw : ∀ k, w k ≤ c k)
    (hsum : ∑ k, w k = ∑ k, clippedAffine η b c θ k) (hne : w ≠ clippedAffine η b c θ) :
    affineCost η b (clippedAffine η b c θ) < affineCost η b w := by
  have h := sum_sq_le_affineCost_sub hη hw₀ hw hsum
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ k, η k * (w k - clippedAffine η b c θ k) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hη k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  linarith

/-- **Existence of the multiplier.** If the caps are nonnegative and can absorb the target, some
real `θ` makes the doubly clipped allocation sum to `X`. -/
theorem exists_multiplier_affine {η b c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃ θ, ∑ k, clippedAffine η b c θ k = X := by
  set B := ∑ k, |b k| with hBdef
  set M := ∑ k, (|b k| + 2 * η k * c k) with hMdef
  have hbk : ∀ k, |b k| ≤ B := fun k ↦
    Finset.single_le_sum (f := fun j ↦ |b j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have hMk : ∀ k, |b k| + 2 * η k * c k ≤ M := fun k ↦
    Finset.single_le_sum (f := fun j ↦ |b j| + 2 * η j * c j)
      (fun j _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hη j]) (hc j)))
      (Finset.mem_univ k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hη k]) (hc k))
  have hcont : Continuous fun θ : ℝ ↦ ∑ k, clippedAffine η b c θ k :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.min
      (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have hlo : ∑ k, clippedAffine η b c (-B) k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have h2η : 0 < 2 * η k := by linarith [hη k]
      have hnum : -B - b k ≤ 0 := by linarith [hbk k, neg_abs_le (b k)]
      rw [clippedAffine_apply, max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum h2η.le),
        min_eq_right (hc k)]
  have hhi : ∑ k, clippedAffine η b c M k = ∑ k, c k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2η : 0 < 2 * η k := by linarith [hη k]
    have hck : c k ≤ (M - b k) / (2 * η k) := by
      rw [le_div_iff₀ h2η]
      linarith [hMk k, le_abs_self (b k), mul_comm (c k) (2 * η k)]
    rw [clippedAffine_apply, max_eq_right ((hc k).trans hck), min_eq_left hck]
  have hle : -B ≤ M := by linarith
  obtain ⟨θ, -, hθ⟩ :=
    intermediate_value_Icc hle hcont.continuousOn ⟨hlo.symm ▸ hX₀, hhi.symm ▸ hX⟩
  exact ⟨θ, hθ⟩

/-- **Characterization.** For nonnegative caps, an allocation is optimal iff it is the doubly
clipped allocation at some real multiplier at which it sums to `X`. No bounds on the target are
assumed: an optimal allocation is feasible, which forces `0 ≤ X ≤ ∑ k, c k`. -/
theorem isAffineOptimal_iff {η b c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) :
    IsAffineOptimal η b c X v ↔
      ∃ θ, ∑ k, clippedAffine η b c θ k = X ∧ v = clippedAffine η b c θ := by
  constructor
  · intro hv
    obtain ⟨-, hX₀, hX⟩ := exists_isFeasible_iff.mp ⟨v, hv.1⟩
    obtain ⟨θ, hθX⟩ := exists_multiplier_affine (b := b) hη hc hX₀ hX
    refine ⟨θ, hθX, ?_⟩
    by_contra hne
    have hlt := affineCost_clippedAffine_lt hη hv.1.1 hv.1.2.1 (hv.1.2.2.trans hθX.symm) hne
    have hle := hv.affineCost_le (isFeasible_clippedAffine hc hθX)
    linarith
  · rintro ⟨θ, hθX, rfl⟩
    exact isAffineOptimal_clippedAffine hη hc hθX

/-- **Existence and uniqueness.** When a feasible allocation exists, exactly one allocation is
optimal for the affine-quadratic cost. -/
theorem existsUnique_isAffineOptimal {η b c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃! v, IsAffineOptimal η b c X v := by
  obtain ⟨θ, hθX⟩ := exists_multiplier_affine (b := b) hη hc hX₀ hX
  refine ⟨clippedAffine η b c θ, isAffineOptimal_clippedAffine hη hc hθX, fun w hw ↦ ?_⟩
  by_contra hne
  have hlt := affineCost_clippedAffine_lt hη hw.1.1 hw.1.2.1 (hw.1.2.2.trans hθX.symm) hne
  have hle := hw.affineCost_le (isFeasible_clippedAffine hc hθX)
  linarith

/-- **Zero target.** The zero allocation is optimal for target `0`, being the only feasible
allocation. -/
theorem isAffineOptimal_zero (η b : ι → ℝ) {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) :
    IsAffineOptimal η b c 0 0 := by
  refine isAffineOptimal_iff_forall.mpr
    ⟨⟨fun _ ↦ le_rfl, hc, by simp⟩, fun w hw ↦ ?_⟩
  rw [hw.eq_zero]

/-- **Full capacity.** The caps are optimal for target `∑ k, c k`, being the only feasible
allocation. -/
theorem isAffineOptimal_cap (η b : ι → ℝ) {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) :
    IsAffineOptimal η b c (∑ k, c k) c := by
  refine isAffineOptimal_iff_forall.mpr ⟨⟨hc, fun _ ↦ le_rfl, rfl⟩, fun w hw ↦ ?_⟩
  rw [hw.eq_cap]

/-- **No linear term.** With `b = 0` the problem is the quadratic knapsack of
`QuadraticKnapsack`. -/
theorem isAffineOptimal_zero_iff {η c v : ι → ℝ} {X : ℝ} :
    IsAffineOptimal η 0 c X v ↔ IsOptimal η c X v := by
  rw [isAffineOptimal_iff_forall, isOptimal_iff_forall]
  simp only [affineCost_zero]

/-- **Common charge.** A per-unit charge that is the same in every coordinate adds `β * X` to every
feasible cost and leaves the optimal allocation unchanged. -/
theorem isAffineOptimal_const_iff {η c v : ι → ℝ} {X β : ℝ} :
    IsAffineOptimal η (fun _ ↦ β) c X v ↔ IsOptimal η c X v := by
  rw [isAffineOptimal_iff_forall, isOptimal_iff_forall]
  refine and_congr_right fun hv ↦ forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_
  rw [affineCost_const, affineCost_const, hv.2.2, hw.2.2, add_le_add_iff_right]

end QuadraticKnapsack
