/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal liquidation under participation caps

A trader sells `X` shares over finitely many trading periods `k : ι`. Selling `v k` shares in
period `k` costs `η k * (v k) ^ 2` in expected temporary impact (linear temporary impact with a
period-specific coefficient `η k > 0`, as in the risk-neutral case of Almgren and Chriss), and a
participation cap limits the period's sale to `c k` shares (for instance `c k = ρ * V k` for a
participation rate `ρ` and expected market volume `V k`). The schedule must sell exactly `X`.

The main results:

* `exists_isFeasibleSchedule_iff`: a feasible schedule exists iff every cap is nonnegative and
  `0 ≤ X ≤ ∑ k, c k`.
* `impactCost_sub_impactCost_eq`: an exact loss identity. If `v = clippedSchedule η c μ` for a
  shadow price `μ`, then any schedule `w` selling the same total costs
  `∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k)` more than `v`.
  Under the caps both sums are nonnegative, so the shadow price `μ` is a certificate of optimality
  (`isOptimalSchedule_clippedSchedule`) and the identity gives the exact loss of any other
  schedule.
* `isOptimalSchedule_iff`: when a feasible schedule exists, a schedule is optimal iff it is the
  clipped weighted allocation `k ↦ min (c k) (μ / η k)` for some shadow price `μ ≥ 0` at which it
  sells exactly `X`; `existsUnique_isOptimalSchedule` states existence and uniqueness.
* `IsOptimalSchedule.mul_eq_mul_of_lt_cap` and `IsOptimalSchedule.mul_le_mul_of_lt_cap`:
  an optimal schedule equalizes the marginal impact cost `η k * v k` across periods whose cap is
  slack, and capped periods have marginal cost at most that level.
* `not_isOptimalSchedule_const`: uniform slicing is not optimal when two periods with slack caps
  have different impact coefficients.
* `isOptimalSchedule_vwap`: when impact is inversely proportional to expected volume and the caps
  are a participation rate, the optimum is VWAP at a flat participation rate.

The optimum is the solution of a continuous quadratic knapsack problem, a known problem in convex
optimization; the clipped form is its water-filling solution. The module records the execution
reading, the exact loss identity, and the uniform-slicing test. Risk aversion (the
Almgren–Chriss variance term on remaining inventory) couples the periods and is not covered; nor
are permanent impact, transient impact, or price dynamics.

## References

Robert Almgren and Neil Chriss (2001), *Optimal execution of portfolio transactions*,
*Journal of Risk* **3**(2), 5–39.
[DOI: 10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041).

Peter Brucker (1984), *An O(n) algorithm for quadratic knapsack problems*,
*Operations Research Letters* **3**, 163–166.
[DOI: 10.1016/0167-6377(84)90010-5](https://doi.org/10.1016/0167-6377(84)90010-5).
-/

@[expose] public noncomputable section

namespace MathEconLib.Finance.ParticipationCaps

open Finset

variable {ι : Type*}

/-- The clipped weighted allocation at shadow price `μ`: each period sells `μ / η k`, the amount
at which its marginal impact cost `η k * v k` equals `μ`, clipped at its cap `c k`. -/
def clippedSchedule (η c : ι → ℝ) (μ : ℝ) : ι → ℝ := fun k ↦ min (c k) (μ / η k)

theorem clippedSchedule_apply (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clippedSchedule η c μ k = min (c k) (μ / η k) := rfl

theorem clippedSchedule_le_cap (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clippedSchedule η c μ k ≤ c k :=
  min_le_left _ _

theorem clippedSchedule_nonneg {η c : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hμ : 0 ≤ μ) (k : ι) : 0 ≤ clippedSchedule η c μ k :=
  le_min (hc k) (div_nonneg hμ (hη k).le)

variable [Fintype ι]

/-- Expected temporary-impact cost `∑ k, η k * (v k) ^ 2` of the schedule `v`. -/
def impactCost (η v : ι → ℝ) : ℝ := ∑ k, η k * v k ^ 2

/-- A schedule `v` is feasible for caps `c` and target `X` if it never buys, respects every
participation cap, and sells exactly `X` in total. -/
def IsFeasibleSchedule (c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ (∀ k, v k ≤ c k) ∧ ∑ k, v k = X

/-- A schedule is optimal if it is feasible and no feasible schedule has lower impact cost. -/
def IsOptimalSchedule (η c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  IsFeasibleSchedule c X v ∧ ∀ w, IsFeasibleSchedule c X w → impactCost η v ≤ impactCost η w

/-- The clipped allocation is feasible as soon as it sells the target. -/
theorem isFeasibleSchedule_clippedSchedule {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clippedSchedule η c μ k = X) :
    IsFeasibleSchedule c X (clippedSchedule η c μ) :=
  ⟨clippedSchedule_nonneg hη hc hμ, clippedSchedule_le_cap η c μ, hX⟩

/-- **Exact loss identity.** For any shadow price `μ` and schedules `v`, `w` with the same total,
the extra impact cost of `w` over `v` splits into a quadratic distance term and a multiplier
term. This is pure algebra; the caps enter only when both terms are shown nonnegative. -/
theorem impactCost_sub_impactCost_eq (η v w : ι → ℝ) (μ : ℝ)
    (hsum : ∑ k, w k = ∑ k, v k) :
    impactCost η w - impactCost η v =
      ∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k) := by
  have hzero : ∑ k, (v k - w k) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : ∑ k, (μ - η k * v k) * (v k - w k) =
      μ * ∑ k, (v k - w k) + ∑ k, η k * v k * (w k - v k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcost : impactCost η w - impactCost η v =
      ∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, η k * v k * (w k - v k) := by
    unfold impactCost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcost, hsplit, hzero, mul_zero, zero_add]

/-- One period's multiplier term is nonnegative when the period sells at most its cap. -/
theorem multiplier_term_nonneg {η c μ w : ℝ} (hη : 0 < η) (hw : w ≤ c) :
    0 ≤ (μ - η * min c (μ / η)) * (min c (μ / η) - w) := by
  rcases le_total c (μ / η) with h | h
  · rw [min_eq_left h]
    have hηc : η * c ≤ μ := by
      rw [le_div_iff₀ hη] at h
      linarith [mul_comm c η]
    exact mul_nonneg (by linarith) (by linarith)
  · have hcancel : η * (μ / η) = μ := by field_simp
    rw [min_eq_right h, hcancel, sub_self, zero_mul]

/-- The loss of a schedule that respects the caps, relative to the clipped allocation, is at least
its weighted squared distance from that allocation. -/
theorem sum_sq_le_impactCost_sub {η c w : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k)
    (hw : ∀ k, w k ≤ c k) (hsum : ∑ k, w k = ∑ k, clippedSchedule η c μ k) :
    ∑ k, η k * (w k - clippedSchedule η c μ k) ^ 2 ≤
      impactCost η w - impactCost η (clippedSchedule η c μ) := by
  rw [impactCost_sub_impactCost_eq η (clippedSchedule η c μ) w μ hsum]
  have hterm : 0 ≤ ∑ k, (μ - η k * clippedSchedule η c μ k) *
      (clippedSchedule η c μ k - w k) :=
    Finset.sum_nonneg fun k _ ↦ multiplier_term_nonneg (hη k) (hw k)
  linarith

/-- **Certificate of optimality.** A shadow price `μ ≥ 0` at which the clipped allocation sells
exactly `X` certifies that this allocation is optimal. -/
theorem isOptimalSchedule_clippedSchedule {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clippedSchedule η c μ k = X) :
    IsOptimalSchedule η c X (clippedSchedule η c μ) := by
  refine ⟨isFeasibleSchedule_clippedSchedule hη hc hμ hX, fun w hw ↦ ?_⟩
  have h := sum_sq_le_impactCost_sub hη hw.2.1 (hw.2.2.trans hX.symm)
  have hnonneg : 0 ≤ ∑ k, η k * (w k - clippedSchedule η c μ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _)
  linarith

/-- Any schedule that respects the caps, sells the same total, and differs from the clipped
allocation costs strictly more. -/
theorem impactCost_clippedSchedule_lt {η c w : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k)
    (hw : ∀ k, w k ≤ c k) (hsum : ∑ k, w k = ∑ k, clippedSchedule η c μ k)
    (hne : w ≠ clippedSchedule η c μ) :
    impactCost η (clippedSchedule η c μ) < impactCost η w := by
  have h := sum_sq_le_impactCost_sub hη hw hsum
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ k, η k * (w k - clippedSchedule η c μ k) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hη k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  linarith

/-- **Existence of the shadow price.** If the caps are nonnegative and can absorb the target, some
shadow price `μ ≥ 0` makes the clipped allocation sell exactly `X`. -/
theorem exists_shadowPrice {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃ μ, 0 ≤ μ ∧ ∑ k, clippedSchedule η c μ k = X := by
  set M := ∑ k, η k * c k with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (hc k)
  have hcont : Continuous fun μ : ℝ ↦ ∑ k, clippedSchedule η c μ k :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.min (continuous_id.div_const (η k))
  have h0 : ∑ k, clippedSchedule η c 0 k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [clippedSchedule_apply, zero_div, min_eq_right (hc k)]
  have hMval : ∑ k, clippedSchedule η c M k = ∑ k, c k := by
    refine Finset.sum_congr rfl fun k _ ↦ min_eq_left ?_
    rw [le_div_iff₀ (hη k)]
    have hle : η k * c k ≤ M :=
      Finset.single_le_sum (f := fun j ↦ η j * c j)
        (fun j _ ↦ mul_nonneg (hη j).le (hc j)) (Finset.mem_univ k)
    linarith [mul_comm (c k) (η k)]
  obtain ⟨μ, ⟨hμ₀, -⟩, hμ⟩ :=
    intermediate_value_Icc hM hcont.continuousOn ⟨h0.symm ▸ hX₀, hMval.symm ▸ hX⟩
  exact ⟨μ, hμ₀, hμ⟩

/-- **Feasibility.** A feasible schedule exists iff the caps are nonnegative and
`0 ≤ X ≤ ∑ k, c k`. -/
theorem exists_isFeasibleSchedule_iff {c : ι → ℝ} {X : ℝ} :
    (∃ v, IsFeasibleSchedule c X v) ↔ (∀ k, 0 ≤ c k) ∧ 0 ≤ X ∧ X ≤ ∑ k, c k := by
  constructor
  · rintro ⟨v, hv₀, hvc, hvX⟩
    refine ⟨fun k ↦ (hv₀ k).trans (hvc k), ?_, ?_⟩
    · rw [← hvX]
      exact Finset.sum_nonneg fun k _ ↦ hv₀ k
    · rw [← hvX]
      exact Finset.sum_le_sum fun k _ ↦ hvc k
  · rintro ⟨hc, hX₀, hX⟩
    obtain ⟨μ, hμ, hμX⟩ := exists_shadowPrice (η := fun _ ↦ 1) (fun _ ↦ one_pos) hc hX₀ hX
    exact ⟨_, isFeasibleSchedule_clippedSchedule (fun _ ↦ one_pos) hc hμ hμX⟩

/-- **Characterization.** When a feasible schedule exists, a schedule is optimal iff it is the
clipped weighted allocation at some shadow price `μ ≥ 0` at which it sells exactly `X`. -/
theorem isOptimalSchedule_iff {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    IsOptimalSchedule η c X v ↔
      ∃ μ, 0 ≤ μ ∧ ∑ k, clippedSchedule η c μ k = X ∧ v = clippedSchedule η c μ := by
  constructor
  · intro hv
    obtain ⟨μ, hμ, hμX⟩ := exists_shadowPrice hη hc hX₀ hX
    refine ⟨μ, hμ, hμX, ?_⟩
    by_contra hne
    have hlt := impactCost_clippedSchedule_lt hη hv.1.2.1 (hv.1.2.2.trans hμX.symm) hne
    have hle := hv.2 _ (isFeasibleSchedule_clippedSchedule hη hc hμ hμX)
    linarith
  · rintro ⟨μ, hμ, hμX, rfl⟩
    exact isOptimalSchedule_clippedSchedule hη hc hμ hμX

/-- **Existence and uniqueness.** When a feasible schedule exists, exactly one schedule is
optimal. -/
theorem existsUnique_isOptimalSchedule {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃! v, IsOptimalSchedule η c X v := by
  obtain ⟨μ, hμ, hμX⟩ := exists_shadowPrice hη hc hX₀ hX
  refine ⟨clippedSchedule η c μ, isOptimalSchedule_clippedSchedule hη hc hμ hμX, fun w hw ↦ ?_⟩
  by_contra hne
  have hlt := impactCost_clippedSchedule_lt hη hw.1.2.1 (hw.1.2.2.trans hμX.symm) hne
  have hle := hw.2 _ (isFeasibleSchedule_clippedSchedule hη hc hμ hμX)
  linarith

/-- In an optimal schedule, a period with a slack cap trades where its marginal impact cost
equals the shadow price. -/
theorem IsOptimalSchedule.exists_mul_eq {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) (hv : IsOptimalSchedule η c X v) :
    ∃ μ, 0 ≤ μ ∧ (∀ k, v k < c k → η k * v k = μ) ∧ ∀ k, η k * v k ≤ μ := by
  obtain ⟨μ, hμ, -, rfl⟩ := (isOptimalSchedule_iff hη hc hX₀ hX).mp hv
  refine ⟨μ, hμ, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have hmin : min (c k) (μ / η k) = μ / η k := by
      rcases min_choice (c k) (μ / η k) with h | h
      · exact absurd h (ne_of_lt hk)
      · exact h
    rw [clippedSchedule_apply, hmin, mul_div_assoc', mul_div_cancel_left₀ μ (hη k).ne']
  · rw [clippedSchedule_apply]
    calc η k * min (c k) (μ / η k) ≤ η k * (μ / η k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hη k).le
      _ = μ := by rw [mul_div_assoc', mul_div_cancel_left₀ μ (hη k).ne']

/-- An optimal schedule equalizes marginal impact cost `η k * v k` across periods whose cap is
slack. -/
theorem IsOptimalSchedule.mul_eq_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) (hv : IsOptimalSchedule η c X v)
    {i j : ι} (hi : v i < c i) (hj : v j < c j) : η i * v i = η j * v j := by
  obtain ⟨μ, -, hslack, -⟩ := hv.exists_mul_eq hη hc hX₀ hX
  rw [hslack i hi, hslack j hj]

/-- In an optimal schedule, no period has marginal impact cost above that of a period with a slack
cap; in particular, capped periods trade at marginal cost at most the shadow price. -/
theorem IsOptimalSchedule.mul_le_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ}
    (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k)
    (hv : IsOptimalSchedule η c X v) {i j : ι} (hi : v i < c i) :
    η j * v j ≤ η i * v i := by
  obtain ⟨μ, -, hslack, hle⟩ := hv.exists_mul_eq hη hc hX₀ hX
  rw [hslack i hi]
  exact hle j

/-- **Uniform slicing.** If two periods with slack caps have different impact coefficients, the
uniform schedule that sells `u > 0` every period is not optimal. -/
theorem not_isOptimalSchedule_const {η c : ι → ℝ} {X u : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) (hu : 0 < u) {i j : ι}
    (hi : u < c i) (hj : u < c j) (hij : η i ≠ η j) :
    ¬ IsOptimalSchedule η c X (fun _ ↦ u) := by
  intro hv
  have h := hv.mul_eq_mul_of_lt_cap hη hc hX₀ hX (i := i) (j := j) hi hj
  exact hij (mul_right_cancel₀ hu.ne' h)

/-- **Volume-proportional impact gives VWAP.** If impact is inversely proportional to expected
volume, `η k = a / V k`, and the cap is a participation rate, `c k = ρ * V k`, then the optimal
schedule trades the flat rate `X / ∑ j, V j` of each period's volume, and the cap never binds
below its feasibility limit. -/
theorem isOptimalSchedule_vwap [Nonempty ι] {V : ι → ℝ} {a ρ X : ℝ} (hV : ∀ k, 0 < V k)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hX₀ : 0 ≤ X) (hX : X ≤ ρ * ∑ k, V k) :
    IsOptimalSchedule (fun k ↦ a / V k) (fun k ↦ ρ * V k) X
      (fun k ↦ X / (∑ j, V j) * V k) := by
  have hS : 0 < ∑ j, V j := Finset.sum_pos (fun j _ ↦ hV j) Finset.univ_nonempty
  have hrate : X / ∑ j, V j ≤ ρ := by
    rw [div_le_iff₀ hS]
    linarith
  have heq : (fun k ↦ X / (∑ j, V j) * V k) =
      clippedSchedule (fun k ↦ a / V k) (fun k ↦ ρ * V k) (a * X / ∑ j, V j) := by
    funext k
    have hk : a * X / (∑ j, V j) / (a / V k) = X / (∑ j, V j) * V k := by
      have := (hV k).ne'
      have := ha.ne'
      have := hS.ne'
      field_simp
    rw [clippedSchedule_apply, hk,
      min_eq_right (mul_le_mul_of_nonneg_right hrate (hV k).le)]
  rw [heq]
  refine isOptimalSchedule_clippedSchedule (fun k ↦ div_pos ha (hV k))
    (fun k ↦ mul_nonneg hρ (hV k).le) (div_nonneg (mul_nonneg ha.le hX₀) hS.le) ?_
  rw [← heq]
  change ∑ k, X / (∑ j, V j) * V k = X
  rw [← Finset.mul_sum]
  have := hS.ne'
  field_simp

end MathEconLib.Finance.ParticipationCaps
