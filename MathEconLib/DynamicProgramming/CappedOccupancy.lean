/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.OccupancySimulation
public import MathEconLib.DynamicProgramming.ReplayScoreRegret
public import MathEconLib.Probability.FinDist.GarblingKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Capped occupancy bound: averaged row error, saturated stage loss

The visitation-dominated occupancy bound
(`OccupancySimulation.abs_expect_sub_le_of_visitation_domination`) charges the
continuation range `1 / (1 - γ)` at every stage, giving
`κ * η̄ / (1 - γ) ^ 2` for the `μ`-averaged value loss, where
`η̄ = ∑ s, π s * rowTV (P s) (Q s)` is the `π`-averaged row error. That bound
is vacuous once `κ * η̄ > 1 - γ`: it exceeds the trivial value range
`1 / (1 - γ)`. This file replaces it by the capped series

  `∑' t, γ ^ t * min 1 ((t + 1) * κ * η̄)`,

the averaged form of the Lobel–Parr simulation argument. The overlap mass
between the two processes' visitation laws decays by at most `κ * η̄` per
stage (in `μ`-average, under visitation domination
`distIter (transition P next) μ t ≤ κ • π`), so the stage-`t` reward gap is
at most `(t + 1) * κ * η̄` on average; it is also at most `1`, the reward
range. Charging `min 1 ((t + 1) * κ * η̄)` per stage and discounting gives a
bound that saturates at `1 / (1 - γ)` instead of blowing up like
`(1 - γ) ^ (-2)`.

Two traps are pinned as controls:

* **Linear sharpness is dead past the cap.** When `κ * η̄ > 1 - γ` the
  linear bound `κ * η̄ / (1 - γ) ^ 2` exceeds the value range, so no example
  can saturate it; the capped series is the correct shape
  (`linear_bound_exceeds_cap`).
* **Averaged is not uniform.** The survival-product form
  `η / ((1 - γ) * (1 - γ + γ * η))` needs a *uniform* per-state row error
  `η`; an averaged budget `η̄` cannot be substituted
  (`OccupancySimulation.pi_average_insufficient`: averaged error `0`, loss
  `2`). What the averaged budget buys, under visitation domination, is
  exactly the capped series here.

Composing with the prior-joint score-regret budget
(`GarblingKernel.tv_joint_le_sqrt_of_regret`) gives
`η̄ ≤ √((∑ s, π s * Δ s) / c)`, hence the capped bound with
`κ * √((∑ s, π s * Δ s) / c)` in place of `κ * η̄`
(`abs_expect_sub_le_capped_of_scoreRegret`).

Labels: classical simulation-lemma composition (Lobel–Parr), no novelty
claim. Upstream submission is a separate decision.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.DynamicProgramming.CappedOccupancy

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.OccupancySimulation
open MathEconLib.DynamicProgramming.ReplaySimulation

/-- Capped discounted series: stage `t` charged
`min 1 ((t + 1) * a)`, discounted by `γ ^ t`. -/
noncomputable def cappedSeries (γ a : ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * min 1 ((t + 1 : ℝ) * a)

theorem summable_capped {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha : 0 ≤ a) :
    Summable fun t : ℕ => γ ^ t * min 1 ((t + 1 : ℝ) * a) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    (summable_geometric_of_lt_one hγ0 hγ1)
  · exact mul_nonneg (pow_nonneg hγ0 t)
      (le_min zero_le_one (mul_nonneg (by positivity) ha))
  · calc γ ^ t * min 1 ((t + 1 : ℝ) * a)
        ≤ γ ^ t * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hγ0 t)
      _ = γ ^ t := mul_one _

/-- The capped series saturates at the value range `1 / (1 - γ)`. -/
theorem cappedSeries_le {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha : 0 ≤ a) :
    cappedSeries γ a ≤ 1 / (1 - γ) := by
  have hsum := summable_capped hγ0 hγ1 ha
  have hgeom : Summable fun t : ℕ => γ ^ t :=
    summable_geometric_of_lt_one hγ0 hγ1
  calc cappedSeries γ a
      ≤ ∑' t : ℕ, γ ^ t := by
        refine hsum.tsum_le_tsum (fun t => ?_) hgeom
        have hmin : min 1 ((t + 1 : ℝ) * a) ≤ 1 := min_le_left _ _
        calc γ ^ t * min 1 ((t + 1 : ℝ) * a)
            ≤ γ ^ t * 1 :=
              mul_le_mul_of_nonneg_left hmin (pow_nonneg hγ0 t)
          _ = γ ^ t := mul_one _
    _ = 1 / (1 - γ) := by
        rw [tsum_geometric_of_lt_one hγ0 hγ1, one_div]

/-- **Falsifier control: linear bound exceeds the cap.** Once
`1 - γ < a`, the linear occupancy bound `a / (1 - γ) ^ 2` is larger
than the trivial value range `1 / (1 - γ)`, so linear-in-`a` sharpness is
impossible in that regime; the capped series is the right shape. -/
theorem linear_bound_exceeds_cap {γ a : ℝ} (hγ1 : γ < 1)
    (ha : 1 - γ < a) :
    1 / (1 - γ) < a / (1 - γ) ^ 2 := by
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  have h : (1 : ℝ) / (1 - γ) = (1 - γ) / (1 - γ) ^ 2 := by
    field_simp
  rw [h]
  exact div_lt_div_of_pos_right ha (pow_pos h1γ 2)


section Simulation

variable {S Ω : Type*} [Fintype S] [Fintype Ω] [DecidableEq S]

/-- Point mass at `s` as a plain function (initial law for `distIter`). -/
def pureLaw (s : S) : S → ℝ := fun y => if y = s then 1 else 0

/-- Overlap defect between the two processes started at `s`: half the `ℓ¹`
distance of their stage-`t` visitation laws. One minus this is the overlap
mass of a maximal coupling. -/
noncomputable def visitTV (P Q : S → FinDist Ω) (next : S → Ω → S) (t : ℕ)
    (s : S) : ℝ :=
  (∑ x, |distIter (transition P next) (pureLaw s) t x
    - distIter (transition Q next) (pureLaw s) t x|) / 2

/-- Expected one-stage reward at state `s` under outcome law `P s`. -/
noncomputable def stageReward (P : S → FinDist Ω) (r : S → Ω → ℝ) (s : S) : ℝ :=
  ∑ ω, P s ω * r s ω

omit [Fintype S] [DecidableEq S] in
theorem stageReward_mem_Icc (P : S → FinDist Ω) (r : S → Ω → ℝ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1) (s : S) :
    0 ≤ stageReward P r s ∧ stageReward P r s ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg ((P s).nonneg ω) (hr₀ s ω)
  · calc stageReward P r s ≤ ∑ ω, P s ω * 1 :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hr₁ s ω) ((P s).nonneg ω)
      _ = 1 := by simp

omit [DecidableEq S] in
/-- Expectation of a `[0,1]` payoff under two laws differs by at most half
their `ℓ¹` distance (shift by `1 / 2`, using equal total mass). -/
theorem abs_sum_sub_le_half_l1 {p q f : S → ℝ}
    (hp1 : ∑ s, p s = 1) (hq1 : ∑ s, q s = 1)
    (hf₀ : ∀ s, 0 ≤ f s) (hf₁ : ∀ s, f s ≤ 1) :
    |∑ s, p s * f s - ∑ s, q s * f s| ≤ (∑ s, |p s - q s|) / 2 := by
  have hshift : ∑ s, p s * f s - ∑ s, q s * f s
      = ∑ s, (p s - q s) * (f s - 1 / 2) := by
    have hzero : ∑ s, (p s - q s) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, hq1]
      norm_num
    calc ∑ s, p s * f s - ∑ s, q s * f s
        = ∑ s, (p s - q s) * f s := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, (p s - q s) * f s - ∑ s, (p s - q s) * (1 / 2 : ℝ) := by
          rw [hzero, sub_zero]
      _ = ∑ s, (p s - q s) * (f s - 1 / 2) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
  rw [hshift]
  calc |∑ s, (p s - q s) * (f s - 1 / 2)|
      ≤ ∑ s, |(p s - q s) * (f s - 1 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |p s - q s| / 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul]
        have hf : |f s - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hf₀ s, hf₁ s]
        calc |p s - q s| * |f s - 1 / 2|
            ≤ |p s - q s| * (1 / 2) :=
              mul_le_mul_of_nonneg_left hf (abs_nonneg _)
          _ = |p s - q s| / 2 := by ring
    _ = (∑ s, |p s - q s|) / 2 := by rw [Finset.sum_div]

/-- Data processing: pushing outcome laws through `next` does not increase
`ℓ¹` distance. -/
theorem transition_l1_le (P Q : S → FinDist Ω) (next : S → Ω → S) (x : S) :
    (∑ y, |transition P next x y - transition Q next x y|)
      ≤ 2 * rowTV (P x) (Q x) := by
  have hfib : ∀ y, |transition P next x y - transition Q next x y|
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => next x ω = y), |P x ω - Q x ω| := by
    intro y
    have h : transition P next x y - transition Q next x y
        = ∑ ω ∈ Finset.univ.filter (fun ω => next x ω = y), (P x ω - Q x ω) := by
      rw [transition, transition, ← Finset.sum_sub_distrib]
    rw [h]
    exact Finset.abs_sum_le_sum_abs _ _
  calc (∑ y, |transition P next x y - transition Q next x y|)
      ≤ ∑ y, ∑ ω ∈ Finset.univ.filter (fun ω => next x ω = y),
          |P x ω - Q x ω| :=
        Finset.sum_le_sum fun y _ => hfib y
    _ = ∑ ω, |P x ω - Q x ω| :=
        Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_univ (next x ω)) _
    _ = 2 * rowTV (P x) (Q x) := by
        rw [rowTV]; ring

omit [Fintype S] in
theorem transition_nonneg (P : S → FinDist Ω) (next : S → Ω → S) (x y : S) :
    0 ≤ transition P next x y :=
  Finset.sum_nonneg fun ω _ => (P x).nonneg ω

/-- Averaging pure-start visitation laws over the initial law recovers the
visitation law of the averaged start. -/
theorem distIter_pure_avg (T : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (x : S) :
    (∑ s, μ s * distIter T (pureLaw s) t x) = distIter T μ t x := by
  induction t generalizing x with
  | zero =>
      simp only [distIter_zero, pureLaw]
      have h : ∀ s : S, μ s * (if x = s then (1 : ℝ) else 0)
          = if s = x then μ s else 0 := by
        intro s
        by_cases hs : s = x
        · simp [hs]
        · simp [hs, Ne.symm hs]
      rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_ite_eq']
      simp
  | succ t ih =>
      rw [distIter_succ]
      calc (∑ s, μ s * distIter T (pureLaw s) (t + 1) x)
          = ∑ s, μ s * ∑ y, distIter T (pureLaw s) t y * T y x :=
            Finset.sum_congr rfl fun s _ => by rw [distIter_succ]
        _ = ∑ y, (∑ s, μ s * distIter T (pureLaw s) t y) * T y x := by
            rw [Finset.sum_congr rfl (g := fun s => ∑ y,
              μ s * (distIter T (pureLaw s) t y * T y x))
              (fun s _ => Finset.mul_sum ..), Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ y, distIter T μ t y * T y x :=
            Finset.sum_congr rfl fun y _ => by rw [ih y]

omit [DecidableEq S] in
/-- Shifting the start of the visitation iteration by one stage. -/
theorem distIter_shift (T : S → S → ℝ) (ν : S → ℝ) (t : ℕ) :
    distIter T ν (t + 1) = distIter T (distIter T ν 1) t := by
  induction t generalizing ν with
  | zero => rfl
  | succ t ih =>
      funext x
      rw [distIter_succ, distIter_succ, ← ih ν]


/-- Averaged Bellman equation against an arbitrary initial law `ν`. -/
theorem expect_bellman (P : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ : ℝ} {V : S → ℝ}
    (hV : IsDiscountedValue P r next γ V) (ν : S → ℝ) :
    (∑ s, ν s * V s) = (∑ s, ν s * stageReward P r s)
      + γ * ∑ y, distIter (transition P next) ν 1 y * V y := by
  have hcont : (∑ y, distIter (transition P next) ν 1 y * V y)
      = ∑ s, ∑ ω, ν s * (P s ω * V (next s ω)) := by
    calc (∑ y, distIter (transition P next) ν 1 y * V y)
        = ∑ y, (∑ s, ν s * transition P next s y) * V y :=
          Finset.sum_congr rfl fun y _ => by rw [distIter_succ]; simp only [distIter_zero]
      _ = ∑ s, ∑ y, ν s * (transition P next s y * V y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ s, ∑ ω, ν s * (P s ω * V (next s ω)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          calc (∑ y, ν s * (transition P next s y * V y))
              = ∑ y, ∑ ω ∈ Finset.univ.filter (fun ω => next s ω = y),
                  ν s * (P s ω * V (next s ω)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [transition, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω hω => ?_
                rw [Finset.mem_filter] at hω
                rw [hω.2]
            _ = ∑ ω, ν s * (P s ω * V (next s ω)) :=
                Finset.sum_fiberwise_of_maps_to
                  (fun ω _ => Finset.mem_univ (next s ω)) _
  rw [hcont, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hV s, stageReward, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Finite-horizon decomposition of the `ν`-averaged value into discounted
stage rewards plus a discounted tail. -/
theorem expect_horizon (P : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ : ℝ} {V : S → ℝ}
    (hV : IsDiscountedValue P r next γ V) (N : ℕ) (ν : S → ℝ) :
    (∑ s, ν s * V s)
      = (∑ t ∈ Finset.range N, γ ^ t
          * ∑ s, distIter (transition P next) ν t s * stageReward P r s)
        + γ ^ N * ∑ s, distIter (transition P next) ν N s * V s := by
  induction N generalizing ν with
  | zero => simp [distIter_zero]
  | succ N ih =>
      rw [expect_bellman P r next hV ν, ih (distIter (transition P next) ν 1),
        Finset.sum_range_succ']
      have hshift : ∀ t : ℕ, distIter (transition P next)
            (distIter (transition P next) ν 1) t
          = distIter (transition P next) ν (t + 1) :=
        fun t => (distIter_shift _ ν t).symm
      rw [Finset.sum_congr rfl (g := fun t => γ ^ t
          * ∑ s, distIter (transition P next) ν (t + 1) s * stageReward P r s)
        (fun t _ => by rw [hshift t]), hshift N]
      simp only [pow_zero, one_mul, distIter_zero]
      have hsum : γ * (∑ t ∈ Finset.range N, γ ^ t
            * ∑ s, distIter (transition P next) ν (t + 1) s * stageReward P r s)
          = ∑ t ∈ Finset.range N, γ ^ (t + 1)
            * ∑ s, distIter (transition P next) ν (t + 1) s * stageReward P r s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
      have htail : γ * (γ ^ N
            * ∑ s, distIter (transition P next) ν (N + 1) s * V s)
          = γ ^ (N + 1)
            * ∑ s, distIter (transition P next) ν (N + 1) s * V s := by
        rw [pow_succ']; ring
      linear_combination hsum + htail

/-- **Overlap-mass decay.** The visitation-law defect grows by at most the
rich process's current row error: maximal coupling loses at most that much
overlap per stage. -/
theorem visitTV_succ_le (P Q : S → FinDist Ω) (next : S → Ω → S) (t : ℕ)
    (s : S) :
    visitTV P Q next (t + 1) s ≤ visitTV P Q next t s
      + ∑ x, distIter (transition P next) (pureLaw s) t x * rowTV (P x) (Q x) := by
  set p : S → ℝ := distIter (transition P next) (pureLaw s) t with hp
  set q : S → ℝ := distIter (transition Q next) (pureLaw s) t with hq
  have hp0 : ∀ x, 0 ≤ p x := fun x =>
    distIter_nonneg (fun a b => transition_nonneg P next a b)
      (fun y => by unfold pureLaw; split <;> norm_num) t x
  have hdecomp : ∀ y, distIter (transition P next) (pureLaw s) (t + 1) y
        - distIter (transition Q next) (pureLaw s) (t + 1) y
      = (∑ x, p x * (transition P next x y - transition Q next x y))
        + ∑ x, (p x - q x) * transition Q next x y := by
    intro y
    rw [distIter_succ, distIter_succ, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL1 : (∑ y, |distIter (transition P next) (pureLaw s) (t + 1) y
        - distIter (transition Q next) (pureLaw s) (t + 1) y|)
      ≤ (∑ x, |p x - q x|)
        + 2 * ∑ x, p x * rowTV (P x) (Q x) := by
    calc (∑ y, |distIter (transition P next) (pureLaw s) (t + 1) y
            - distIter (transition Q next) (pureLaw s) (t + 1) y|)
        ≤ (∑ y, |∑ x, p x * (transition P next x y - transition Q next x y)|)
          + ∑ y, |∑ x, (p x - q x) * transition Q next x y| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun y _ => by
            rw [hdecomp y]; exact abs_add_le _ _
      _ ≤ (∑ x, p x * (2 * rowTV (P x) (Q x))) + ∑ x, |p x - q x| := by
          refine add_le_add ?_ ?_
          · calc (∑ y, |∑ x, p x * (transition P next x y
                    - transition Q next x y)|)
                ≤ ∑ y, ∑ x, |p x * (transition P next x y
                    - transition Q next x y)| :=
                  Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
              _ = ∑ x, ∑ y, p x * |transition P next x y
                    - transition Q next x y| := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  exact Finset.sum_congr rfl fun y _ => by
                    rw [abs_mul, abs_of_nonneg (hp0 x)]
              _ ≤ ∑ x, p x * (2 * rowTV (P x) (Q x)) := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  rw [← Finset.mul_sum]
                  exact mul_le_mul_of_nonneg_left
                    (transition_l1_le P Q next x) (hp0 x)
          · calc (∑ y, |∑ x, (p x - q x) * transition Q next x y|)
                ≤ ∑ y, ∑ x, |(p x - q x) * transition Q next x y| :=
                  Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
              _ = ∑ x, |p x - q x| := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  calc (∑ y, |(p x - q x) * transition Q next x y|)
                      = ∑ y, |p x - q x| * transition Q next x y :=
                        Finset.sum_congr rfl fun y _ => by
                          rw [abs_mul, abs_of_nonneg
                            (transition_nonneg Q next x y)]
                    _ = |p x - q x| := by
                        rw [← Finset.mul_sum, transition_sum, mul_one]
      _ = (∑ x, |p x - q x|) + 2 * ∑ x, p x * rowTV (P x) (Q x) := by
          rw [Finset.mul_sum, add_comm]
          refine congrArg _ ?_
          exact Finset.sum_congr rfl fun x _ => by ring
  unfold visitTV
  have := hL1
  simp only [hp] at this ⊢
  linarith [this]


/-- Stage-`t` reward gap between the processes started at `s`. -/
noncomputable def stageGap (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) (t : ℕ) (s : S) : ℝ :=
  |∑ x, distIter (transition P next) (pureLaw s) t x * stageReward P r x
    - ∑ x, distIter (transition Q next) (pureLaw s) t x * stageReward Q r x|

theorem pureLaw_sum (s : S) : ∑ y, pureLaw s y = 1 := by
  simp [pureLaw]

omit [Fintype S] in
theorem pureLaw_nonneg (s y : S) : 0 ≤ pureLaw s y := by
  unfold pureLaw; split <;> norm_num

theorem stageGap_le_one (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (t : ℕ) (s : S) : stageGap P Q r next t s ≤ 1 := by
  have hmem : ∀ (R : S → FinDist Ω),
      0 ≤ ∑ x, distIter (transition R next) (pureLaw s) t x * stageReward R r x
      ∧ ∑ x, distIter (transition R next) (pureLaw s) t x * stageReward R r x
        ≤ 1 := by
    intro R
    have h0 : ∀ x, 0 ≤ distIter (transition R next) (pureLaw s) t x :=
      fun x => distIter_nonneg (fun a b => transition_nonneg R next a b)
        (pureLaw_nonneg s) t x
    constructor
    · exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (h0 x) (stageReward_mem_Icc R r hr₀ hr₁ x).1
    · calc (∑ x, distIter (transition R next) (pureLaw s) t x
              * stageReward R r x)
          ≤ ∑ x, distIter (transition R next) (pureLaw s) t x * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (stageReward_mem_Icc R r hr₀ hr₁ x).2 (h0 x)
        _ = 1 := by
            simp only [mul_one]
            exact distIter_sum (fun x => transition_sum R next x)
              (pureLaw_sum s) t
  unfold stageGap
  rw [abs_le]
  constructor <;> linarith [(hmem P).1, (hmem P).2, (hmem Q).1, (hmem Q).2]

/-- Stage gap charged to overlap defect plus current row error. -/
theorem stageGap_le (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (t : ℕ) (s : S) :
    stageGap P Q r next t s ≤ visitTV P Q next t s
      + ∑ x, distIter (transition P next) (pureLaw s) t x * rowTV (P x) (Q x) := by
  set p : S → ℝ := distIter (transition P next) (pureLaw s) t with hp
  set q : S → ℝ := distIter (transition Q next) (pureLaw s) t with hq
  have hp0 : ∀ x, 0 ≤ p x := fun x =>
    distIter_nonneg (fun a b => transition_nonneg P next a b)
      (pureLaw_nonneg s) t x
  have hp1 : ∑ x, p x = 1 :=
    distIter_sum (fun x => transition_sum P next x) (pureLaw_sum s) t
  have hq1 : ∑ x, q x = 1 :=
    distIter_sum (fun x => transition_sum Q next x) (pureLaw_sum s) t
  have hdecomp : (∑ x, p x * stageReward P r x)
        - ∑ x, q x * stageReward Q r x
      = ((∑ x, p x * stageReward Q r x) - ∑ x, q x * stageReward Q r x)
        + ∑ x, p x * (stageReward P r x - stageReward Q r x) := by
    have h : (∑ x, p x * (stageReward P r x - stageReward Q r x))
        = (∑ x, p x * stageReward P r x) - ∑ x, p x * stageReward Q r x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h]; abel
  unfold stageGap visitTV
  simp only [hp]
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_sum_sub_le_half_l1 hp1 hq1
      (fun x => (stageReward_mem_Icc Q r hr₀ hr₁ x).1)
      (fun x => (stageReward_mem_Icc Q r hr₀ hr₁ x).2)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (hp0 x)]
    have hrew : |stageReward P r x - stageReward Q r x| ≤ rowTV (P x) (Q x) := by
      have h := abs_expect_sub_le_rowTV_mul (P x) (Q x) (r x) (hr₀ x) (hr₁ x)
      simpa [stageReward] using h
    exact mul_le_mul_of_nonneg_left hrew (hp0 x)

/-- **Capped occupancy bound.** Under visitation domination
`distIter (transition P next) μ t ≤ κ • π`, the `μ`-averaged value loss is
at most the capped series in `κ * η̄`, where
`η̄ = ∑ s, π s * rowTV (P s) (Q s)` is the `π`-averaged row error. This
replaces the linear `κ * η̄ / (1 - γ) ^ 2` occupancy bound: stage `t` is
charged `min 1 ((t + 1) * κ * η̄)`, so the bound saturates at
`1 / (1 - γ)` (`cappedSeries_le`) instead of exceeding the value range
(`linear_bound_exceeds_cap`). -/
theorem abs_expect_sub_le_capped_of_visitation_domination
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hκ : 0 ≤ κ)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s|
      ≤ cappedSeries γ (κ * ∑ s, π s * rowTV (P s) (Q s)) := by
  set a : ℝ := κ * ∑ s, π s * rowTV (P s) (Q s) with ha
  have hη : 0 ≤ ∑ s, π s * rowTV (P s) (Q s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (π.nonneg s) (rowTV_nonneg _ _)
  have ha0 : 0 ≤ a := mul_nonneg hκ hη
  -- Per-stage row charge in `μ`-average is at most `a`.
  have hcharge : ∀ t : ℕ,
      (∑ s, μ s * ∑ x, distIter (transition P next) (pureLaw s) t x
          * rowTV (P x) (Q x)) ≤ a := by
    intro t
    calc (∑ s, μ s * ∑ x, distIter (transition P next) (pureLaw s) t x
            * rowTV (P x) (Q x))
        = ∑ x, distIter (transition P next) (fun s => μ s) t x
            * rowTV (P x) (Q x) := by
          rw [Finset.sum_congr rfl (g := fun s => ∑ x, μ s
              * (distIter (transition P next) (pureLaw s) t x
                * rowTV (P x) (Q x))) (fun s _ => Finset.mul_sum ..),
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_congr rfl (g := fun s =>
              (μ s * distIter (transition P next) (pureLaw s) t x)
                * rowTV (P x) (Q x)) (fun s _ => by ring),
            ← Finset.sum_mul, distIter_pure_avg]
      _ ≤ a := by
          rw [ha, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          calc distIter (transition P next) (fun s => μ s) t x
                * rowTV (P x) (Q x)
              ≤ (κ * π x) * rowTV (P x) (Q x) :=
                mul_le_mul_of_nonneg_right (hdom t x) (rowTV_nonneg _ _)
            _ = κ * (π x * rowTV (P x) (Q x)) := by ring
  -- Averaged overlap defect grows by at most `a` per stage.
  have hTV : ∀ t : ℕ, (∑ s, μ s * visitTV P Q next t s) ≤ t * a := by
    intro t
    induction t with
    | zero =>
        simp [visitTV, distIter_zero]
    | succ t ih =>
        calc (∑ s, μ s * visitTV P Q next (t + 1) s)
            ≤ (∑ s, μ s * visitTV P Q next t s) + a := by
              calc (∑ s, μ s * visitTV P Q next (t + 1) s)
                  ≤ ∑ s, μ s * (visitTV P Q next t s
                      + ∑ x, distIter (transition P next) (pureLaw s) t x
                        * rowTV (P x) (Q x)) :=
                    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                      (visitTV_succ_le P Q next t s) (μ.nonneg s)
                _ = (∑ s, μ s * visitTV P Q next t s)
                    + ∑ s, μ s * ∑ x,
                        distIter (transition P next) (pureLaw s) t x
                          * rowTV (P x) (Q x) := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun s _ => by ring
                _ ≤ (∑ s, μ s * visitTV P Q next t s) + a :=
                    add_le_add le_rfl (hcharge t)
          _ ≤ t * a + a := by linarith [ih]
          _ = (t + 1 : ℕ) * a := by push_cast; ring
  -- Averaged stage gap is capped.
  have hstage : ∀ t : ℕ, (∑ s, μ s * stageGap P Q r next t s)
      ≤ min 1 ((t + 1 : ℝ) * a) := by
    intro t
    refine le_min ?_ ?_
    · calc (∑ s, μ s * stageGap P Q r next t s)
          ≤ ∑ s, μ s * 1 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (stageGap_le_one P Q r next hr₀ hr₁ t s) (μ.nonneg s)
        _ = 1 := by simp
    · calc (∑ s, μ s * stageGap P Q r next t s)
          ≤ (∑ s, μ s * visitTV P Q next t s) + a := by
            calc (∑ s, μ s * stageGap P Q r next t s)
                ≤ ∑ s, μ s * (visitTV P Q next t s
                    + ∑ x, distIter (transition P next) (pureLaw s) t x
                      * rowTV (P x) (Q x)) :=
                  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                    (stageGap_le P Q r next hr₀ hr₁ t s) (μ.nonneg s)
              _ = (∑ s, μ s * visitTV P Q next t s)
                  + ∑ s, μ s * ∑ x,
                      distIter (transition P next) (pureLaw s) t x
                        * rowTV (P x) (Q x) := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun s _ => by ring
              _ ≤ (∑ s, μ s * visitTV P Q next t s) + a :=
                  add_le_add le_rfl (hcharge t)
        _ ≤ t * a + a := by linarith [hTV t]
        _ = (t + 1 : ℝ) * a := by ring
  -- Finite-horizon bound, then let the horizon tend to infinity.
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  have hfin : ∀ N : ℕ, (∑ s, μ s * |VP s - VQ s|)
      ≤ (∑ t ∈ Finset.range N, γ ^ t * min 1 ((t + 1 : ℝ) * a))
        + γ ^ N / (1 - γ) := by
    intro N
    have hpoint : ∀ s : S, |VP s - VQ s|
        ≤ (∑ t ∈ Finset.range N, γ ^ t * stageGap P Q r next t s)
          + γ ^ N / (1 - γ) := by
      intro s
      have hVP := expect_horizon P r next hP N (pureLaw s)
      have hVQ := expect_horizon Q r next hQ N (pureLaw s)
      have hμV : ∀ (R : S → FinDist Ω) (V : S → ℝ),
          (∑ x, pureLaw s x * V x) = V s := by
        intro R V
        simp [pureLaw]
      rw [hμV P VP] at hVP
      rw [hμV Q VQ] at hVQ
      have htail : ∀ (R : S → FinDist Ω) (V : S → ℝ),
          IsDiscountedValue R r next γ V →
          0 ≤ ∑ x, distIter (transition R next) (pureLaw s) N x * V x
          ∧ ∑ x, distIter (transition R next) (pureLaw s) N x * V x
            ≤ 1 / (1 - γ) := by
        intro R V hV
        have h0 : ∀ x, 0 ≤ distIter (transition R next) (pureLaw s) N x :=
          fun x => distIter_nonneg (fun a b => transition_nonneg R next a b)
            (pureLaw_nonneg s) N x
        have hI := hV.mem_Icc hr₀ hr₁ hγ0 hγ1
        constructor
        · exact Finset.sum_nonneg fun x _ =>
            mul_nonneg (h0 x) (hI x).1
        · calc (∑ x, distIter (transition R next) (pureLaw s) N x * V x)
              ≤ ∑ x, distIter (transition R next) (pureLaw s) N x
                  * (1 / (1 - γ)) :=
                Finset.sum_le_sum fun x _ =>
                  mul_le_mul_of_nonneg_left (hI x).2 (h0 x)
            _ = 1 / (1 - γ) := by
                rw [← Finset.sum_mul,
                  distIter_sum (fun x => transition_sum R next x)
                    (pureLaw_sum s) N, one_mul]
      have hdiff : VP s - VQ s
          = (∑ t ∈ Finset.range N, γ ^ t
              * ((∑ x, distIter (transition P next) (pureLaw s) t x
                    * stageReward P r x)
                - ∑ x, distIter (transition Q next) (pureLaw s) t x
                    * stageReward Q r x))
            + γ ^ N * ((∑ x, distIter (transition P next) (pureLaw s) N x
                    * VP x)
                - ∑ x, distIter (transition Q next) (pureLaw s) N x * VQ x) := by
        have hsum : (∑ t ∈ Finset.range N, γ ^ t
              * ((∑ x, distIter (transition P next) (pureLaw s) t x
                    * stageReward P r x)
                - ∑ x, distIter (transition Q next) (pureLaw s) t x
                    * stageReward Q r x))
            = (∑ t ∈ Finset.range N, γ ^ t
                * ∑ x, distIter (transition P next) (pureLaw s) t x
                    * stageReward P r x)
              - ∑ t ∈ Finset.range N, γ ^ t
                * ∑ x, distIter (transition Q next) (pureLaw s) t x
                    * stageReward Q r x := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        linear_combination hVP - hVQ - hsum
      rw [hdiff]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun t _ => by
          rw [abs_mul, abs_pow, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left le_rfl (pow_nonneg hγ0 t)
      · rw [abs_mul, abs_pow, abs_of_nonneg hγ0]
        have hP' := htail P VP hP
        have hQ' := htail Q VQ hQ
        have habs : |(∑ x, distIter (transition P next) (pureLaw s) N x * VP x)
              - ∑ x, distIter (transition Q next) (pureLaw s) N x * VQ x|
            ≤ 1 / (1 - γ) := by
          rw [abs_le]
          constructor <;> linarith [hP'.1, hP'.2, hQ'.1, hQ'.2,
            div_nonneg zero_le_one h1γ.le]
        calc γ ^ N * |(∑ x, distIter (transition P next) (pureLaw s) N x * VP x)
                - ∑ x, distIter (transition Q next) (pureLaw s) N x * VQ x|
            ≤ γ ^ N * (1 / (1 - γ)) :=
              mul_le_mul_of_nonneg_left habs (pow_nonneg hγ0 N)
          _ = γ ^ N / (1 - γ) := by rw [mul_one_div]
    calc (∑ s, μ s * |VP s - VQ s|)
        ≤ ∑ s, μ s * ((∑ t ∈ Finset.range N, γ ^ t * stageGap P Q r next t s)
            + γ ^ N / (1 - γ)) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hpoint s) (μ.nonneg s)
      _ = (∑ t ∈ Finset.range N, γ ^ t
              * ∑ s, μ s * stageGap P Q r next t s)
            + γ ^ N / (1 - γ) := by
          rw [Finset.sum_congr rfl (g := fun s =>
              μ s * (∑ t ∈ Finset.range N, γ ^ t * stageGap P Q r next t s)
                + μ s * (γ ^ N / (1 - γ))) (fun s _ => by ring),
            Finset.sum_add_distrib, ← Finset.sum_mul]
          have hμ1 : (∑ i, μ i) = 1 := μ.sum_one
          rw [hμ1, one_mul,
            Finset.sum_congr rfl (g := fun x => ∑ t ∈ Finset.range N,
              μ x * (γ ^ t * stageGap P Q r next t x))
              (fun x _ => Finset.mul_sum ..), Finset.sum_comm]
          refine congrArg₂ _ ?_ rfl
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (∑ t ∈ Finset.range N, γ ^ t * min 1 ((t + 1 : ℝ) * a))
            + γ ^ N / (1 - γ) := by
          refine add_le_add ?_ le_rfl
          exact Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (hstage t) (pow_nonneg hγ0 t)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε * (1 - γ) by positivity) hγ1
  have htail : γ ^ N / (1 - γ) ≤ ε := by
    rw [div_le_iff₀ h1γ]
    have hγN : 0 ≤ γ ^ N := pow_nonneg hγ0 N
    nlinarith [hN, hε, h1γ]
  have hpartial : (∑ t ∈ Finset.range N, γ ^ t * min 1 ((t + 1 : ℝ) * a))
      ≤ cappedSeries γ a := by
    refine (summable_capped hγ0 hγ1 ha0).sum_le_tsum (Finset.range N)
      fun t _ => ?_
    exact mul_nonneg (pow_nonneg hγ0 t)
      (le_min zero_le_one (mul_nonneg (by positivity) ha0))
  have := hfin N
  simp only [ha] at this ⊢
  linarith [this, hpartial, htail]


/-- Capped series is monotone in the per-stage charge. -/
theorem cappedSeries_mono {γ a b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    cappedSeries γ a ≤ cappedSeries γ b := by
  refine (summable_capped hγ0 hγ1 ha).tsum_le_tsum (fun t => ?_)
    (summable_capped hγ0 hγ1 (ha.trans hab))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))

omit [DecidableEq S] in
/-- **π-averaged row error from per-state score-regret certificates:**
`η̄ ≤ √((∑ s, π s * Δ s) / c)`. -/
theorem sum_pi_rowTV_le_sqrt_of_regret {c : ℝ} (hc : 0 < c) (π : FinDist S)
    (P Q : S → FinDist Ω) (Δ : S → ℝ)
    (h : ∀ s, c * (ScoreRegret.tv (P s) (Q s)) ^ 2 ≤ Δ s) :
    (∑ s, π s * rowTV (P s) (Q s)) ≤ Real.sqrt ((∑ s, π s * Δ s) / c) := by
  have hsum : (∑ s, π s * rowTV (P s) (Q s))
      = ScoreRegret.tv (GarblingKernel.joint π P) (GarblingKernel.joint π Q) := by
    rw [GarblingKernel.tv_joint_eq_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [ReplayScoreRegret.rowTV_eq_tv]
  rw [hsum]
  exact GarblingKernel.tv_joint_le_sqrt_of_regret hc π P Q Δ h

/-- **Capped score-regret bound.** Per-state certificates
`c * TV (P s) (Q s) ^ 2 ≤ Δ s` plus visitation domination give the capped
series in `κ * √((∑ s, π s * Δ s) / c)`, replacing the linear
`κ * √((∑ s, π s * Δ s) / c) / (1 - γ) ^ 2`. -/
theorem abs_expect_sub_le_capped_of_scoreRegret
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ c : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S) (Δ : S → ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ)
    (hreg : ∀ s, c * (ScoreRegret.tv (P s) (Q s)) ^ 2 ≤ Δ s)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s|
      ≤ cappedSeries γ (κ * Real.sqrt ((∑ s, π s * Δ s) / c)) := by
  refine (abs_expect_sub_le_capped_of_visitation_domination P Q r next μ π
    hP hQ hr₀ hr₁ hγ0 hγ1 hκ hdom).trans ?_
  refine cappedSeries_mono hγ0 hγ1 ?_ ?_
  · exact mul_nonneg hκ (Finset.sum_nonneg fun s _ =>
      mul_nonneg (π.nonneg s) (rowTV_nonneg _ _))
  · exact mul_le_mul_of_nonneg_left
      (sum_pi_rowTV_le_sqrt_of_regret hc π P Q Δ hreg) hκ

/-- **Stationary prior, `κ = 1`, capped form.** -/
theorem abs_expect_sub_le_capped_of_stationary
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ : ℝ} {VP VQ : S → ℝ} (π : FinDist S)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstat : ∀ s', ∑ s, π s * transition P next s s' = π s') :
    ∑ s, π s * |VP s - VQ s|
      ≤ cappedSeries γ (∑ s, π s * rowTV (P s) (Q s)) := by
  have hiter : ∀ t s, distIter (transition P next) (fun s => π s) t s = π s := by
    intro t
    induction t with
    | zero => intro s; rfl
    | succ t ih =>
        intro s'
        rw [distIter_succ]
        simp only [ih]
        exact hstat s'
  have h := abs_expect_sub_le_capped_of_visitation_domination P Q r next π π
    hP hQ hr₀ hr₁ hγ0 hγ1 (κ := 1) zero_le_one
    (fun t s => by rw [hiter t s, one_mul])
  simpa using h

/-- **Falsifier: capped bound needs domination; averaged ≠ uniform.** In
`pi_average_insufficient` the `π`-averaged row error is `0`, so any capped
bound in `κ * η̄` alone would certify loss `≤ cappedSeries (1 / 2) 0 = 0`,
yet the `μ`-averaged loss is `2`. The survival-product uniform form cannot
be fed an averaged budget; visitation domination is the missing input. -/
theorem capped_needs_domination :
    cappedSeries (1 / 2) 0 = 0 ∧
    ∃ (P Q : Bool → FinDist Bool) (r : Bool → Bool → ℝ)
      (next : Bool → Bool → Bool) (VP VQ : Bool → ℝ) (π μ : FinDist Bool),
      IsDiscountedValue P r next (1 / 2) VP
        ∧ IsDiscountedValue Q r next (1 / 2) VQ
        ∧ (∀ s ω, 0 ≤ r s ω) ∧ (∀ s ω, r s ω ≤ 1)
        ∧ (∑ s, π s * rowTV (P s) (Q s)) = 0
        ∧ (∑ s, μ s * |VP s - VQ s|) = 2 := by
  refine ⟨?_, pi_average_insufficient⟩
  simp [cappedSeries]


end Simulation

end MathEconLib.DynamicProgramming.CappedOccupancy
