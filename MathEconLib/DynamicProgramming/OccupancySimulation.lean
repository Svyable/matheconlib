/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ReplaySimulation
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# π-averaged row error does not bound value loss; visitation domination does

The prior-joint score-regret budget (`GarblingKernel.tv_joint_le_sqrt_of_regret`)
controls the **π-averaged** per-state total variation `∑ θ, π θ * TV (P θ) (Q θ)`.
The discounted simulation bound (`ReplaySimulation.abs_sub_le_of_rowTV_le`) instead
needs a **uniform** per-state row error. This file pins exactly what bridges the two:

* **Falsifier** (`pi_average_insufficient`): a π-averaged budget alone certifies
  nothing about value loss from an initial law `μ`. With two states, `π` concentrated
  on the good state (row error `0`) and `μ` concentrated on the bad state (row error
  `1`), the π-averaged error is `0` while the μ-averaged value loss is `2` at
  discount `1 / 2`. No constant multiple of the π-average can bound the loss:
  the missing ingredient is control of where the process actually goes.

* **Theorem** (`abs_expect_sub_le_of_visitation_domination`): if every iterate
  `μₜ` of the initial law under the rich process's state-transition kernel is
  dominated by `κ • π` pointwise, then

  `∑ s, μ s * |VP s - VQ s| ≤ κ * (∑ s, π s * rowTV (P s) (Q s)) / (1 - γ) ^ 2`.

  One factor `1 / (1 - γ)` is the continuation-value range charged per unit row
  error; the other is the discounted sum over stages. In particular a **stationary**
  prior works with `κ = 1` (`abs_expect_sub_le_of_stationary`): if `π` is invariant
  under the rich transition kernel and the process starts at `π`, the π-averaged
  row error bounds the π-averaged value loss. This is the exact form in which the
  π-averaged score-regret budget of #72 feeds discounted value loss: compose with
  `tv_joint_le_sqrt_of_regret` (Cauchy–Schwarz on the π-average) to get a
  `κ * √((∑ θ, π θ * Δ θ) / c) / (1 - γ) ^ 2` value bound under visitation
  domination.

The proof is the occupancy form of the simulation recursion: pointwise
`|VP s - VQ s| ≤ rowTV (P s) (Q s) / (1 - γ) + γ * ∑ s', T s s' * |VP s' - VQ s'|`
with `T` the rich state-transition kernel (`abs_sub_le_rowTV_add`), iterated
against the visitation laws `μₜ` (`expect_le_of_recursion`).

Labels: classical simulation-lemma composition, no novelty claim. The
`(1 - γ) ^ 2` constant is not claimed sharp; the uniform bound's sharper
`η / ((1 - γ) * (1 - γ + γ * η))` uses the coupling recursion instead.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.DynamicProgramming.OccupancySimulation

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.ReplaySimulation

section Abstract

variable {S : Type*} [Fintype S]

/-- Iterate of an initial law `μ` under a state-transition kernel `T`:
`distIter T μ t` is the law of the state at stage `t`. -/
def distIter (T : S → S → ℝ) (μ : S → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | t + 1 => fun s' => ∑ s, distIter T μ t s * T s s'

theorem distIter_zero (T : S → S → ℝ) (μ : S → ℝ) : distIter T μ 0 = μ := rfl

theorem distIter_succ (T : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (s' : S) :
    distIter T μ (t + 1) s' = ∑ s, distIter T μ t s * T s s' := rfl

theorem distIter_nonneg {T : S → S → ℝ} {μ : S → ℝ}
    (hT : ∀ s s', 0 ≤ T s s') (hμ : ∀ s, 0 ≤ μ s) (t : ℕ) (s : S) :
    0 ≤ distIter T μ t s := by
  induction t generalizing s with
  | zero => exact hμ s
  | succ t ih =>
      rw [distIter_succ]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hT x s)

theorem distIter_sum {T : S → S → ℝ} {μ : S → ℝ}
    (hT : ∀ s, ∑ s', T s s' = 1) (hμ : ∑ s, μ s = 1) (t : ℕ) :
    ∑ s, distIter T μ t s = 1 := by
  induction t with
  | zero => exact hμ
  | succ t ih =>
      rw [Finset.sum_congr rfl (fun s' _ => distIter_succ T μ t s'), Finset.sum_comm]
      calc ∑ s, ∑ s', distIter T μ t s * T s s'
          = ∑ s, distIter T μ t s * ∑ s', T s s' :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
        _ = ∑ s, distIter T μ t s :=
            Finset.sum_congr rfl fun s _ => by rw [hT s, mul_one]
        _ = 1 := ih

/-- **Occupancy iteration of a one-step recursion.** If `D s ≤ a s + γ * ∑ s', T s s' * D s'`
at every state, `a ≥ 0`, and every visitation law `μₜ` is dominated by `κ • π`, then the
μ-averaged gap is at most `κ * (π-averaged stage cost) / (1 - γ)`. -/
theorem expect_le_of_recursion {T : S → S → ℝ} {D a μ π : S → ℝ} {γ κ M : ℝ}
    (hT0 : ∀ s s', 0 ≤ T s s') (hT1 : ∀ s, ∑ s', T s s' = 1)
    (hμ0 : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    (ha : ∀ s, 0 ≤ a s) (hD0 : ∀ s, 0 ≤ D s) (hDM : ∀ s, D s ≤ M)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrec : ∀ s, D s ≤ a s + γ * ∑ s', T s s' * D s')
    (hdom : ∀ t s, distIter T μ t s ≤ κ * π s) :
    ∑ s, μ s * D s ≤ κ * (∑ s, π s * a s) / (1 - γ) := by
  -- One step against an arbitrary nonnegative visitation law.
  have step : ∀ ν : S → ℝ, (∀ s, 0 ≤ ν s) →
      ∑ s, ν s * D s ≤ ∑ s, ν s * a s
        + γ * ∑ s', (∑ s, ν s * T s s') * D s' := by
    intro ν hν
    have hswap : ∑ s', (∑ s, ν s * T s s') * D s'
        = ∑ s, ν s * ∑ s', T s s' * D s' := by
      calc ∑ s', (∑ s, ν s * T s s') * D s'
          = ∑ s', ∑ s, (ν s * T s s') * D s' :=
            Finset.sum_congr rfl fun s' _ => Finset.sum_mul _ _ _
        _ = ∑ s, ∑ s', (ν s * T s s') * D s' := Finset.sum_comm
        _ = ∑ s, ν s * ∑ s', T s s' * D s' := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s' _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h := mul_le_mul_of_nonneg_left (hrec s) (hν s)
    calc ν s * D s ≤ ν s * (a s + γ * ∑ s', T s s' * D s') := h
      _ = ν s * a s + γ * (ν s * ∑ s', T s s' * D s') := by ring
  -- Finite-horizon iteration.
  have hfin : ∀ N : ℕ, ∑ s, μ s * D s
      ≤ (∑ t ∈ Finset.range N, γ ^ t * ∑ s, distIter T μ t s * a s)
        + γ ^ N * ∑ s, distIter T μ N s * D s := by
    intro N
    induction N with
    | zero =>
        simp [distIter_zero]
    | succ N ih =>
        have hstep := step (distIter T μ N)
          (fun s => distIter_nonneg hT0 hμ0 N s)
        have hstep' : ∑ s, distIter T μ N s * D s
            ≤ ∑ s, distIter T μ N s * a s
              + γ * ∑ s', distIter T μ (N + 1) s' * D s' := hstep
        rw [Finset.sum_range_succ]
        have hγN : 0 ≤ γ ^ N := pow_nonneg hγ0 N
        have htail : γ ^ N * ∑ s, distIter T μ N s * D s
            ≤ γ ^ N * ∑ s, distIter T μ N s * a s
              + γ ^ (N + 1) * ∑ s, distIter T μ (N + 1) s * D s := by
          have h := mul_le_mul_of_nonneg_left hstep' hγN
          calc γ ^ N * ∑ s, distIter T μ N s * D s
              ≤ γ ^ N * (∑ s, distIter T μ N s * a s
                  + γ * ∑ s, distIter T μ (N + 1) s * D s) := h
            _ = γ ^ N * ∑ s, distIter T μ N s * a s
                + γ ^ (N + 1) * ∑ s, distIter T μ (N + 1) s * D s := by
                rw [pow_succ]; ring
        linarith [ih, htail]
  -- Bound each stage cost by the dominated π-average.
  have hstage : ∀ t : ℕ, ∑ s, distIter T μ t s * a s
      ≤ κ * ∑ s, π s * a s := by
    intro t
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      (mul_le_mul_of_nonneg_right (hdom t s) (ha s)).trans_eq (by ring)
  -- Tail bound.
  have htailM : ∀ N : ℕ, ∑ s, distIter T μ N s * D s ≤ M := by
    intro N
    calc ∑ s, distIter T μ N s * D s
        ≤ ∑ s, distIter T μ N s * M :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hDM s)
            (distIter_nonneg hT0 hμ0 N s)
      _ = M := by rw [← Finset.sum_mul, distIter_sum hT1 hμ1 N, one_mul]
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  -- Let the horizon tend to infinity.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hM1 : (0 : ℝ) < M + 1 := by
    have hμne : ∃ s, 0 < μ s := by
      by_contra hcon
      push Not at hcon
      have : ∑ s, μ s ≤ 0 :=
        Finset.sum_nonpos fun s _ => hcon s
      linarith
    obtain ⟨s, hs⟩ := hμne
    have := hD0 s
    have := hDM s
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε / (M + 1) by positivity) hγ1
  have hgeom : ∑ t ∈ Finset.range N, γ ^ t ≤ 1 / (1 - γ) := by
    rw [geom_sum_eq (by linarith : γ ≠ 1) N,
      show (γ ^ N - 1) / (γ - 1) = (1 - γ ^ N) / (1 - γ) by
        rw [div_eq_div_iff (by linarith) (ne_of_gt h1γ)]; ring,
      div_le_iff₀ h1γ, one_div, inv_mul_cancel₀ (ne_of_gt h1γ)]
    have : (0 : ℝ) ≤ γ ^ N := pow_nonneg hγ0 N
    linarith
  have hcost : (∑ t ∈ Finset.range N, γ ^ t * ∑ s, distIter T μ t s * a s)
      ≤ (κ * ∑ s, π s * a s) / (1 - γ) := by
    by_cases hκa : 0 ≤ κ * ∑ s, π s * a s
    · calc (∑ t ∈ Finset.range N, γ ^ t * ∑ s, distIter T μ t s * a s)
          ≤ ∑ t ∈ Finset.range N, γ ^ t * (κ * ∑ s, π s * a s) :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (hstage t) (pow_nonneg hγ0 t)
        _ = (∑ t ∈ Finset.range N, γ ^ t) * (κ * ∑ s, π s * a s) := by
            rw [Finset.sum_mul]
        _ ≤ (1 / (1 - γ)) * (κ * ∑ s, π s * a s) :=
            mul_le_mul_of_nonneg_right hgeom hκa
        _ = (κ * ∑ s, π s * a s) / (1 - γ) := by ring
    · -- Vacuous: stage costs are nonnegative, yet domination bounds the
      -- stage-0 cost by the negative quantity `κ * ∑ s, π s * a s`.
      exfalso
      push Not at hκa
      have h0 := hstage 0
      have hnn : (0 : ℝ) ≤ ∑ s, distIter T μ 0 s * a s :=
        Finset.sum_nonneg fun s _ => mul_nonneg
          (distIter_nonneg hT0 hμ0 0 s) (ha s)
      linarith
  have htailε : γ ^ N * ∑ s, distIter T μ N s * D s ≤ ε := by
    have hγN : 0 ≤ γ ^ N := pow_nonneg hγ0 N
    have hle : γ ^ N * ∑ s, distIter T μ N s * D s ≤ γ ^ N * M :=
      mul_le_mul_of_nonneg_left (htailM N) hγN
    have hlt : γ ^ N * M < ε := by
      have h := mul_lt_mul_of_pos_right hN hM1
      rw [div_mul_cancel₀ ε (ne_of_gt hM1)] at h
      nlinarith [h, hγN, hε]
    linarith
  have := hfin N
  linarith [this, hcost, htailε]

end Abstract

section Simulation

variable {S Ω : Type*} [Fintype S] [Fintype Ω] [DecidableEq S]

/-- State-transition kernel of a process: `transition P next s s'` is the
probability of moving from `s` to `s'` under outcome law `P s`. -/
noncomputable def transition (P : S → FinDist Ω) (next : S → Ω → S) (s s' : S) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => next s ω = s'), P s ω

theorem transition_nonneg (P : S → FinDist Ω) (next : S → Ω → S) (s s' : S) :
    0 ≤ transition P next s s' :=
  Finset.sum_nonneg fun ω _ => (P s).nonneg ω

theorem transition_sum (P : S → FinDist Ω) (next : S → Ω → S) (s : S) :
    ∑ s', transition P next s s' = 1 := by
  unfold transition
  rw [Finset.sum_fiberwise_of_maps_to (g := next s)
    (fun ω _ => Finset.mem_univ (next s ω))]
  exact (P s).sum_one

/-- Expectation of a `[0, C]` payoff moves by at most `rowTV * C`. -/
theorem abs_expect_sub_le_rowTV_mul (μ ν : FinDist Ω) (f : Ω → ℝ) {C : ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfC : ∀ ω, f ω ≤ C) :
    |∑ ω, μ ω * f ω - ∑ ω, ν ω * f ω| ≤ rowTV μ ν * C := by
  rw [abs_le]
  constructor
  · have h := sum_sub_sum_le ν μ f f (K := 0) (C := C) (fun ω => by simp) hfC hf0
    rw [rowTV_comm] at h
    simp only [mul_zero, zero_add] at h
    linarith
  · have h := sum_sub_sum_le μ ν f f (K := 0) (C := C) (fun ω => by simp) hfC hf0
    simp only [mul_zero, zero_add] at h
    linarith

/-- **One-step occupancy recursion.** The value gap at `s` is at most the row
error charged at the continuation range `1 / (1 - γ)`, plus the discounted
expected gap at the next state under the rich process. -/
theorem abs_sub_le_rowTV_add (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    |VP s - VQ s| ≤ rowTV (P s) (Q s) / (1 - γ)
      + γ * ∑ s', transition P next s s' * |VP s' - VQ s'| := by
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  have hQI := hQ.mem_Icc hr₀ hr₁ hγ0 hγ1
  set f : Ω → ℝ := fun ω => r s ω + γ * VQ (next s ω) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω =>
    add_nonneg (hr₀ s ω) (mul_nonneg hγ0 (hQI (next s ω)).1)
  have hfC : ∀ ω, f ω ≤ 1 / (1 - γ) := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (hQI (next s ω)).2 hγ0
    have hB : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp; ring
    have := hr₁ s ω
    simp only [hf]
    linarith
  -- Decomposition: gap = row-law difference at f + discounted expected gap.
  have hdecomp : VP s - VQ s
      = (∑ ω, P s ω * f ω - ∑ ω, Q s ω * f ω)
        + γ * ∑ ω, P s ω * (VP (next s ω) - VQ (next s ω)) := by
    calc VP s - VQ s
        = ∑ ω, (P s ω * (r s ω + γ * VP (next s ω))
            - Q s ω * (r s ω + γ * VQ (next s ω))) := by
          rw [hP s, hQ s, Finset.sum_sub_distrib]
      _ = ∑ ω, ((P s ω * f ω - Q s ω * f ω)
            + γ * (P s ω * (VP (next s ω) - VQ (next s ω)))) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hf]
          ring
      _ = (∑ ω, P s ω * f ω - ∑ ω, Q s ω * f ω)
            + γ * ∑ ω, P s ω * (VP (next s ω) - VQ (next s ω)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hrow : |∑ ω, P s ω * f ω - ∑ ω, Q s ω * f ω|
      ≤ rowTV (P s) (Q s) / (1 - γ) := by
    have h := abs_expect_sub_le_rowTV_mul (P s) (Q s) f hf0 hfC
    calc |∑ ω, P s ω * f ω - ∑ ω, Q s ω * f ω|
        ≤ rowTV (P s) (Q s) * (1 / (1 - γ)) := h
      _ = rowTV (P s) (Q s) / (1 - γ) := by rw [mul_one_div]
  have hexp : |∑ ω, P s ω * (VP (next s ω) - VQ (next s ω))|
      ≤ ∑ s', transition P next s s' * |VP s' - VQ s'| := by
    have hfib : ∑ s', transition P next s s' * |VP s' - VQ s'|
        = ∑ ω, P s ω * |VP (next s ω) - VQ (next s ω)| := by
      calc ∑ s', transition P next s s' * |VP s' - VQ s'|
          = ∑ s', ∑ ω ∈ Finset.univ.filter (fun ω => next s ω = s'),
              P s ω * |VP (next s ω) - VQ (next s ω)| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [transition, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [Finset.mem_filter] at hω
            rw [hω.2]
        _ = ∑ ω, P s ω * |VP (next s ω) - VQ (next s ω)| :=
            Finset.sum_fiberwise_of_maps_to
              (fun ω _ => Finset.mem_univ (next s ω)) _
    rw [hfib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ω _ => ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (P s) ω from (P s).nonneg ω)]
  calc |VP s - VQ s|
      ≤ |∑ ω, P s ω * f ω - ∑ ω, Q s ω * f ω|
        + |γ * ∑ ω, P s ω * (VP (next s ω) - VQ (next s ω))| := by
        rw [hdecomp]; exact abs_add_le _ _
    _ ≤ rowTV (P s) (Q s) / (1 - γ)
        + γ * ∑ s', transition P next s s' * |VP s' - VQ s'| := by
        have hγabs : |γ * ∑ ω, P s ω * (VP (next s ω) - VQ (next s ω))|
            ≤ γ * ∑ s', transition P next s s' * |VP s' - VQ s'| := by
          rw [abs_mul, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left hexp hγ0
        linarith [hrow, hγabs]

/-- **Visitation-dominated simulation bound.** If every visitation law of the
rich process started from `μ` is dominated by `κ • π`, the μ-averaged value
loss is at most `κ` times the π-averaged row error over `(1 - γ) ^ 2`. This is
the exact bridge from a π-averaged score-regret budget to discounted value
loss; without domination it is false (`pi_average_insufficient`). -/
theorem abs_expect_sub_le_of_visitation_domination
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ κ : ℝ} {VP VQ : S → ℝ} (μ π : FinDist S)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdom : ∀ t s, distIter (transition P next) (fun s => μ s) t s ≤ κ * π s) :
    ∑ s, μ s * |VP s - VQ s|
      ≤ κ * (∑ s, π s * rowTV (P s) (Q s)) / (1 - γ) ^ 2 := by
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  have hPI := hP.mem_Icc hr₀ hr₁ hγ0 hγ1
  have hQI := hQ.mem_Icc hr₀ hr₁ hγ0 hγ1
  have h := expect_le_of_recursion
    (T := transition P next)
    (D := fun s => |VP s - VQ s|)
    (a := fun s => rowTV (P s) (Q s) / (1 - γ))
    (μ := fun s => μ s) (π := fun s => π s) (γ := γ) (κ := κ)
    (M := 1 / (1 - γ))
    (fun s s' => transition_nonneg P next s s')
    (fun s => transition_sum P next s)
    (fun s => μ.nonneg s) μ.sum_one
    (fun s => div_nonneg (rowTV_nonneg _ _) h1γ.le)
    (fun s => abs_nonneg _)
    (fun s => by
      rw [abs_le]
      constructor <;> linarith [(hPI s).1, (hPI s).2, (hQI s).1, (hQI s).2,
        div_nonneg zero_le_one h1γ.le])
    hγ0 hγ1
    (fun s => abs_sub_le_rowTV_add P Q r next hP hQ hr₀ hr₁ hγ0 hγ1 s)
    hdom
  refine h.trans (le_of_eq ?_)
  have hsum : (∑ s, π s * (rowTV (P s) (Q s) / (1 - γ)))
      = (∑ s, π s * rowTV (P s) (Q s)) / (1 - γ) := by
    rw [eq_div_iff (ne_of_gt h1γ), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [hsum, sq]
  field_simp

/-- **Stationary prior, `κ = 1`.** If `π` is invariant under the rich
transition kernel and the process starts at `π`, the π-averaged row error
bounds the π-averaged value loss with constant `1 / (1 - γ) ^ 2`. -/
theorem abs_expect_sub_le_of_stationary
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ : ℝ} {VP VQ : S → ℝ} (π : FinDist S)
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstat : ∀ s', ∑ s, π s * transition P next s s' = π s') :
    ∑ s, π s * |VP s - VQ s|
      ≤ (∑ s, π s * rowTV (P s) (Q s)) / (1 - γ) ^ 2 := by
  have hiter : ∀ t s, distIter (transition P next) (fun s => π s) t s = π s := by
    intro t
    induction t with
    | zero => intro s; rfl
    | succ t ih =>
        intro s'
        rw [distIter_succ]
        simp only [ih]
        exact hstat s'
  have h := abs_expect_sub_le_of_visitation_domination P Q r next π π
    hP hQ hr₀ hr₁ hγ0 hγ1 (κ := 1) (fun t s => by rw [hiter t s, one_mul])
  simpa using h

end Simulation

section Falsifier

/-- **Falsifier: π-averaged row error alone certifies nothing.** Two states,
discount `1 / 2`, reward one iff the outcome is `true`, state never changes.
The rich law is `pure true` everywhere; the replay law agrees at `true` and is
`pure false` at `false`. At `π = pure true` the π-averaged row error is `0`,
yet from `μ = pure false` the value loss is `2`. Hence no bound of the form
`loss ≤ κ * (π-averaged row error) / (1 - γ) ^ 2` holds without visitation
domination: here every visitation law is `pure false`, which no multiple of
`π = pure true` dominates. -/
theorem pi_average_insufficient :
    ∃ (P Q : Bool → FinDist Bool) (r : Bool → Bool → ℝ)
      (next : Bool → Bool → Bool) (VP VQ : Bool → ℝ) (π μ : FinDist Bool),
      IsDiscountedValue P r next (1 / 2) VP
        ∧ IsDiscountedValue Q r next (1 / 2) VQ
        ∧ (∀ s ω, 0 ≤ r s ω) ∧ (∀ s ω, r s ω ≤ 1)
        ∧ (∑ s, π s * rowTV (P s) (Q s)) = 0
        ∧ (∑ s, μ s * |VP s - VQ s|) = 2 := by
  refine ⟨fun _ => FinDist.pure true,
    fun s => FinDist.pure s,
    fun _ ω => if ω then 1 else 0,
    fun s _ => s,
    fun _ => 2,
    fun s => if s then 2 else 0,
    FinDist.pure true, FinDist.pure false, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [Fintype.sum_bool]
    cases s
    · simp; norm_num
    · simp; norm_num
  · intro s
    rw [Fintype.sum_bool]
    cases s
    · simp
    · simp; norm_num
  · intro s ω
    cases ω <;> simp
  · intro s ω
    cases ω <;> simp
  · rw [Fintype.sum_bool]
    simp [rowTV]
  · rw [Fintype.sum_bool]
    simp

end Falsifier

end MathEconLib.DynamicProgramming.OccupancySimulation
