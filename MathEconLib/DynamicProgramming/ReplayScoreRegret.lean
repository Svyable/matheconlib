/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ReplaySimulation
public import MathEconLib.Probability.FinDist.GarblingKernel
public import MathEconLib.Probability.FinDist.ScoreRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discounted value loss from per-state score regret

Composition of the score-regret interface (`Probability/FinDist/ScoreRegret.lean`) with the
replay simulation bound (`ReplaySimulation.abs_sub_le_of_rowTV_le`). If at every state the
replay law `Q s` loses at most `Δ` of score regret against the rich law `P s`, in the
interface form `c * TV(P s, Q s) ^ 2 ≤ Δ` with `c > 0`, then with `η = √(Δ / c)` the
discounted values differ by at most `η / ((1 - γ) * (1 - γ + γ * η))`
(`abs_sub_le_of_scoreRegret_le`). Garbling loss therefore certifies recovery not just for one
payoff problem but for the whole discounted control problem at that prior, with the same
constant.

Instances, with exact labels:

* **Brier, alphabet size `d`** (`abs_sub_le_of_brierRegret_le`): `η = √(d * Δ / 4)`. The
  constant pays linearly for dimension; `ScoreRegret.not_exists_dimension_free_brier_constant`
  shows no dimension-free Brier constant exists. On `Bool` this is `η = √(Δ / 2)`, the
  binary bound of `ReplaySimulation.abs_sub_le_of_brierRewardDrop_le`, recovered here as the
  `c = 2` interface instance (`two_mul_coarsePosteriorTV_sq_le_brierRewardDrop`).
* **Log score** (`abs_sub_le_of_logRegret_le`): `η = √(Δ / 2)`, dimension-free and
  unconditional — finite Pinsker is proved in `ScoreRegret.two_mul_tv_sq_le_logRegret`
  (Mathlib has no Pinsker inequality). The hypothesis-shaped
  `abs_sub_le_of_logRegret_le_of_pinsker` is retained for compatibility.

All ingredients are classical (Blackwell garbling, proper scoring, Pinsker, the simulation
lemma); no novelty is claimed.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.DynamicProgramming.ReplayScoreRegret

open MathEconLib.Probability MathEconLib.DynamicProgramming.ReplaySimulation

variable {S Ω : Type*} [Finite S] [Fintype Ω]

/-- `ReplaySimulation.rowTV` is `ScoreRegret.tv`: both are half the `ℓ¹` distance. -/
theorem rowTV_eq_tv (μ ν : FinDist Ω) : rowTV μ ν = ScoreRegret.tv μ ν := rfl

/-- **General score regret to discounted value.** Per-state regret in interface form
`c * TV ^ 2 ≤ Δ` with `c > 0` bounds the discounted value gap by the replay bound at
`η = √(Δ / c)`. -/
theorem abs_sub_le_of_scoreRegret_le (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ c Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc : 0 < c) (hΔ : ∀ s, c * (ScoreRegret.tv (P s) (Q s)) ^ 2 ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt (Δ / c) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / c))) :=
  abs_sub_le_of_rowTV_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁
    (fun x => by
      rw [rowTV_eq_tv]
      exact ScoreRegret.tv_le_sqrt_of_regret hc (hΔ x)) s

/-- **Brier regret to discounted value, dimension cost explicit.** On an outcome alphabet
of size `d`, per-state Brier regret at most `Δ` bounds the value gap by the replay bound at
`η = √(d * Δ / 4)`. -/
theorem abs_sub_le_of_brierRegret_le [Nonempty Ω] (P Q : S → FinDist Ω) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hΔ : ∀ s, ScoreRegret.brierRegret (P s) (Q s) ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt ((Fintype.card Ω : ℝ) * Δ / 4)
        / ((1 - γ) * (1 - γ + γ * Real.sqrt ((Fintype.card Ω : ℝ) * Δ / 4))) := by
  refine abs_sub_le_of_rowTV_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ (fun x => ?_) s
  rw [rowTV_eq_tv]
  refine (ScoreRegret.tv_le_sqrt_card_mul_brierRegret_div_four (P x) (Q x)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hd : (0 : ℝ) ≤ Fintype.card Ω := by positivity
  have := mul_le_mul_of_nonneg_left (hΔ x) hd
  linarith

/-- **Log regret to discounted value, dimension-free modulo Pinsker.** Assuming
`ScoreRegret.PinskerBound Ω` (now proved as `ScoreRegret.pinskerBound`; see
`abs_sub_le_of_logRegret_le` for the unconditional form), per-state log regret at most
`Δ`, with the support condition, bounds the value gap by the replay bound at
`η = √(Δ / 2)`, independent of the alphabet size. -/
theorem abs_sub_le_of_logRegret_le_of_pinsker (hPinsker : ScoreRegret.PinskerBound Ω)
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hsupp : ∀ s ω, Q s ω = 0 → P s ω = 0)
    (hΔ : ∀ s, ScoreRegret.logRegret (P s) (Q s) ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt (Δ / 2) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / 2))) :=
  abs_sub_le_of_scoreRegret_le P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ (by norm_num)
    (fun x => (hPinsker (P x) (Q x) (hsupp x)).trans (hΔ x)) s

/-- **Log regret to discounted value, dimension-free, unconditional.** Per-state log
regret at most `Δ`, with the support condition, bounds the value gap by the replay bound
at `η = √(Δ / 2)`, independent of the alphabet size. Finite Pinsker
(`ScoreRegret.two_mul_tv_sq_le_logRegret`) supplies the constant `c = 2`. -/
theorem abs_sub_le_of_logRegret_le
    (P Q : S → FinDist Ω) (r : S → Ω → ℝ) (next : S → Ω → S)
    {γ Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue P r next γ VP) (hQ : IsDiscountedValue Q r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hsupp : ∀ s ω, Q s ω = 0 → P s ω = 0)
    (hΔ : ∀ s, ScoreRegret.logRegret (P s) (Q s) ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt (Δ / 2) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / 2))) :=
  abs_sub_le_of_logRegret_le_of_pinsker ScoreRegret.pinskerBound
    P Q r next hP hQ hr₀ hr₁ hγ₀ hγ₁ hsupp hΔ s

/-- **Garbled log regret to discounted value.** If the fine per-state laws
`P s Q s` on signals `Y` have log regret at most `Δ` (with support), then the
discounted values of the laws garbled through one state-independent kernel
`K : Y → FinDist Ω` differ by at most the replay bound at `η = √(Δ / 2)`,
dimension-free. The budget travels through the garbling itself: log regret
contracts under garbling (`GarblingKernel.logRegret_garble_le`, the log-sum
inequality), so the coarse laws inherit the fine budget and
`abs_sub_le_of_logRegret_le` applies to them directly. For Brier regret this
route is unavailable — Brier regret does not contract
(`GarblingKernel.brierRegret_not_contracts`) and only the TV consequence
transfers. Classical composition; no novelty claimed. -/
theorem abs_sub_le_of_garbled_logRegret_le {Y : Type*} [Fintype Y]
    (K : Y → FinDist Ω) (P Q : S → FinDist Y) (r : S → Ω → ℝ)
    (next : S → Ω → S) {γ Δ : ℝ} {VP VQ : S → ℝ}
    (hP : IsDiscountedValue (fun s => GarblingKernel.garble K (P s)) r next γ VP)
    (hQ : IsDiscountedValue (fun s => GarblingKernel.garble K (Q s)) r next γ VQ)
    (hr₀ : ∀ s ω, 0 ≤ r s ω) (hr₁ : ∀ s ω, r s ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hsupp : ∀ s y, Q s y = 0 → P s y = 0)
    (hΔ : ∀ s, ScoreRegret.logRegret (P s) (Q s) ≤ Δ) (s : S) :
    |VP s - VQ s|
      ≤ Real.sqrt (Δ / 2) / ((1 - γ) * (1 - γ + γ * Real.sqrt (Δ / 2))) :=
  abs_sub_le_of_logRegret_le _ _ r next hP hQ hr₀ hr₁ hγ₀ hγ₁
    (fun x => GarblingKernel.garble_support K (P x) (Q x) (hsupp x))
    (fun x => GarblingKernel.logRegret_garble_le_of_le K (P x) (Q x)
      (hsupp x) (hΔ x)) s

section BinaryConsistency

open MathEconLib.Probability.BinaryRecovery

variable {Z Y : Type*} [Fintype Z] [Fintype Y]

/-- The binary Brier bound `ReplaySimulation.abs_sub_le_of_brierRewardDrop_le` is the
`c = 2` instance of the general interface: `2 * TV ^ 2 ≤ brierRewardDrop` at every state,
which is `BinaryRecovery.coarsePosteriorTV_le_sqrt` squared. This is a consistency check
that the general constant specializes to the sharp binary one, not a new bound. -/
theorem two_mul_coarsePosteriorTV_sq_le_brierRewardDrop (w : FinDist (Z × Y)) (p : Y → ℝ) :
    2 * (coarsePosteriorTV w p) ^ 2 ≤ brierRewardDrop w p := by
  have hΔ0 : 0 ≤ brierRewardDrop w p := by
    rw [brierRewardDrop_eq]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun zy _ =>
        mul_nonneg (show 0 ≤ w zy from w.nonneg zy) (sq_nonneg _))
  have htv : 0 ≤ coarsePosteriorTV w p := by
    rw [coarsePosteriorTV_eq]
    exact Finset.sum_nonneg fun zy _ =>
      mul_nonneg (show 0 ≤ w zy from w.nonneg zy) (abs_nonneg _)
  have h := coarsePosteriorTV_le_sqrt w p
  have h2 : (coarsePosteriorTV w p) ^ 2 ≤ brierRewardDrop w p / 2 := by
    calc (coarsePosteriorTV w p) ^ 2
        ≤ (Real.sqrt (brierRewardDrop w p / 2)) ^ 2 :=
          pow_le_pow_left₀ htv h 2
      _ = brierRewardDrop w p / 2 := Real.sq_sqrt (by linarith)
  linarith

end BinaryConsistency

end MathEconLib.DynamicProgramming.ReplayScoreRegret
