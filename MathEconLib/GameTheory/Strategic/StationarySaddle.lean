/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.StochasticContinuation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Certifying a stationary saddle from a trial continuation

Player zero maximizes the discounted payoff and player one minimizes it.
The trial table can come from a different model. Its residual is measured only
under the proposed profile in the current model. Each deviation pays an error
allowance proportional to the L1 distance between the two induced rows.

This verifies a supplied profile against all stationary independent mixed
deviations. It does not construct a saddle or quantify over history strategies.

## References

Lloyd S. Shapley (1953), *Stochastic Games*, PNAS 39, 1095–1100.
https://doi.org/10.1073/pnas.39.10.1095
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal Filter

namespace MathEconLib.GameTheory.StrategicGame.Stationary

variable {S : Type*} [Fintype S] {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S) (r : ∀ s, (∀ i, A s i) → ℝ)
variable (β : ℝ≥0) (σ : ∀ s, FiniteMixedStrategy (A s))

/-- One period of play followed by the supplied continuation. -/
def step (v : S → ℝ) (s : S) : ℝ :=
  (FinDist.productD (σ s)).expect (r s) + (β : ℝ) * (mixedTransitionRow P σ s).expect v

theorem contracts (hβ : β < 1) : ContractingWith β (step P r β σ) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, step, step, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  apply FinDist.abs_expect_sub_le_of_forall
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i

/-- Discounted payoff to player zero under the stationary profile. -/
def value (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint _ (contracts P r β σ hβ)

theorem fixed (hβ : β < 1) : step P r β σ (value P r β σ hβ) = value P r β σ hβ :=
  (contracts P r β σ hβ).fixedPoint_isFixedPt

private theorem mono : Monotone (step P r β σ) := by
  intro v w h s
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((mixedTransitionRow P σ s).expect_mono v w h) β.coe_nonneg) _

private theorem compare_value (hβ : β < 1) (w : S → ℝ) :
    (step P r β σ w ≤ w → value P r β σ hβ ≤ w) ∧
    (w ≤ step P r β σ w → w ≤ value P r β σ hβ) := by
  have ht := (contracts P r β σ hβ).tendsto_iterate_fixedPoint w
  constructor
  · intro h
    apply le_of_tendsto ht
    filter_upwards with n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (mono P r β σ ih).trans h
  · intro h
    apply ge_of_tendsto ht
    filter_upwards with n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h.trans (mono P r β σ ih)

variable (τ : ∀ s, FiniteMixedStrategy (A s))

/-- Twice total variation times the discounted continuation error radius. -/
def allowance (ε : ℝ) (s : S) : ℝ :=
  (β : ℝ) * ((∑ i, |(mixedTransitionRow P σ s).pmf i - (mixedTransitionRow P τ s).pmf i|) *
    (ε / (1 - (β : ℝ))))

/-- Compare the same pair of profiles at the trial and actual continuations. -/
theorem gap_error (hβ : β < 1) (v : S → ℝ) {ε : ℝ}
    (hv : ‖v - step P r β σ v‖ ≤ ε) (s : S) :
    |(step P r β σ v s - step P r β τ v s) -
      (value P r β σ hβ s - step P r β τ (value P r β σ hβ) s)| ≤
        allowance P β σ τ ε s := by
  let w := value P r β σ hβ
  have hc := contracts P r β σ hβ
  have hw : ‖v - w‖ ≤ ε / (1 - (β : ℝ)) := by
    have ht := hc.dist_fixedPoint_le v
    rw [dist_eq_norm, dist_eq_norm] at ht
    exact ht.trans (div_le_div_of_nonneg_right hv hc.one_sub_K_pos.le)
  let p := mixedTransitionRow P σ s
  let q := mixedTransitionRow P τ s
  have h : |p.expect (v - w) - q.expect (v - w)| ≤
      (∑ i, |p.pmf i - q.pmf i|) * (ε / (1 - (β : ℝ))) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (v - w) i).trans hw
  have he : (step P r β σ v s - step P r β τ v s) -
      (w s - step P r β τ w s) = (β : ℝ) * (p.expect (v - w) - q.expect (v - w)) := by
    have hf : step P r β σ w s = w s := congrFun (fixed P r β σ hβ) s
    change _ = (β : ℝ) * (p.expect (fun i ↦ v i - w i) - q.expect (fun i ↦ v i - w i))
    have sub (d : FinDist S) :
        d.expect (fun i ↦ v i - w i) = d.expect v - d.expect w := by
      simp only [FinDist.expect_eq_sum, smul_sub, Finset.sum_sub_distrib]
    rw [sub p, sub q]
    unfold step at hf ⊢
    dsimp only [p, q]
    linarith only [hf]
  rw [he, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left h β.coe_nonneg

/-- A stationary saddle for the payoff to player zero. Fixing the opponent's
component leaves the deviator free to randomize differently in every state. -/
def IsSaddle (hβ : β < 1) : Prop :=
  (∀ ρ : ∀ s, FiniteMixedStrategy (A s), (∀ s, ρ s 1 = σ s 1) →
    value P r β ρ hβ ≤ value P r β σ hβ) ∧
  (∀ ρ : ∀ s, FiniteMixedStrategy (A s), (∀ s, ρ s 0 = σ s 0) →
    value P r β σ hβ ≤ value P r β ρ hβ)

/-- Two tests at the same trial table certify every stationary unilateral
deviation. Neither test needs the deviating profile's discounted value. -/
theorem isSaddle_of_margins (hβ : β < 1) (v : S → ℝ) {ε : ℝ}
    (hv : ‖v - step P r β σ v‖ ≤ ε)
    (row : ∀ ρ : ∀ s, FiniteMixedStrategy (A s), (∀ s, ρ s 1 = σ s 1) → ∀ s,
      allowance P β σ ρ ε s ≤ step P r β σ v s - step P r β ρ v s)
    (col : ∀ ρ : ∀ s, FiniteMixedStrategy (A s), (∀ s, ρ s 0 = σ s 0) → ∀ s,
      allowance P β σ ρ ε s ≤ step P r β ρ v s - step P r β σ v s) :
    IsSaddle P r β σ hβ := by
  constructor
  · intro ρ hρ
    apply (compare_value P r β ρ hβ _).1
    intro s
    have h := (abs_le.mp (gap_error P r β σ ρ hβ v hv s)).2
    linarith only [h, row ρ hρ s]
  · intro ρ hρ
    apply (compare_value P r β ρ hβ _).2
    intro s
    have h := (abs_le.mp (gap_error P r β σ ρ hβ v hv s)).1
    linarith only [h, col ρ hρ s]

end MathEconLib.GameTheory.StrategicGame.Stationary
