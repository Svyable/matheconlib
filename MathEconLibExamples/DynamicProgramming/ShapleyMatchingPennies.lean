/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.GameTheory.MatchingPenniesMinimax
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two-state matching pennies: finite minimax, Shapley contraction, error certificate

A narrow bridge example, not a general stochastic-game library.  There are two
states and the discount factor is `1 / 2`.  In each state the players play
matching pennies for player 0's stage payoff, with a unit participation bonus
in the good state (`true`).  A match moves to (or stays in) the good state; a
mismatch in the bad state (`false`) stays there, while the good state is
absorbing.

The Shapley operator sends a continuation value `v` to the finite-minimax
security value of the stage game whose payoff is immediate reward plus
discounted continuation value.  The stage payoff is an affine function of the
matching-pennies payoff, so the uniform profile is a saddle point at every
`v` and the security value has the closed form

* bad state: `(v false + v true) / 4`,
* good state: `1 + v true / 2`.

That closed form is a contraction with constant `1 / 2` in the sup norm.  Its
unique fixed point is `2 / 3` in the bad state and `2` in the good state.
Mathlib's contraction estimates then give checkable certificates: a residual
bound for any approximate value, a geometric value-iteration bound, and a
concrete approximate value certified within `1 / 10` by direct arithmetic.

This file deliberately does not add a general Shapley/stochastic-game operator
to the library and does not duplicate the deterministic Bellman operator in
`MathEconLib.DynamicProgramming.Bellman`; it is a caller of the finite minimax
theorem and of `ContractingWith`.  Stationary-policy verification against an
explicit probability space over histories is not claimed: the uniform policy
is certified as a saddle point of every one-shot stage game, and values are
fixed points of the Shapley operator.

## References

* Lloyd S. Shapley (1953), "Stochastic Games", *Proceedings of the National
  Academy of Sciences* 39(10), 1095-1100.
* John von Neumann (1928), "Zur Theorie der Gesellschaftsspiele",
  *Mathematische Annalen* 100, 295-320.
-/

@[expose] public section

namespace MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies

open MathEconLib.GameTheory MathEconLib.Probability
open MathEconLibExamples.GameTheory.MatchingPennies

/-- A match moves to the good state; the good state is absorbing. -/
def nextState (s : Bool) (x y : Fin 2) : Bool :=
  s || decide (x = y)

/-- Player 0's stage payoff: a unit bonus in the good state, matching pennies,
plus discounted continuation value at `β = 1 / 2`. -/
def stagePayoff (v : Bool → ℝ) (s : Bool) (x y : Fin 2) : ℝ :=
  (if s then 1 else 0) + (if x = y then 1 else -1) +
    (1 / 2) * v (nextState s x y)

/-- The zero-sum stage game at continuation value `v` in state `s`. -/
def stageGame (v : Bool → ℝ) (s : Bool) :
    StrategicGame (Fin 2) (fun _ => Fin 2) ℝ where
  payoff i a := if i = p0 then stagePayoff v s (a p0) (a p1)
    else -stagePayoff v s (a p0) (a p1)

/-- The closed form of the stage game's minimax value. -/
def stageValueFormula (v : Bool → ℝ) (s : Bool) : ℝ :=
  if s then 1 + v true / 2 else (v false + v true) / 4

/-- The coefficient of the matching-pennies payoff in the stage payoff. -/
def stageCoefficient (v : Bool → ℝ) (s : Bool) : ℝ :=
  if s then 1 else 1 + (v true - v false) / 4

/-- The Shapley operator: player 0's finite-minimax security value of the
stage game, state by state. -/
noncomputable def shapleyOperator (v : Bool → ℝ) : Bool → ℝ :=
  fun s => ⨆ σ : Fin 2 → FinDist (Fin 2), ⨅ τ : FinDist (Fin 2),
    (stageGame v s).finiteExpectedPayoff p0 (Function.update σ p1 τ)

/-- The stage payoff is affine in the matching-pennies payoff.  This is the
algebraic reason the uniform profile remains a saddle point for every
continuation value. -/
theorem stagePayoff_eq (v : Bool → ℝ) (s : Bool) (x y : Fin 2) :
    stagePayoff v s x y =
      stageValueFormula v s + stageCoefficient v s *
        (if x = y then 1 else -1) := by
  cases s <;> by_cases h : x = y <;>
    simp [stagePayoff, nextState, stageValueFormula, stageCoefficient, h] <;> ring

/-- Expected stage payoff in closed form: the minimax value plus a
bias-product term that vanishes when either player mixes uniformly. -/
theorem finiteExpectedPayoff_stageGame (v : Bool → ℝ) (s : Bool)
    (σ : Fin 2 → FinDist (Fin 2)) :
    (stageGame v s).finiteExpectedPayoff p0 σ =
      stageValueFormula v s +
        stageCoefficient v s * (headsBias σ p0 * headsBias σ p1) := by
  have hpayoff : (stageGame v s).payoff p0 =
      fun a => stageValueFormula v s +
        stageCoefficient v s * matchingPennies.payoff p0 a := by
    funext a
    show stagePayoff v s (a p0) (a p1) =
      stageValueFormula v s + stageCoefficient v s *
        (if a p0 = a p1 then 1 else -1)
    exact stagePayoff_eq v s (a p0) (a p1)
  have hmp : (FinDist.productD σ).expect (matchingPennies.payoff p0) =
      headsBias σ p0 * headsBias σ p1 := by
    have h := expectedPayoff_p0_closed σ
    unfold StrategicGame.finiteExpectedPayoff at h
    exact h
  unfold StrategicGame.finiteExpectedPayoff
  rw [hpayoff, FinDist.expect_const_add]
  congr 1
  have hsmul : (fun a => stageCoefficient v s * matchingPennies.payoff p0 a) =
      stageCoefficient v s • matchingPennies.payoff p0 := by
    funext a
    simp [smul_eq_mul]
  rw [hsmul, FinDist.expect_smul, smul_eq_mul, hmp]

theorem headsBias_uniformProfile (i : Fin 2) :
    headsBias uniformProfile i = 0 := by
  simp [headsBias, uniformProfile, uniformAction, heads, tails]

/-- The uniform stationary policy is a saddle point of every stage game:
neither player can move player 0's expected payoff by deviating alone. -/
theorem uniformProfile_saddle_stageGame (v : Bool → ℝ) (s : Bool) :
    (∀ τ : FinDist (Fin 2),
      (stageGame v s).finiteExpectedPayoff p0
          (Function.update uniformProfile p0 τ) ≤
        (stageGame v s).finiteExpectedPayoff p0 uniformProfile) ∧
    ∀ τ : FinDist (Fin 2),
      (stageGame v s).finiteExpectedPayoff p0 uniformProfile ≤
        (stageGame v s).finiteExpectedPayoff p0
          (Function.update uniformProfile p1 τ) := by
  have hdev₀ : ∀ τ : FinDist (Fin 2),
      (stageGame v s).finiteExpectedPayoff p0
          (Function.update uniformProfile p0 τ) = stageValueFormula v s := by
    intro τ
    rw [finiteExpectedPayoff_stageGame]
    simp [p0, p1, headsBias_uniformProfile]
  have hdev₁ : ∀ τ : FinDist (Fin 2),
      (stageGame v s).finiteExpectedPayoff p0
          (Function.update uniformProfile p1 τ) = stageValueFormula v s := by
    intro τ
    rw [finiteExpectedPayoff_stageGame]
    simp [p0, p1, headsBias_uniformProfile]
  have huniform : (stageGame v s).finiteExpectedPayoff p0 uniformProfile =
      stageValueFormula v s := by
    rw [finiteExpectedPayoff_stageGame, headsBias_uniformProfile]
    simp
  exact ⟨fun τ => (hdev₀ τ).le.trans_eq huniform.symm,
    fun τ => huniform.le.trans_eq (hdev₁ τ).symm⟩

/-- Finite minimax identifies the Shapley operator with the closed form:
the security value is the uniform saddle payoff. -/
theorem shapleyOperator_apply (v : Bool → ℝ) (s : Bool) :
    shapleyOperator v s = stageValueFormula v s := by
  obtain ⟨h₀, h₁⟩ := uniformProfile_saddle_stageGame v s
  unfold shapleyOperator
  rw [(stageGame v s).iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁,
    finiteExpectedPayoff_stageGame, headsBias_uniformProfile]
  simp

/-- The security value also equals player 1's ceiling, by von Neumann's
minimax theorem for the stage game. -/
theorem shapleyOperator_eq_ceiling (v : Bool → ℝ) (s : Bool) :
    shapleyOperator v s =
      ⨅ σ : Fin 2 → FinDist (Fin 2), ⨆ τ : FinDist (Fin 2),
        (stageGame v s).finiteExpectedPayoff p0 (Function.update σ p0 τ) :=
  (stageGame v s).iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup

theorem shapleyOperator_false (v : Bool → ℝ) :
    shapleyOperator v false = (v false + v true) / 4 := by
  rw [shapleyOperator_apply]
  simp [stageValueFormula]

theorem shapleyOperator_true (v : Bool → ℝ) :
    shapleyOperator v true = 1 + v true / 2 := by
  rw [shapleyOperator_apply]
  simp [stageValueFormula]

/-- The Shapley operator is `1 / 2`-Lipschitz in the sup norm. -/
theorem norm_shapleyOperator_sub_le (v w : Bool → ℝ) :
    ‖shapleyOperator v - shapleyOperator w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  have hfalse : ‖v false - w false‖ ≤ ‖v - w‖ := by
    have h := norm_le_pi_norm (v - w) false
    simpa using h
  have htrue : ‖v true - w true‖ ≤ ‖v - w‖ := by
    have h := norm_le_pi_norm (v - w) true
    simpa using h
  cases s
  · change ‖shapleyOperator v false - shapleyOperator w false‖ ≤ _
    rw [shapleyOperator_false, shapleyOperator_false, Real.norm_eq_abs]
    have h1 : |(v false - w false) + (v true - w true)| ≤ 2 * ‖v - w‖ := by
      refine (abs_add _ _).trans ?_
      rw [Real.norm_eq_abs] at hfalse htrue
      linarith
    have heq : (v false + v true) / 4 - (w false + w true) / 4 =
        ((v false - w false) + (v true - w true)) / 4 := by ring
    rw [heq, abs_div]
    norm_num
    linarith
  · change ‖shapleyOperator v true - shapleyOperator w true‖ ≤ _
    rw [shapleyOperator_true, shapleyOperator_true, Real.norm_eq_abs]
    have heq : 1 + v true / 2 - (1 + w true / 2) = (v true - w true) / 2 := by
      ring
    rw [heq, abs_div]
    norm_num
    rw [Real.norm_eq_abs] at htrue
    linarith

/-- The Shapley operator contracts with constant `1 / 2`. -/
theorem shapleyOperator_contractingWith :
    ContractingWith (1 / 2 : ℝ≥0) shapleyOperator :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      using norm_shapleyOperator_sub_le v w⟩

/-- The exact value: `2 / 3` in the bad state, `2` in the good state. -/
def candidate : Bool → ℝ := fun s => if s then 2 else 2 / 3

theorem shapleyOperator_candidate : shapleyOperator candidate = candidate := by
  funext s
  cases s <;> simp [shapleyOperator_false, shapleyOperator_true, candidate] <;>
    norm_num

/-- The Shapley value, as the contraction's fixed point. -/
noncomputable def shapleyValue : Bool → ℝ :=
  ContractingWith.fixedPoint shapleyOperator shapleyOperator_contractingWith

theorem shapleyValue_eq_candidate : shapleyValue = candidate :=
  (shapleyOperator_contractingWith.fixedPoint_unique
    shapleyOperator_candidate).symm

theorem candidate_false : candidate false = 2 / 3 := rfl

theorem candidate_true : candidate true = 2 := rfl

/-- Checkable residual certificate: twice the sup-norm Bellman residual
bounds the distance from any approximate value to the exact value. -/
theorem norm_sub_candidate_le_two_mul_residual (v : Bool → ℝ) :
    ‖v - candidate‖ ≤ 2 * ‖v - shapleyOperator v‖ := by
  have h := shapleyOperator_contractingWith.dist_fixedPoint_le v
  have h' : ‖v - candidate‖ ≤ ‖v - shapleyOperator v‖ / (1 - (1 / 2 : ℝ)) := by
    rw [← shapleyValue_eq_candidate]
    simpa only [dist_eq_norm, shapleyValue, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using h
  refine h'.trans_eq ?_
  ring

/-- Geometric value-iteration error bound from any starting value. -/
theorem norm_iterate_sub_candidate_le (v : Bool → ℝ) (n : ℕ) :
    ‖shapleyOperator^[n] v - candidate‖ ≤
      ‖v - shapleyOperator v‖ * (1 / 2 : ℝ) ^ n / (1 / 2) := by
  have h := shapleyOperator_contractingWith.apriori_dist_iterate_fixedPoint_le v n
  have h' : ‖shapleyOperator^[n] v - candidate‖ ≤
      ‖v - shapleyOperator v‖ * (1 / 2 : ℝ) ^ n / (1 - (1 / 2 : ℝ)) := by
    rw [← shapleyValue_eq_candidate]
    simpa only [dist_eq_norm, shapleyValue, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, NNReal.coe_pow] using h
  refine h'.trans_eq ?_
  ring

/-- Value iteration from zero has error at most `2 * (1 / 2) ^ n`. -/
theorem norm_iterate_zero_sub_candidate_le (n : ℕ) :
    ‖shapleyOperator^[n] 0 - candidate‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  refine (norm_iterate_sub_candidate_le 0 n).trans ?_
  have hres : ‖(0 : Bool → ℝ) - shapleyOperator 0‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    cases s <;>
      simp [shapleyOperator_false, shapleyOperator_true] <;> norm_num
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  calc ‖(0 : Bool → ℝ) - shapleyOperator 0‖ * (1 / 2 : ℝ) ^ n / (1 / 2)
      ≤ 1 * (1 / 2 : ℝ) ^ n / (1 / 2) :=
        (div_le_div_right (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          (mul_le_mul_of_nonneg_right hres hpow)
    _ = 2 * (1 / 2 : ℝ) ^ n := by ring

/-- A concrete approximate value, certified by arithmetic alone. -/
def approximateValue : Bool → ℝ := fun s => if s then 19 / 10 else 3 / 5

/-- The residual of `approximateValue` is at most `1 / 20` in sup norm:
the bad-state residual is `1 / 40` and the good-state residual is `1 / 20`. -/
theorem norm_approximateValue_residual_le :
    ‖approximateValue - shapleyOperator approximateValue‖ ≤ 1 / 20 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro s
  cases s <;>
    simp [approximateValue, shapleyOperator_false, shapleyOperator_true] <;>
    norm_num

/-- Hence `approximateValue` is within `1 / 10` of the exact value
`(2 / 3, 2)` in sup norm.  This is the checkable error bound: verifying the
residual arithmetic above certifies the approximation. -/
theorem norm_approximateValue_sub_candidate_le :
    ‖approximateValue - candidate‖ ≤ 1 / 10 :=
  (norm_sub_candidate_le_two_mul_residual approximateValue).trans
    (by linarith [norm_approximateValue_residual_le])

end MathEconLibExamples.DynamicProgramming.ShapleyMatchingPennies
