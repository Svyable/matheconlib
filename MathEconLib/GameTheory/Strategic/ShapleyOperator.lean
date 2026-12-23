/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.PerformanceDifference
public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
import Mathlib.Tactic.Linarith

/-!
# The Shapley operator of a finite two-player zero-sum stochastic game

This file composes two existing pieces of the library:

* the finite two-player minimax theorem
  (`StrategicGame.exists_saddlePoint_finiteExpectedPayoff` in
  `MathEconLib.GameTheory.Strategic.Mixed.Minimax`, ported from Arthur Freitas Ramos's
  minimax formalization, itself an application of Sion's theorem), and
* the stationary-profile evaluation stack of
  `MathEconLib.GameTheory.Strategic.StationaryEvaluation` and
  `MathEconLib.GameTheory.Strategic.PerformanceDifference` (the `#578`/`#1023` stack):
  `StationaryEvaluation.step`/`value`, the generalized `mixedTransitionRow` for an
  arbitrary finite player set, and the exact transported-residual performance
  difference.

## Exact scope

The stochastic stage game is specialized to `I = Fin 2`. A scalar reward
`r : ∀ s, (∀ i, A s i) → ℝ` is player `0`'s reward; player `1` implicitly receives
`-r`. Transitions are `FinDist` rows `P` and the discount is `β : ℝ≥0`. For a state
`s` and a continuation table `v`, the stage game is the `StrategicGame (Fin 2) (A s) ℝ`
whose player-`0` payoff at a pure profile `a` is `r s a + β * (P s a).expect v`.
The Shapley (one-shot stage-value) operator `shapleyOperator` sends `v` to the common
saddle payoff of these stage games. Existence of a saddle point is *discharged* by
the library minimax theorem, not assumed; uniqueness of the saddle payoff is proved
by the usual two-sided saddle comparison. The operator is a `β`-contraction in the
sup norm, its unique fixed point `shapleyValue` is the stationary value of the
statewise saddle profile, and the stationary deviation bounds of
`StationaryEvaluation`/`PerformanceDifference` are composed against it.

No `n`-player zero-sum minimax is claimed: the arbitrary-`I` `mixedTransitionRow`
is reused only through `step`, and minimax is used only at `Fin 2`.

## Bridge note: the Dec 11 Shapley file

The Dec 11 Shapley bridge (`MathEconLib/GameTheory/Stochastic/Shapley.lean` in the
`matheconlib-shapley` worktree) works with raw matrix games: mixed strategies are
subtype weight vectors (`MixedWeights`), transitions are a weight kernel
`transition : S → A → B → S → ℝ`, and for a general finite stage game the existence
of a stage value enters as the hypothesis `hcert` (a certified operator
`T` with `IsValue (stageMatrix …) (T v s)` at every `v, s`); only the symmetric
`2 × 2` example discharges it internally. This file does *not* copy that file or
duplicate its operator. The two developments describe the same mathematical object
on a `Fin 2` stage — the saddle/security value of the stage game — but here mixed
strategies are `FinDist`-valued `FiniteMixedStrategy` profiles, transitions are
`FinDist` rows composed through `mixedTransitionRow`, and stage-value existence is
a theorem (the library minimax), so no `hcert`-style hypothesis remains. The
contraction here is proved by comparing saddle profiles through
`StationaryEvaluation.step_sub_apply`/`transport`, rather than by entrywise matrix
comparison.

## Main definitions

* `stageGame`: the one-stage zero-sum game at a state and continuation table.
* `IsStageSaddle`: the saddle inequalities for player `0`'s expected payoff.
* `shapleyOperator`: the one-shot Shapley operator, the common saddle payoff.
* `shapleyValue`: its unique fixed point for `β < 1`.

## Main statements

* `finiteExpectedPayoff_zero_eq_step`: the stage payoff is the stationary `step`.
* `finiteExpectedPayoff_eq_shapleyOperator_of_isStageSaddle`: every saddle profile
  has the same stage payoff.
* `exists_saddle_step`: saddle inequalities for the operator in `step` form.
* `shapley_contractingWith`, `shapleyOperator_shapleyValue`,
  `norm_sub_shapleyValue_le`: contraction, fixed point, residual bound.
* `step_saddleStationaryProfile`, `shapleyValue_eq_stationary_value`: at the fixed
  point, the statewise saddle profile evaluates stationarily to the Shapley value.
* `stationary_value_le_add_of_step_le`,
  `stationary_value_le_add_tsum_of_residual_le`: the `#165`/`#1023` one-step
  deviation bounds composed against the Shapley value (applied, not reproved).

## References

Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
39(10), 1095–1100. https://doi.org/10.1073/pnas.39.10.1095

John von Neumann (1928), *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen
100, 295–320. https://doi.org/10.1007/BF01448847

Maurice Sion (1958), *On general minimax theorems*, Pacific Journal of Mathematics
8(1), 171–176. https://doi.org/10.2140/pjm.1958.8.171

## Tags

finite stochastic games, Shapley operator, minimax, saddle point, contraction
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.GameTheory.StrategicGame.ShapleyOperator

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- The one-stage zero-sum game at state `s` with continuation table `v`: player `0`'s
pure payoff is the immediate reward plus the discounted continuation, and player `1`
receives its negative. -/
def stageGame (P : ∀ s, (∀ i, A s i) → FinDist S) (r : ∀ s, (∀ i, A s i) → ℝ)
    (β : ℝ≥0) (v : S → ℝ) (s : S) : StrategicGame (Fin 2) (A s) ℝ where
  payoff i a := if i = 0 then r s a + (β : ℝ) * (P s a).expect v
    else -(r s a + (β : ℝ) * (P s a).expect v)

variable (P : ∀ s, (∀ i, A s i) → FinDist S) (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

omit [(s : S) → (i : Fin 2) → Fintype (A s i)] [∀ (s : S) (i : Fin 2), Nonempty (A s i)] in
@[simp] lemma stageGame_payoff_zero (v : S → ℝ) (s : S) :
    (stageGame P r β v s).payoff 0 = fun a ↦ r s a + (β : ℝ) * (P s a).expect v :=
  funext fun _ ↦ by simp [stageGame]

omit [(s : S) → (i : Fin 2) → Fintype (A s i)] [∀ (s : S) (i : Fin 2), Nonempty (A s i)] in
@[simp] lemma stageGame_payoff_one (v : S → ℝ) (s : S) :
    (stageGame P r β v s).payoff 1 = fun a ↦ -(r s a + (β : ℝ) * (P s a).expect v) :=
  funext fun _ ↦ by simp [stageGame]

/-- The stage game's expected payoff under a stationary profile is exactly one
stationary `step`: this is `finiteExpectedPayoff_eq_discountedContinuation` read at
the stage game. -/
theorem finiteExpectedPayoff_zero_eq_step (v : S → ℝ) (s : S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) :
    (stageGame P r β v s).finiteExpectedPayoff 0 (σ s) =
      StationaryEvaluation.step P σ r β v s :=
  finiteExpectedPayoff_eq_discountedContinuation P σ r s (β : ℝ) v
    (stageGame P r β v s) 0 (stageGame_payoff_zero P r β v s)

/-- `step` at a state depends on a stationary profile only through its value at
that state, and there it is the stage game's expected payoff. -/
theorem step_eq_finiteExpectedPayoff_of_apply_eq (v : S → ℝ) (s : S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) {ρ : FiniteMixedStrategy (A s)}
    (h : σ s = ρ) :
    StationaryEvaluation.step P σ r β v s =
      (stageGame P r β v s).finiteExpectedPayoff 0 ρ := by
  have h1 := finiteExpectedPayoff_zero_eq_step P r β v s σ
  rw [h] at h1
  exact h1.symm

/-- Replacing a stationary profile at one state makes `step` at that state the
stage game's expected payoff under the replacement profile. -/
theorem step_update_apply (v : S → ℝ) (s : S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (ρ : FiniteMixedStrategy (A s)) :
    StationaryEvaluation.step P (Function.update σ s ρ) r β v s =
      (stageGame P r β v s).finiteExpectedPayoff 0 ρ :=
  step_eq_finiteExpectedPayoff_of_apply_eq P r β v s _ (Function.update_self ..)

/-! ### Saddle profiles and the Shapley operator -/

/-- A mixed profile is a saddle point of a two-player game for player `0`'s expected
payoff: player `0` cannot raise it, player `1` cannot lower it, by a unilateral
change of mixed action. -/
def IsStageSaddle (s : S) (G : StrategicGame (Fin 2) (A s) ℝ)
    (σ : FiniteMixedStrategy (A s)) : Prop :=
  (∀ τ : FinDist (A s 0), G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤
    G.finiteExpectedPayoff 0 σ) ∧
  ∀ τ : FinDist (A s 1), G.finiteExpectedPayoff 0 σ ≤
    G.finiteExpectedPayoff 0 (Function.update σ 1 τ)

omit [DecidableEq S] in
/-- Every stage game has a saddle mixed profile, by the library's finite minimax
theorem `exists_saddlePoint_finiteExpectedPayoff`. -/
theorem exists_isStageSaddle (v : S → ℝ) (s : S) :
    ∃ σ : FiniteMixedStrategy (A s), IsStageSaddle s (stageGame P r β v s) σ :=
  (stageGame P r β v s).exists_saddlePoint_finiteExpectedPayoff

/-- A chosen saddle profile for the stage game at `(v, s)`. -/
def saddleProfile (v : S → ℝ) (s : S) : FiniteMixedStrategy (A s) :=
  Classical.choose (exists_isStageSaddle P r β v s)

theorem isStageSaddle_saddleProfile (v : S → ℝ) (s : S) :
    IsStageSaddle s (stageGame P r β v s) (saddleProfile P r β v s) :=
  Classical.choose_spec (exists_isStageSaddle P r β v s)

/-- Two profiles that differ only by swapping in each other's components at the
two players agree. -/
private lemma update_one_eq_update_zero {α : Fin 2 → Type*} (σ τ : ∀ i, α i) :
    Function.update σ 1 (τ 1) = Function.update τ 0 (σ 0) := by
  funext i
  fin_cases i <;> simp

/-- The one-shot Shapley operator: the common saddle payoff of the stage game at
each state. -/
def shapleyOperator (v : S → ℝ) (s : S) : ℝ :=
  (stageGame P r β v s).finiteExpectedPayoff 0 (saddleProfile P r β v s)

/-- One stationary `step` under the statewise saddle profile is the Shapley
operator. -/
theorem step_saddleProfile_eq (v : S → ℝ) (s : S) :
    StationaryEvaluation.step P (fun s ↦ saddleProfile P r β v s) r β v s =
      shapleyOperator P r β v s :=
  (finiteExpectedPayoff_zero_eq_step P r β v s _).symm

/-- **All saddle profiles give the same stage payoff.** If `σ` is a saddle profile
of the stage game at `(v, s)`, its expected payoff is the Shapley operator there:
compare `σ` against the chosen saddle profile through the common profile obtained
by swapping in each other's components, in both directions. -/
theorem finiteExpectedPayoff_eq_shapleyOperator_of_isStageSaddle (v : S → ℝ) (s : S)
    {σ : FiniteMixedStrategy (A s)} (hσ : IsStageSaddle s (stageGame P r β v s) σ) :
    (stageGame P r β v s).finiteExpectedPayoff 0 σ = shapleyOperator P r β v s := by
  set τ := saddleProfile P r β v s with hτ
  have hτs := isStageSaddle_saddleProfile P r β v s
  have heq : Function.update σ 1 (τ 1) = Function.update τ 0 (σ 0) :=
    update_one_eq_update_zero σ τ
  have heq' : Function.update τ 1 (σ 1) = Function.update σ 0 (τ 0) :=
    update_one_eq_update_zero τ σ
  apply le_antisymm
  · calc (stageGame P r β v s).finiteExpectedPayoff 0 σ
        ≤ (stageGame P r β v s).finiteExpectedPayoff 0 (Function.update σ 1 (τ 1)) :=
          hσ.2 (τ 1)
      _ = (stageGame P r β v s).finiteExpectedPayoff 0 (Function.update τ 0 (σ 0)) := by
          rw [heq]
      _ ≤ (stageGame P r β v s).finiteExpectedPayoff 0 τ := hτs.1 (σ 0)
      _ = shapleyOperator P r β v s := rfl
  · calc shapleyOperator P r β v s
        = (stageGame P r β v s).finiteExpectedPayoff 0 τ := rfl
      _ ≤ (stageGame P r β v s).finiteExpectedPayoff 0 (Function.update τ 1 (σ 1)) :=
          hτs.2 (σ 1)
      _ = (stageGame P r β v s).finiteExpectedPayoff 0 (Function.update σ 0 (τ 0)) := by
          rw [heq']
      _ ≤ (stageGame P r β v s).finiteExpectedPayoff 0 σ := hσ.1 (τ 0)

/-- **Saddle inequalities in `step` form.** At every state there is a stationary
profile whose one `step` is the Shapley operator, which no unilateral update of
player `0` at that state can raise and no unilateral update of player `1` at that
state can lower. -/
theorem exists_saddle_step (v : S → ℝ) (s : S) :
    ∃ σ : ∀ s, FiniteMixedStrategy (A s),
      StationaryEvaluation.step P σ r β v s = shapleyOperator P r β v s ∧
      (∀ τ : FinDist (A s 0),
        StationaryEvaluation.step P
          (Function.update σ s (Function.update (σ s) 0 τ)) r β v s ≤
          shapleyOperator P r β v s) ∧
      ∀ τ : FinDist (A s 1),
        shapleyOperator P r β v s ≤
          StationaryEvaluation.step P
            (Function.update σ s (Function.update (σ s) 1 τ)) r β v s := by
  refine ⟨fun s ↦ saddleProfile P r β v s, step_saddleProfile_eq P r β v s, ?_, ?_⟩
  · intro τ
    rw [step_update_apply]
    exact (isStageSaddle_saddleProfile P r β v s).1 τ
  · intro τ
    rw [step_update_apply]
    exact (isStageSaddle_saddleProfile P r β v s).2 τ

/-! ### Contraction and the fixed point -/

/-- One direction of the contraction estimate at a state: compare the saddle
profile for `v` against the saddle profile for `w` through their common swapped
profile; the stage-payoff difference there is `β` times a transported difference. -/
theorem shapleyOperator_sub_le (v w : S → ℝ) (s : S) :
    shapleyOperator P r β v s - shapleyOperator P r β w s ≤ (β : ℝ) * ‖v - w‖ := by
  set σ := saddleProfile P r β v s with hσ
  set τ := saddleProfile P r β w s with hτ
  set ρ := Function.update σ 1 (τ 1) with hρ
  have heq : ρ = Function.update τ 0 (σ 0) := update_one_eq_update_zero σ τ
  have hA : shapleyOperator P r β v s ≤
      (stageGame P r β v s).finiteExpectedPayoff 0 ρ :=
    (isStageSaddle_saddleProfile P r β v s).2 (τ 1)
  have hB : (stageGame P r β w s).finiteExpectedPayoff 0 ρ ≤
      shapleyOperator P r β w s := by
    rw [heq]
    exact (isStageSaddle_saddleProfile P r β w s).1 (σ 0)
  -- Evaluate both stage payoffs as `step`s of one common stationary profile
  -- that plays the swapped profile `ρ` at `s`.
  set γ : ∀ t, FiniteMixedStrategy (A t) :=
    Function.update (fun t ↦ saddleProfile P r β v t) s ρ with hγ
  have hstepv : StationaryEvaluation.step P γ r β v s =
      (stageGame P r β v s).finiteExpectedPayoff 0 ρ :=
    step_update_apply P r β v s _ ρ
  have hstepw : StationaryEvaluation.step P γ r β w s =
      (stageGame P r β w s).finiteExpectedPayoff 0 ρ :=
    step_update_apply P r β w s _ ρ
  have hdiff := StationaryEvaluation.step_sub_apply P γ r β v w s
  have habs := StationaryEvaluation.abs_transport_apply_le P γ (v - w) s
  have hβnn : (0 : ℝ) ≤ β := β.coe_nonneg
  have hle : (β : ℝ) * StationaryEvaluation.transport P γ (v - w) s ≤
      (β : ℝ) * ‖v - w‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hβnn
  linarith

/-- The Shapley operator is nonexpansive up to the factor `β` in the sup norm. -/
theorem norm_shapleyOperator_sub_le (v w : S → ℝ) :
    ‖shapleyOperator P r β v - shapleyOperator P r β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := shapleyOperator_sub_le P r β v w s
  have h2 := shapleyOperator_sub_le P r β w v s
  rw [norm_sub_rev w v] at h2
  constructor <;> linarith

/-- The Shapley operator is a `β`-contraction when `β < 1`. -/
theorem shapley_contractingWith (hβ : β < 1) :
    ContractingWith β (shapleyOperator P r β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ by
    simpa only [dist_eq_norm] using norm_shapleyOperator_sub_le P r β v w⟩

/-- The Shapley value: the unique fixed point of the Shapley operator. -/
def shapleyValue (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint _ (shapley_contractingWith P r β hβ)

/-- The Shapley value solves the Shapley equation. -/
theorem shapleyOperator_shapleyValue (hβ : β < 1) :
    shapleyOperator P r β (shapleyValue P r β hβ) = shapleyValue P r β hβ :=
  (shapley_contractingWith P r β hβ).fixedPoint_isFixedPt

/-- The Shapley equation has no other solution. -/
theorem eq_shapleyValue_of_shapleyOperator_eq (hβ : β < 1) {v : S → ℝ}
    (hv : shapleyOperator P r β v = v) : v = shapleyValue P r β hβ :=
  (shapley_contractingWith P r β hβ).fixedPoint_unique hv

/-- Residual bound: a trial table is within its one-step Shapley residual divided
by `1 - β` of the Shapley value. -/
theorem norm_sub_shapleyValue_le (hβ : β < 1) (v : S → ℝ) :
    ‖v - shapleyValue P r β hβ‖ ≤ ‖v - shapleyOperator P r β v‖ / (1 - (β : ℝ)) := by
  have h := (shapley_contractingWith P r β hβ).dist_fixedPoint_le v
  simpa only [dist_eq_norm, shapleyValue] using h

/-! ### Composition with stationary evaluation and the deviation bounds -/

/-- The stationary profile that plays a stage saddle profile at the Shapley value
in every state. -/
def saddleStationaryProfile (hβ : β < 1) : ∀ s, FiniteMixedStrategy (A s) :=
  fun s ↦ saddleProfile P r β (shapleyValue P r β hβ) s

/-- At the Shapley value, one `step` under the saddle stationary profile is the
value itself. -/
theorem step_saddleStationaryProfile (hβ : β < 1) :
    StationaryEvaluation.step P (saddleStationaryProfile P r β hβ) r β
      (shapleyValue P r β hβ) = shapleyValue P r β hβ := by
  funext s
  exact (step_saddleProfile_eq P r β (shapleyValue P r β hβ) s).trans
    (congrFun (shapleyOperator_shapleyValue P r β hβ) s)

/-- The Shapley value is the stationary value of the saddle stationary profile:
apply `StationaryEvaluation.eq_value_of_step_eq` to the fixed-point equation. -/
theorem shapleyValue_eq_stationary_value (hβ : β < 1) :
    shapleyValue P r β hβ =
      StationaryEvaluation.value P (saddleStationaryProfile P r β hβ) r β hβ :=
  StationaryEvaluation.eq_value_of_step_eq P _ r β hβ
    (step_saddleStationaryProfile P r β hβ)

/-- **The `#165` composition, uniform form.** If one `step` under another
stationary profile `τ`, followed by the Shapley value, gains at most the constant
`ε` at every state, then the stationary value of `τ` exceeds the Shapley value by
at most `ε / (1 - β)`. This applies
`StationaryEvaluation.value_le_add_of_step_le` at the saddle profile; it does not
reprove it. -/
theorem stationary_value_le_add_of_step_le (hβ : β < 1)
    (τ : ∀ s, FiniteMixedStrategy (A s)) {ε : ℝ}
    (h : ∀ s, StationaryEvaluation.step P τ r β (shapleyValue P r β hβ) s ≤
      shapleyValue P r β hβ s + ε) (s : S) :
    StationaryEvaluation.value P τ r β hβ s ≤
      shapleyValue P r β hβ s + ε / (1 - (β : ℝ)) := by
  have h' : ∀ s, StationaryEvaluation.step P τ r β
      (StationaryEvaluation.value P (saddleStationaryProfile P r β hβ) r β hβ) s ≤
      StationaryEvaluation.value P (saddleStationaryProfile P r β hβ) r β hβ s + ε := by
    simpa only [← shapleyValue_eq_stationary_value P r β hβ] using h
  have := StationaryEvaluation.value_le_add_of_step_le P
    (saddleStationaryProfile P r β hβ) r β hβ τ h' s
  rwa [← shapleyValue_eq_stationary_value P r β hβ] at this

/-- With no one-step gain against the Shapley value there is no gain at all from
switching to `τ` for good. -/
theorem stationary_value_le_shapleyValue_of_step_le (hβ : β < 1)
    (τ : ∀ s, FiniteMixedStrategy (A s))
    (h : ∀ s, StationaryEvaluation.step P τ r β (shapleyValue P r β hβ) s ≤
      shapleyValue P r β hβ s) :
    StationaryEvaluation.value P τ r β hβ ≤ shapleyValue P r β hβ := by
  intro s
  have := stationary_value_le_add_of_step_le P r β hβ τ (ε := 0)
    (fun t ↦ by linarith [h t]) s
  simpa using this

/-- **The `#1023` composition, state-dependent form.** If the one-step residual of
the Shapley value under `τ` is bounded pointwise by a table `ε`, the stationary
value of `τ` exceeds the Shapley value at each state by at most the discounted
transport of `ε` along `τ` itself. This applies
`StationaryEvaluation.value_le_add_tsum_of_residual_le`; it does not reprove it. -/
theorem stationary_value_le_add_tsum_of_residual_le (hβ : β < 1)
    (τ : ∀ s, FiniteMixedStrategy (A s)) {ε : S → ℝ}
    (h : ∀ s, StationaryEvaluation.step P τ r β (shapleyValue P r β hβ) s -
      shapleyValue P r β hβ s ≤ ε s) (s : S) :
    StationaryEvaluation.value P τ r β hβ s ≤ shapleyValue P r β hβ s +
      ∑' t, (β : ℝ) ^ t * (StationaryEvaluation.transport P τ)^[t] ε s :=
  StationaryEvaluation.value_le_add_tsum_of_residual_le P τ r β hβ
    (v := shapleyValue P r β hβ) (ε := ε) (fun s ↦ h s) s

end MathEconLib.GameTheory.StrategicGame.ShapleyOperator
