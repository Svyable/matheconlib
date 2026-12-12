/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discounted stochastic games: the Shapley operator from stage-game values

This file compounds the finite Bellman contraction pattern
(`MathEconLib.DynamicProgramming.Bellman`) with finite zero-sum stage games.
The bridge is:

`finite minimax certificate → Shapley contraction → checkable error bound`.

## Exact scope (what is proved, what is an input)

* **Proved here.** A saddle-value certificate for a finite matrix game
  (`IsValue`: one mixed strategy guarantees at least `v` against every reply,
  another caps the payoff at `v` against every reply) determines `v` uniquely,
  is `1`-Lipschitz in the entries (entrywise domination up to a constant
  passes to values), and inherits two-sided entry bounds. The symmetric
  `2 × 2` game with diagonal `p` and off-diagonal `q` has value `(p + q) / 2`,
  certified by uniform play on both sides.
* **Input, not proved here.** For a general finite stage game, *existence* of
  a value is von Neumann's finite minimax theorem. It enters below as the
  explicit hypothesis `hcert` (a stage-value operator together with a
  certificate at every continuation value and state); no minimax existence
  theorem is claimed. The two-state matching-pennies example discharges
  `hcert` unconditionally from the symmetric `2 × 2` certificate.
* **Proved from `hcert`.** The Shapley operator is a `β`-contraction in the
  sup norm, hence has a unique fixed point (the value function, packaged as
  an `∃!`), value iteration converges to it, and the residual
  `‖v - T v‖ / (1 - β)` is a checkable certificate for `‖v - v*‖`, with the
  a priori geometric iterate bound. Bounded rewards give the two-sided
  payoff bound `‖v*‖ ≤ R / (1 - β)`.

## Main definitions

* `MixedWeights`, `expectedPayoff`, `IsValue`: mixed strategies, bilinear
  payoff, and the saddle-value certificate.
* `DiscountedStochasticGame`, `stageMatrix`: finite states/actions, rewards,
  transition weights, and the one-stage matrix at a continuation value.
* `valueFunction`: the unique fixed point of a certified Shapley operator.

## Main statements

* `IsValue.unique`, `IsValue.le_of_entrywise_le_add`, `IsValue.mem_Icc`:
  uniqueness, entrywise Lipschitz comparison, and two-sided bounds.
* `isValue_symmetric_two`: the symmetric `2 × 2` value `(p + q) / 2`.
* `shapley_contractingWith`, `existsUnique_fixedPoint`,
  `norm_sub_valueFunction_le`, `norm_iterate_sub_valueFunction_le`,
  `norm_valueFunction_le_of_reward_bound`: contraction, uniqueness
  packaging, residual and iterate error bounds, payoff bound.
* `matchingPennies_valueFunction_zero`, `matchingPennies_valueFunction_one`:
  the two-state dynamic matching-pennies values are `2 / 3` and `2` at
  discount `1 / 2`, although the static matching-pennies value is `0`
  (`isValue_matchingPennies_static`).

## References

* Lloyd S. Shapley (1953), "Stochastic Games", *PNAS* 39(10), 1095–1100.
  <https://doi.org/10.1073/pnas.39.10.1095>
* John von Neumann (1928), "Zur Theorie der Gesellschaftsspiele",
  *Mathematische Annalen* 100, 295–320. (Finite minimax existence: the
  `hcert` input above, not reproved here.)
-/

@[expose] public section

namespace MathEconLib.GameTheory.StochasticGame

open Finset NNReal

/-! ## Finite zero-sum matrix games: value certificates -/

/-- Mixed strategies on a finite action set: nonnegative weights summing to one. -/
abbrev MixedWeights (A : Type*) [Fintype A] : Type _ :=
  { p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 }

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Expected payoff of a payoff matrix under independent mixed strategies.
Player 1 (rows) maximizes, player 2 (columns) minimizes. -/
def expectedPayoff (M : A → B → ℝ) (x : MixedWeights A) (y : MixedWeights B) : ℝ :=
  ∑ a, ∑ b, x.1 a * y.1 b * M a b

/-- `v` is the value of `M`, certified by a guaranteeing row strategy and a
capping column strategy. Existence of such a certificate for every finite
`M` is the finite minimax theorem; it is an input wherever used below. -/
def IsValue (M : A → B → ℝ) (v : ℝ) : Prop :=
  (∃ x : MixedWeights A, ∀ y : MixedWeights B, v ≤ expectedPayoff M x y) ∧
    ∃ y : MixedWeights B, ∀ x : MixedWeights A, expectedPayoff M x y ≤ v

/-- The expected payoff of a constant matrix is that constant: mixed weights
are convex combinations. -/
theorem expectedPayoff_const (c : ℝ) (x : MixedWeights A) (y : MixedWeights B) :
    expectedPayoff (fun _ _ ↦ c) x y = c := by
  simp only [expectedPayoff, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  rw [x.2.2, y.2.2]
  ring

/-- The bilinear payoff of entrywise-bounded matrices inherits the bound:
a convex combination of entries `≤ c` is `≤ c`. -/
theorem expectedPayoff_le_of_entrywise_le {M : A → B → ℝ} {c : ℝ}
    (hM : ∀ a b, M a b ≤ c) (x : MixedWeights A) (y : MixedWeights B) :
    expectedPayoff M x y ≤ c := by
  have h : expectedPayoff M x y ≤ ∑ a, ∑ b, x.1 a * y.1 b * c := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hM a b)
      (mul_nonneg (x.2.1 a) (y.2.1 b))
  refine h.trans_eq ?_
  exact expectedPayoff_const c x y

/-- The bilinear payoff of entrywise-bounded matrices inherits the lower bound. -/
theorem le_expectedPayoff_of_entrywise_le {M : A → B → ℝ} {c : ℝ}
    (hM : ∀ a b, c ≤ M a b) (x : MixedWeights A) (y : MixedWeights B) :
    c ≤ expectedPayoff M x y := by
  have h : (∑ a, ∑ b, x.1 a * y.1 b * c) ≤ expectedPayoff M x y := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hM a b)
      (mul_nonneg (x.2.1 a) (y.2.1 b))
  refine (le_of_eq ?_).trans h
  exact (expectedPayoff_const c x y).symm

namespace IsValue

/-- A value certificate determines the value uniquely: the guaranteeing
strategy for one certificate played against the capping strategy for the
other squeezes the two values together. -/
theorem unique {M : A → B → ℝ} {v w : ℝ} (hv : IsValue M v) (hw : IsValue M w) :
    v = w := by
  obtain ⟨⟨x, hx⟩, ⟨y', hy'⟩⟩ := hv
  obtain ⟨⟨x', hx'⟩, ⟨y, hy⟩⟩ := hw
  exact le_antisymm ((hx y).trans (hy x)) ((hx' y').trans (hy' x'))

/-- Entrywise domination up to a constant passes to values: values are
`1`-Lipschitz in the sup norm on entries. This is the minimax half of the
Shapley contraction. -/
theorem le_of_entrywise_le_add {M M' : A → B → ℝ} {v v' c : ℝ}
    (hMM' : ∀ a b, M a b ≤ M' a b + c) (hv : IsValue M v) (hv' : IsValue M' v') :
    v ≤ v' + c := by
  obtain ⟨⟨x, hx⟩, _⟩ := hv
  obtain ⟨_, ⟨y, hy⟩⟩ := hv'
  refine (hx y).trans ?_
  have h : expectedPayoff M x y ≤ expectedPayoff (fun a b ↦ M' a b + c) x y := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hMM' a b) (mul_nonneg (x.2.1 a) (y.2.1 b))
  refine h.trans ?_
  have hsplit : expectedPayoff (fun a b ↦ M' a b + c) x y
      = expectedPayoff M' x y + c := by
    have hconst := expectedPayoff_const c x y
    simp only [expectedPayoff, mul_add, Finset.sum_add_distrib] at hconst ⊢
    rw [hconst]
  rw [hsplit]
  linarith [hy x]

/-- Two-sided payoff bounds: a value lies between the smallest and largest
entry bounds of its matrix. -/
theorem mem_Icc {M : A → B → ℝ} {v lo hi : ℝ} (hv : IsValue M v)
    (hlo : ∀ a b, lo ≤ M a b) (hhi : ∀ a b, M a b ≤ hi) : v ∈ Set.Icc lo hi := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hv
  exact ⟨(le_expectedPayoff_of_entrywise_le hlo x y).trans (hy x),
    (hx y).trans (expectedPayoff_le_of_entrywise_le hhi x y)⟩

end IsValue

/-- Uniform weights on two actions. -/
noncomputable def uniformTwo : MixedWeights (Fin 2) :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp⟩

/-- Finite minimax for the symmetric `2 × 2` game, proved directly: diagonal
`p`, off-diagonal `q`, value `(p + q) / 2`, certified by uniform play.
Uniform play makes the payoff constant against every reply. -/
theorem isValue_symmetric_two (p q : ℝ) :
    IsValue (fun a b : Fin 2 ↦ if a = b then p else q) ((p + q) / 2) := by
  have key : ∀ y : MixedWeights (Fin 2),
      expectedPayoff (fun a b : Fin 2 ↦ if a = b then p else q) uniformTwo y
        = (p + q) / 2 := by
    intro y
    have hy := y.2.2
    rw [Fin.sum_univ_two] at hy
    simp only [expectedPayoff, uniformTwo, Fin.sum_univ_two]
    norm_num
    linear_combination (p + q) / 2 * hy
  have key' : ∀ x : MixedWeights (Fin 2),
      expectedPayoff (fun a b : Fin 2 ↦ if a = b then p else q) x uniformTwo
        = (p + q) / 2 := by
    intro x
    have hx := x.2.2
    rw [Fin.sum_univ_two] at hx
    simp only [expectedPayoff, uniformTwo, Fin.sum_univ_two]
    norm_num
    linear_combination (p + q) / 2 * hx
  exact ⟨⟨uniformTwo, fun y ↦ (key y).ge⟩, ⟨uniformTwo, fun x ↦ (key' x).le⟩⟩

/-- The static matching-pennies game has value `0`. -/
theorem isValue_matchingPennies_static :
    IsValue (fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1) 0 := by
  simpa using isValue_symmetric_two 1 (-1)

/-! ## Discounted stochastic games and the Shapley operator -/

/-- A finite discounted zero-sum stochastic game: rewards and transition
weights for every state and action pair. The discount factor is a theorem
hypothesis, not part of the raw game data. -/
structure DiscountedStochasticGame (S A B : Type*) [Fintype S] where
  /-- Immediate reward to player 1. -/
  reward : S → A → B → ℝ
  /-- Transition weights over next states. -/
  transition : S → A → B → S → ℝ
  transition_nonneg : ∀ s a b s', 0 ≤ transition s a b s'
  transition_sum : ∀ s a b, ∑ s', transition s a b s' = 1

variable {S : Type*} [Fintype S] (G : DiscountedStochasticGame S A B) (β : ℝ≥0)

namespace DiscountedStochasticGame

/-- The one-stage payoff matrix at state `s` and continuation value `v`:
immediate reward plus discounted expected continuation. -/
def stageMatrix (v : S → ℝ) (s : S) (a : A) (b : B) : ℝ :=
  G.reward s a b + (β : ℝ) * ∑ s', G.transition s a b s' * v s'

omit [Fintype A] [Fintype B] in
/-- Stage matrices at two continuation values differ entrywise by at most
`β * ‖v - w‖`: the continuation is an average, so it cannot amplify the
sup-norm gap. -/
theorem stageMatrix_sub_le (v w : S → ℝ) (s : S) (a : A) (b : B) :
    G.stageMatrix β v s a b - G.stageMatrix β w s a b ≤ (β : ℝ) * ‖v - w‖ := by
  have hsum : ∑ s', G.transition s a b s' * v s'
      - ∑ s', G.transition s a b s' * w s'
      ≤ ‖v - w‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ s', (G.transition s a b s' * v s' - G.transition s a b s' * w s')
        = ∑ s', G.transition s a b s' * (v s' - w s') := by
          refine Finset.sum_congr rfl fun s' _ ↦ by ring
      _ ≤ ∑ s', G.transition s a b s' * ‖v - w‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (G.transition_nonneg s a b s')
          exact (le_abs_self _).trans (by
            have h := norm_le_pi_norm (v - w) s'
            rwa [Pi.sub_apply, Real.norm_eq_abs] at h)
      _ = ‖v - w‖ := by rw [← Finset.sum_mul, G.transition_sum s a b, one_mul]
  simp only [DiscountedStochasticGame.stageMatrix]
  have hβ := mul_le_mul_of_nonneg_left hsum β.coe_nonneg
  linarith

end DiscountedStochasticGame

section CertifiedOperator

variable (T : (S → ℝ) → S → ℝ)
  (hcert : ∀ v s, IsValue (G.stageMatrix β v s) (T v s))

include G β T hcert in
/-- The Shapley operator contracts: entrywise stage comparison
(`stageMatrix_sub_le`) composed with value comparison
(`IsValue.le_of_entrywise_le_add`). -/
theorem norm_shapley_sub_le (v w : S → ℝ) :
    ‖T v - T w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  have hle : ∀ u u' : S → ℝ, T u s - T u' s ≤ (β : ℝ) * ‖u - u'‖ := by
    intro u u'
    have h := IsValue.le_of_entrywise_le_add
      (M := G.stageMatrix β u s) (M' := G.stageMatrix β u' s)
      (c := (β : ℝ) * ‖u - u'‖)
      (fun a b ↦ by
        have := G.stageMatrix_sub_le β u u' s a b
        linarith)
      (hcert u s) (hcert u' s)
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hrev := hle w v
  rw [norm_sub_rev w v] at hrev
  exact ⟨by linarith, hle v w⟩

include G β T hcert in
/-- A certified Shapley operator with discount below one is a contraction. -/
theorem shapley_contractingWith (hβ : β < 1) : ContractingWith β T :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ by
    simpa only [dist_eq_norm] using norm_shapley_sub_le G β T hcert v w⟩

include G β T hcert in
/-- The value function: the unique fixed point of the certified Shapley
operator. -/
noncomputable def valueFunction (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint T (shapley_contractingWith G β T hcert hβ)

include G β T hcert in
theorem shapley_valueFunction (hβ : β < 1) :
    T (valueFunction G β T hcert hβ) = valueFunction G β T hcert hβ :=
  (shapley_contractingWith G β T hcert hβ).fixedPoint_isFixedPt

include G β T hcert in
/-- Uniqueness packaging: every fixed point of the Shapley operator is the
value function. -/
theorem eq_valueFunction (hβ : β < 1) {v : S → ℝ} (hv : T v = v) :
    v = valueFunction G β T hcert hβ :=
  (shapley_contractingWith G β T hcert hβ).fixedPoint_unique hv

include G β T hcert in
/-- Uniqueness packaging as an `∃!`: the Shapley equation has exactly one
solution. -/
theorem existsUnique_fixedPoint (hβ : β < 1) :
    ∃! v : S → ℝ, T v = v :=
  ⟨valueFunction G β T hcert hβ, shapley_valueFunction G β T hcert hβ,
    fun _v hv ↦ eq_valueFunction G β T hcert hβ hv⟩

include G β T hcert in
/-- Checkable error bound: the Shapley residual at any candidate `v`
certifies its sup-norm distance to the value function. -/
theorem norm_sub_valueFunction_le (hβ : β < 1) (v : S → ℝ) :
    ‖v - valueFunction G β T hcert hβ‖ ≤ ‖v - T v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, valueFunction] using
    (shapley_contractingWith G β T hcert hβ).dist_fixedPoint_le v

include G β T hcert in
/-- A priori geometric error bound for Shapley value iteration. -/
theorem norm_iterate_sub_valueFunction_le (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖T^[n] v - valueFunction G β T hcert hβ‖
      ≤ ‖v - T v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, valueFunction] using
    (shapley_contractingWith G β T hcert hβ).apriori_dist_iterate_fixedPoint_le v n

include G β T hcert in
/-- Shapley value iteration converges from every initial value function. -/
theorem tendsto_iterate_valueFunction (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ T^[n] v) Filter.atTop
      (nhds (valueFunction G β T hcert hβ)) :=
  (shapley_contractingWith G β T hcert hβ).tendsto_iterate_fixedPoint v

include G β T hcert in
/-- Two-sided payoff bound: rewards bounded by `R` in absolute value give
`‖v*‖ ≤ R / (1 - β)`, via the residual certificate at `0` and the
two-sided stage-value bounds there. -/
theorem norm_valueFunction_le_of_reward_bound (hβ : β < 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ s a b, |G.reward s a b| ≤ R) :
    ‖valueFunction G β T hcert hβ‖ ≤ R / (1 - (β : ℝ)) := by
  have hT0 : ‖T 0‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro s
    have hmem := (hcert 0 s).mem_Icc (lo := -R) (hi := R)
      (fun a b ↦ by
        have h := (abs_le.mp (hR s a b)).1
        simpa [DiscountedStochasticGame.stageMatrix] using h)
      (fun a b ↦ by
        have h := (abs_le.mp (hR s a b)).2
        simpa [DiscountedStochasticGame.stageMatrix] using h)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hmem.1, hmem.2⟩
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  calc ‖valueFunction G β T hcert hβ‖
      = ‖(0 : S → ℝ) - valueFunction G β T hcert hβ‖ := by simp
    _ ≤ ‖(0 : S → ℝ) - T 0‖ / (1 - (β : ℝ)) :=
        norm_sub_valueFunction_le G β T hcert hβ 0
    _ ≤ R / (1 - (β : ℝ)) := by
        gcongr
        simpa using hT0

end CertifiedOperator

/-! ## Example: two-state dynamic matching pennies

State `0` plays matching pennies (reward `+1` on a match, `-1` on a
mismatch); a match moves to state `1`, a mismatch stays in state `0`.
State `1` pays `1` and self-loops. At discount `1 / 2` the values are
`2 / 3` and `2`: state `1` solves `v = 1 + v / 2`, and state `0` is the
symmetric game with diagonal `1 + v₁ / 2 = 2` and off-diagonal
`-1 + v₀ / 2 = -2 / 3`, value `(2 - 2 / 3) / 2 = 2 / 3`. The static
matching-pennies value is `0` (`isValue_matchingPennies_static`); the
state transition is what moves the value. The stage certificates are
discharged unconditionally by `isValue_symmetric_two`, so this example
needs no minimax input. -/

/-- The two-state dynamic matching-pennies game. -/
def matchingPennies : DiscountedStochasticGame (Fin 2) (Fin 2) (Fin 2) where
  reward s a b := if s = 0 then (if a = b then 1 else -1) else 1
  transition s a b s' :=
    if s = 0 then
      (if a = b then (if s' = 1 then 1 else 0) else (if s' = 0 then 1 else 0))
    else (if s' = 1 then 1 else 0)
  transition_nonneg s a b s' := by
    fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases s' <;> norm_num
  transition_sum s a b := by
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp

/-- Discount factor `1 / 2` for the example. -/
noncomputable def matchingPenniesDiscount : ℝ≥0 := 1 / 2

/-- The Shapley operator of the example, in closed form: state `0` is the
symmetric game with diagonal `1 + v 1 / 2` and off-diagonal `-1 + v 0 / 2`;
state `1` is the constant game `1 + v 1 / 2`. -/
noncomputable def matchingPenniesOperator (v : Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then ((1 + v 1 / 2) + (-1 + v 0 / 2)) / 2 else 1 + v 1 / 2

theorem matchingPennies_stageMatrix_zero (v : Fin 2 → ℝ) (a b : Fin 2) :
    matchingPennies.stageMatrix matchingPenniesDiscount v 0 a b
      = if a = b then 1 + v 1 / 2 else -1 + v 0 / 2 := by
  fin_cases a <;> fin_cases b <;>
    simp [DiscountedStochasticGame.stageMatrix, matchingPennies,
      matchingPenniesDiscount] <;> ring

theorem matchingPennies_stageMatrix_one (v : Fin 2 → ℝ) (a b : Fin 2) :
    matchingPennies.stageMatrix matchingPenniesDiscount v 1 a b
      = 1 + v 1 / 2 := by
  fin_cases a <;> fin_cases b <;>
    simp [DiscountedStochasticGame.stageMatrix, matchingPennies,
      matchingPenniesDiscount] <;> ring

/-- Stage certificates for the example, unconditional: symmetric `2 × 2`
value in state `0`, constant game in state `1`. -/
theorem matchingPennies_cert (v : Fin 2 → ℝ) (s : Fin 2) :
    IsValue (matchingPennies.stageMatrix matchingPenniesDiscount v s)
      (matchingPenniesOperator v s) := by
  fin_cases s
  · change IsValue (matchingPennies.stageMatrix matchingPenniesDiscount v 0)
      (matchingPenniesOperator v 0)
    have h : matchingPennies.stageMatrix matchingPenniesDiscount v 0
        = fun a b : Fin 2 ↦ if a = b then 1 + v 1 / 2 else -1 + v 0 / 2 :=
      funext fun a ↦ funext fun b ↦ matchingPennies_stageMatrix_zero v a b
    rw [h]
    simpa [matchingPenniesOperator] using
      isValue_symmetric_two (1 + v 1 / 2) (-1 + v 0 / 2)
  · change IsValue (matchingPennies.stageMatrix matchingPenniesDiscount v 1)
      (matchingPenniesOperator v 1)
    have h : matchingPennies.stageMatrix matchingPenniesDiscount v 1
        = fun _ _ : Fin 2 ↦ 1 + v 1 / 2 :=
      funext fun a ↦ funext fun b ↦ matchingPennies_stageMatrix_one v a b
    rw [h]
    refine ⟨⟨uniformTwo, fun y ↦ ?_⟩, ⟨uniformTwo, fun x ↦ ?_⟩⟩ <;>
      simp [matchingPenniesOperator, expectedPayoff_le_of_entrywise_le,
        le_expectedPayoff_of_entrywise_le]

/-- The candidate values `2 / 3` in state `0` and `2` in state `1` solve
the Shapley equation, by direct substitution. -/
theorem matchingPenniesOperator_fixed :
    matchingPenniesOperator (fun s ↦ if s = 0 then 2 / 3 else 2)
      = fun s ↦ if s = 0 then 2 / 3 else 2 := by
  funext s
  fin_cases s <;> simp [matchingPenniesOperator] <;> norm_num

/-- The value function of dynamic matching pennies at discount `1 / 2`,
pinned by uniqueness (`eq_valueFunction`) against the explicit solution. -/
theorem matchingPennies_valueFunction :
    valueFunction matchingPennies matchingPenniesDiscount
        matchingPenniesOperator matchingPennies_cert (by
          rw [matchingPenniesDiscount]; norm_num)
      = fun s ↦ if s = 0 then 2 / 3 else 2 :=
  (eq_valueFunction matchingPennies matchingPenniesDiscount
    matchingPenniesOperator matchingPennies_cert _ matchingPenniesOperator_fixed).symm

/-- State `0` value is `2 / 3` (static matching pennies: `0`). -/
theorem matchingPennies_valueFunction_zero :
    valueFunction matchingPennies matchingPenniesDiscount
        matchingPenniesOperator matchingPennies_cert (by
          rw [matchingPenniesDiscount]; norm_num) 0 = 2 / 3 := by
  rw [matchingPennies_valueFunction]; simp

/-- State `1` value is `2`. -/
theorem matchingPennies_valueFunction_one :
    valueFunction matchingPennies matchingPenniesDiscount
        matchingPenniesOperator matchingPennies_cert (by
          rw [matchingPenniesDiscount]; norm_num) 1 = 2 := by
  rw [matchingPennies_valueFunction]; simp

/-- Checkable numeric error bound for the example: `n` Shapley iterations
from `0` land within `2 * (1 / 2) ^ n` of the value function in sup norm. -/
theorem matchingPennies_iterate_error_le (n : ℕ) :
    ‖matchingPenniesOperator^[n] 0
        - valueFunction matchingPennies matchingPenniesDiscount
            matchingPenniesOperator matchingPennies_cert (by
              rw [matchingPenniesDiscount]; norm_num)‖
      ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hβ : matchingPenniesDiscount < 1 := by
    rw [matchingPenniesDiscount]; norm_num
  have hres : ‖(0 : Fin 2 → ℝ) - matchingPenniesOperator 0‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    fin_cases s <;> simp [matchingPenniesOperator]
  calc ‖matchingPenniesOperator^[n] 0
          - valueFunction matchingPennies matchingPenniesDiscount
              matchingPenniesOperator matchingPennies_cert hβ‖
      ≤ ‖(0 : Fin 2 → ℝ) - matchingPenniesOperator 0‖
          * (matchingPenniesDiscount : ℝ) ^ n
          / (1 - (matchingPenniesDiscount : ℝ)) :=
        norm_iterate_sub_valueFunction_le matchingPennies
          matchingPenniesDiscount matchingPenniesOperator matchingPennies_cert
          hβ 0 n
    _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
        have hdisc : (matchingPenniesDiscount : ℝ) = 1 / 2 := rfl
        rw [hdisc]
        have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 - 1 / 2)]
        nlinarith [hres, hpow]

end MathEconLib.GameTheory.StochasticGame
