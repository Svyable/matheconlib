/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Routing.Basic
public import MathEconLib.GameTheory.Strategic.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Affine atomic routing potential and coordinated move interaction

The native routing model describes nonatomic flows. For its special case of
unit atomic drivers using each path edge at most once, the affine latency
`a_e x + b_e` has Rosenthal potential
`Σ_e (a_e L_e(L_e+1)/2 + b_e L_e)`, where `L_e` is the native edge load.
For nonnegative integer loads this polynomial equals the discrete sum of
latencies over the first `L_e` users.

A unit driver's move changes potential by their new path latency minus
their previous latency, evaluated at the correct post- and pre-move loads.
Two simultaneous moves have a further exact interaction:
the sum over edges of slope times the product of the two load increments.
It can be positive, negative, or zero, depending on shared entries and
departures. Hence individually profitable moves need not lower potential
when combined.

The algebraic identities hold for arbitrary real flow tables. The atomic
interpretation requires integer nonnegative feasible before and after
flows and that each unit move genuinely represents a distinct driver.
No feasibility is inferred from arbitrary formal increments. These are not
nonatomic Wardrop equilibrium or social-cost comparisons.

Reference: R. W. Rosenthal, "A class of games possessing pure-strategy Nash
equilibria", International Journal of Game Theory 2 (1973), 65–67.
RoutingGame's existing edge usage and load are reused, not duplicated.
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.GameTheory.RoutingGame

variable {C P E : Type*} [Fintype P] [Fintype E]

/-- The affine Rosenthal potential polynomial on native edge loads. -/
def affineAtomicPotential (R : RoutingGame C P E) (slope intercept : E → ℝ)
    (f : P → ℝ) : ℝ :=
  ∑ e, (slope e * (R.load f e * (R.load f e + 1) / 2) + intercept e * R.load f e)

/-- A formal one-unit transfer from path `p` to path `q`. -/
def unitMove [DecidableEq P] (p q : P) : P → ℝ :=
  fun r ↦ (if r = q then 1 else 0) - (if r = p then 1 else 0)

/-- The polynomial tariff equals the discrete Rosenthal sum on a
nonnegative integer load. -/
theorem affinePotential_nat_eq_sum (a b : ℝ) (n : ℕ) :
    a * ((n : ℝ) * ((n : ℝ) + 1) / 2) + b * (n : ℝ) =
      ∑ k ∈ Finset.range n, (a * ((k : ℝ) + 1) + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring

variable (R : RoutingGame C P E)

/-- On an integer-load flow the actual native potential is the sum of
latencies over occupied unit slots on every edge. -/
theorem affineAtomicPotential_eq_discrete (slope intercept : E → ℝ)
    (hAffine : ∀ e x, R.latency e x = slope e * x + intercept e)
    (f : P → ℝ) (n : E → ℕ) (hload : ∀ e, R.load f e = n e) :
    affineAtomicPotential R slope intercept f =
      ∑ e, ∑ k ∈ Finset.range (n e), R.latency e ((k : ℝ) + 1) := by
  unfold affineAtomicPotential
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [hload, hAffine]
  exact affinePotential_nat_eq_sum (slope e) (intercept e) (n e)

omit [Fintype E] in
/-- The native edge load is linear in flow increments. -/
theorem load_add_flow (f g : P → ℝ) (e : E) :
    R.load (f + g) e = R.load f e + R.load g e := by
  simp only [RoutingGame.load, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype E] in
/-- A one-unit path transfer changes each native edge load by the difference
of its usage on the destination and origin paths. -/
theorem load_unitMove [DecidableEq P] (p q : P) (e : E) :
    R.load (unitMove p q) e = R.usage q e - R.usage p e := by
  simp only [RoutingGame.load, unitMove, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact mixed second difference of the potential for two flow increments.
Only the slope of the latency and their overlapping native load increments
appear in the interaction correction. -/
theorem affineAtomicPotential_add_two (slope intercept : E → ℝ) (f d h : P → ℝ) :
    affineAtomicPotential R slope intercept (f + d + h) -
      affineAtomicPotential R slope intercept f =
      (affineAtomicPotential R slope intercept (f + d) -
        affineAtomicPotential R slope intercept f) +
      (affineAtomicPotential R slope intercept (f + h) -
        affineAtomicPotential R slope intercept f) +
      ∑ e, slope e * R.load d e * R.load h e := by
  simp only [affineAtomicPotential, load_add_flow, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- For paths using each edge at most once and affine latencies, moving a unit
driver changes Rosenthal's potential by their actual latency difference. -/
theorem affineAtomicPotential_unitMove [DecidableEq P] (slope intercept : E → ℝ)
    (h01 : ∀ p e, R.usage p e = 0 ∨ R.usage p e = 1)
    (hAffine : ∀ e x, R.latency e x = slope e * x + intercept e)
    (f : P → ℝ) (p q : P) :
    affineAtomicPotential R slope intercept (f + unitMove p q) -
      affineAtomicPotential R slope intercept f =
      R.pathLatency (f + unitMove p q) q - R.pathLatency f p := by
  simp only [affineAtomicPotential, RoutingGame.pathLatency, load_add_flow,
    load_unitMove, hAffine, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases h01 p e with hp | hp <;> rcases h01 q e with hq | hq <;> rw [hp, hq] <;> ring

/-- Two coordinated unit moves are not priced by the sum of the individually
evaluated pre/post latency changes. The exact correction is explicit. -/
theorem affineAtomicPotential_two_unitMoves [DecidableEq P] (slope intercept : E → ℝ)
    (h01 : ∀ p e, R.usage p e = 0 ∨ R.usage p e = 1)
    (hAffine : ∀ e x, R.latency e x = slope e * x + intercept e)
    (f : P → ℝ) (p q r t : P) :
    affineAtomicPotential R slope intercept (f + unitMove p q + unitMove r t) -
      affineAtomicPotential R slope intercept f =
      (R.pathLatency (f + unitMove p q) q - R.pathLatency f p) +
      (R.pathLatency (f + unitMove r t) t - R.pathLatency f r) +
      ∑ e, slope e * (R.usage q e - R.usage p e) * (R.usage t e - R.usage r e) := by
  rw [affineAtomicPotential_add_two, affineAtomicPotential_unitMove R slope intercept h01 hAffine,
    affineAtomicPotential_unitMove R slope intercept h01 hAffine]
  simp only [load_unitMove]

section AtomicGame

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [DecidableEq P]

/-- A profile of finite unit drivers gives a native path-flow table. Each
driver's action type may restrict their choice of permitted paths. -/
def profileFlow (path : ∀ i, A i → P) (x : ∀ i, A i) : P → ℝ :=
  fun p ↦ ∑ i, if p = path i (x i) then 1 else 0

omit [Fintype P] in
/-- A driver's unilateral update induces exactly one native unit move. -/
theorem profileFlow_update (path : ∀ i, A i → P) (x : ∀ i, A i) (i : I) (s : A i) :
    profileFlow path (Function.update x i s) =
      profileFlow path x + unitMove (path i (x i)) (path i s) := by
  funext p
  simp only [profileFlow, Pi.add_apply, unitMove]
  have ht := Finset.sum_erase_add Finset.univ
    (fun j ↦ if p = path j (Function.update x i s j) then (1 : ℝ) else 0)
    (Finset.mem_univ i)
  have hs := Finset.sum_erase_add Finset.univ
    (fun j ↦ if p = path j (x j) then (1 : ℝ) else 0) (Finset.mem_univ i)
  rw [← ht, ← hs, Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i,
      if p = path j (Function.update x i s j) then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.univ.erase i, if p = path j (x j) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  ring

/-- Unit atomic routing as a native strategic game. A driver maximizes minus
their own path latency; feasible paths are supplied by their action type.
Commodity consistency and fixed demand are separate model assumptions. -/
def atomicGame (path : ∀ i, A i → P) : StrategicGame I A ℝ where
  payoff i x := -R.pathLatency (profileFlow path x) (path i (x i))

/-- Rosenthal's unilateral potential criterion, instantiated on the actual
native routing and strategic game APIs. -/
theorem atomicGame_isNash_iff (slope intercept : E → ℝ)
    (h01 : ∀ p e, R.usage p e = 0 ∨ R.usage p e = 1)
    (hAffine : ∀ e x, R.latency e x = slope e * x + intercept e)
    (path : ∀ i, A i → P) (x : ∀ i, A i) :
    (atomicGame R path).IsNash x ↔ ∀ i s,
      affineAtomicPotential R slope intercept (profileFlow path x) ≤
        affineAtomicPotential R slope intercept (profileFlow path (Function.update x i s)) := by
  rw [StrategicGame.isNash_iff]
  refine forall_congr' fun i ↦ forall_congr' fun s ↦ ?_
  simp only [atomicGame, Function.update_self, profileFlow_update]
  have h := affineAtomicPotential_unitMove R slope intercept h01 hAffine
    (profileFlow path x) (path i (x i)) (path i s)
  constructor <;> intro hp <;> linarith

/-- A finite nonempty atomic routing profile space has a native pure Nash
equilibrium, attained at a global minimizer of the Rosenthal potential. -/
theorem exists_atomicGame_isNash [Finite (∀ i, A i)] [Nonempty (∀ i, A i)]
    (slope intercept : E → ℝ)
    (h01 : ∀ p e, R.usage p e = 0 ∨ R.usage p e = 1)
    (hAffine : ∀ e x, R.latency e x = slope e * x + intercept e)
    (path : ∀ i, A i → P) :
    ∃ x, (atomicGame R path).IsNash x := by
  obtain ⟨x, hx⟩ := Finite.exists_min
    (fun x : ∀ i, A i ↦ affineAtomicPotential R slope intercept (profileFlow path x))
  refine ⟨x, (atomicGame_isNash_iff R slope intercept h01 hAffine path x).2 ?_⟩
  exact fun i s ↦ hx (Function.update x i s)

end AtomicGame

end MathEconLib.GameTheory.RoutingGame
