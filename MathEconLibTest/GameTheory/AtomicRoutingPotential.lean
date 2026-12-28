/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Routing.AtomicPotential
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two-driver coordination failure

Two drivers start on a constant-latency 5/4 route. The other route has
latency equal to its load. Each driver moving separately would save 1/4,
but simultaneous moves increase Rosenthal potential by 1/2 and give each
driver latency 2. Before, after one move, and after both moves are
integer nonnegative native feasible flows.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory RoutingGame

namespace MathEconLibTest.AtomicRoutingPotential

/-- Two singleton routes, with a common commodity of total demand two. -/
def routes : RoutingGame Unit Bool Bool :=
  RoutingGame.ofFinset (fun _ ↦ ()) (fun p ↦ {p}) (fun _ ↦ 2)
    (fun e x ↦ if e then x else 5 / 4)

/-- Affine slope of the two route-edge latencies. -/
def slope (e : Bool) : ℝ := if e then 1 else 0

/-- Affine intercept of the two route-edge latencies. -/
def intercept (e : Bool) : ℝ := if e then 0 else 5 / 4

/-- Initial native flow: both drivers on the constant-latency route. -/
def before (p : Bool) : ℝ := if p then 0 else 2

/-- Actual flow after either driver's single move. -/
def oneMove : Bool → ℝ := before + unitMove false true

/-- Actual joint flow after both drivers move. -/
def twoMoves : Bool → ℝ := oneMove + unitMove false true

theorem binary_usage (p e : Bool) : routes.usage p e = 0 ∨ routes.usage p e = 1 := by
  cases p <;> cases e <;> simp [routes, RoutingGame.ofFinset]

theorem affine_latency (e : Bool) (x : ℝ) :
    routes.latency e x = slope e * x + intercept e := by
  cases e <;> simp [routes, RoutingGame.ofFinset, slope, intercept]

/-- Native route load is exactly its path flow because each route uses its
own singleton edge. -/
theorem route_load (f : Bool → ℝ) (e : Bool) : routes.load f e = f e := by
  cases e <;> simp [routes, RoutingGame.ofFinset, RoutingGame.load]

/-- Native path latency has the specified constant or load-dependent value. -/
theorem route_latency (f : Bool → ℝ) (p : Bool) :
    routes.pathLatency f p = if p then f true else 5 / 4 := by
  rw [routes, RoutingGame.pathLatency_ofFinset, Finset.sum_singleton]
  change routes.latency p (routes.load f p) = _
  rw [route_load]
  cases p <;> rfl

/-- All three actual flow tables satisfy the native routing feasibility
predicate (nonnegative flow, demand exactly two). -/
theorem all_feasible :
    routes.IsFeasible before ∧ routes.IsFeasible oneMove ∧ routes.IsFeasible twoMoves := by
  have h (f : Bool → ℝ) (h0 : 0 ≤ f false) (h1 : 0 ≤ f true)
      (hs : f false + f true = 2) : routes.IsFeasible f := by
    constructor
    · intro p
      cases p
      · exact h0
      · exact h1
    · intro c
      cases c
      simpa [routes, RoutingGame.ofFinset, Fintype.sum_bool, Finset.sum_filter, add_comm] using hs
  refine ⟨h before ?_ ?_ ?_, h oneMove ?_ ?_ ?_, h twoMoves ?_ ?_ ?_⟩ <;>
    norm_num [before, oneMove, twoMoves, unitMove, Pi.add_apply]

/-- The exact native potential after a two-driver move is covered by the
general interaction theorem. -/
theorem coordinated_accounting :
    affineAtomicPotential routes slope intercept twoMoves -
      affineAtomicPotential routes slope intercept before =
      2 * (routes.pathLatency oneMove true - routes.pathLatency before false) + 1 := by
  have h := affineAtomicPotential_two_unitMoves routes slope intercept binary_usage
    affine_latency before false true false true
  change affineAtomicPotential routes slope intercept twoMoves -
      affineAtomicPotential routes slope intercept before = _ at h
  rw [h]
  rw [Fintype.sum_bool]
  norm_num [routes, RoutingGame.ofFinset, slope, oneMove]
  linarith

/-- Summing individually assessed gains predicts a decline, while the
actual potential increases and both moving drivers experience higher latency. -/
theorem coordination_falsifier :
    routes.pathLatency oneMove true - routes.pathLatency before false = -(1 / 4 : ℝ) ∧
      affineAtomicPotential routes slope intercept twoMoves -
        affineAtomicPotential routes slope intercept before = 1 / 2 ∧
      routes.pathLatency twoMoves true - routes.pathLatency before false = 3 / 4 := by
  have h₁ : routes.pathLatency oneMove true - routes.pathLatency before false = -(1 / 4 : ℝ) := by
    norm_num [route_latency, oneMove, before, unitMove, Pi.add_apply]
  refine ⟨h₁, ?_, ?_⟩
  · rw [coordinated_accounting, h₁]
    norm_num
  · norm_num [route_latency, twoMoves, oneMove, before, unitMove, Pi.add_apply]

/-- Actual two-driver strategic model using the two allowed routes. -/
def driverGame : StrategicGame Bool (fun _ ↦ Bool) ℝ :=
  atomicGame routes (fun _ a ↦ a)

/-- The native Rosenthal criterion gives a genuine pure strategic Nash
equilibrium of the actual two-driver game. -/
theorem driverGame_exists_nash : ∃ x, driverGame.IsNash x :=
  exists_atomicGame_isNash routes slope intercept binary_usage affine_latency (fun _ a ↦ a)

/-- A concrete initially coordinated profile is represented by the native
integer flow with both drivers on the constant route. -/
theorem initial_profile_flow :
    profileFlow (fun _ : Bool ↦ id) (fun _ ↦ false) = before := by
  funext p
  cases p <;> norm_num [profileFlow, before, Fintype.sum_bool]

end MathEconLibTest.AtomicRoutingPotential
