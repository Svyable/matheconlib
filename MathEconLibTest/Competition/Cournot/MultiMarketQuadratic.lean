/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.MultiMarketQuadratic
public import MathEconLibExamples.Competition.Cournot.MultiMarket
import Mathlib.Tactic

/-!
# Strict Cournot equilibrium and a wrong-slope counterexample

Reuse Bo Cowgill's existing coupled market example rather than defining a
parallel game. A positive-slope inverse demand (upward price as quantity
increases) falsifies the converse from Nash to global potential maximum.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.MultiMarketQuadratic

open MathEconLib.Competition.Cournot.MultiMarket MathEconLib.GameTheory

/-- The existing coupled equilibrium is the unique Nash profile. -/
theorem coupled_unique
    (r : ∀ i, Action MathEconLibExamples.Competition.Cournot.MultiMarket.access i)
    (hr : (game MathEconLibExamples.Competition.Cournot.MultiMarket.access
      MathEconLibExamples.Competition.Cournot.MultiMarket.intercept
      MathEconLibExamples.Competition.Cournot.MultiMarket.slope
      MathEconLibExamples.Competition.Cournot.MultiMarket.cost).IsNash r) :
    r = MathEconLibExamples.Competition.Cournot.MultiMarket.equilibrium := by
  let c : Fin 2 → ℝ := fun _ ↦ 0
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hc : Quadratic.cost c d = MathEconLibExamples.Competition.Cournot.MultiMarket.cost := by
    funext i s
    fin_cases i <;>
      simp [Quadratic.cost, c, d, MathEconLibExamples.Competition.Cournot.MultiMarket.cost]
  have hb : ∀ m, 0 < MathEconLibExamples.Competition.Cournot.MultiMarket.slope m := by
    intro m
    norm_num [MathEconLibExamples.Competition.Cournot.MultiMarket.slope]
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    fin_cases i <;> norm_num [d]
  rw [← hc] at hr
  apply Quadratic.nash_unique hb hd hr
  rw [hc]
  exact MathEconLibExamples.Competition.Cournot.MultiMarket.equilibrium_isNash

/-- Both firms can use the single market. -/
def fullAccess (_ : Fin 2) (_ : Unit) : Prop := True

/-- Both firms shut down. -/
def zeroProfile (i : Fin 2) : Action fullAccess i := zeroAction fullAccess i

/-- Joint production of one unit by each firm. -/
def oneProfile (i : Fin 2) : Action fullAccess i :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun _ h ↦ (h trivial).elim⟩

/-- With upward inverse demand and quadratic costs, unilateral output from zero
earns zero, but jointly producing strictly raises the potential. -/
theorem upward_demand_counterexample :
    (game fullAccess (fun _ ↦ 0) (fun _ ↦ -1)
      (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 1))).IsNash zeroProfile ∧
    potential (fun _ ↦ 0) (fun _ ↦ -1) (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 1))
      (fun i ↦ (zeroProfile i).val) = 0 ∧
    potential (fun _ ↦ 0) (fun _ ↦ -1) (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 1))
      (fun i ↦ (oneProfile i).val) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [StrategicGame.isNash_iff]
    intro i x
    fin_cases i <;>
      norm_num [game, profit, marketTotal, firmTotal, Quadratic.cost, zeroProfile,
        zeroAction, Fin.sum_univ_two, Fintype.sum_unique, Function.update] <;> ring_nf
    all_goals exact le_rfl
  · norm_num [potential, marketTotal, firmTotal, Quadratic.cost, zeroProfile,
      zeroAction, Fin.sum_univ_two, Fintype.sum_unique]
  · norm_num [potential, marketTotal, firmTotal, Quadratic.cost, oneProfile,
      Fin.sum_univ_two, Fintype.sum_unique]

/-- Weakly downward demand suffices for the potential characterization, not uniqueness. -/
theorem zero_slope_distinct_nash :
    (game fullAccess (fun _ ↦ 0) (fun _ ↦ 0)
      (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 0))).IsNash zeroProfile ∧
    (game fullAccess (fun _ ↦ 0) (fun _ ↦ 0)
      (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 0))).IsNash oneProfile ∧
      zeroProfile ≠ oneProfile := by
  have h (r : ∀ i, Action fullAccess i) :
      (game fullAccess (fun _ ↦ 0) (fun _ ↦ 0)
        (Quadratic.cost (fun _ ↦ 0) (fun _ ↦ 0))).IsNash r := by
    rw [StrategicGame.isNash_iff]
    intro i x
    simp [game, profit, Quadratic.cost]
  refine ⟨h _, h _, ?_⟩
  intro he
  have hz := congrArg (fun f : ∀ i, Action fullAccess i ↦ (f 0).val ()) he
  norm_num [zeroProfile, zeroAction, oneProfile] at hz

end MathEconLibTest.MultiMarketQuadratic
