/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.MarginalOrders
public import MathEconLib.Decision.Information
import Mathlib.Tactic

/-!
# Sharing the value of information in random arrival order

A coalition chooses a report-contingent action using the existing finite
Blackwell decision-value interface. Each coalition's coarser experiment
is obtained by its own state-independent garbling kernel. A common prior
and payoff table are held fixed. The existing random-order marginal
payment is the allocation mechanism; uniform orders give the Shapley
random-order definition. The total change in payments is the increase
in grand-coalition value less the increase in empty-coalition value.
Individual nondecrease requires more than pointwise improvement of
coalition values: a sufficient condition is monotonicity of the
incremental information gain under adding that player.

No competing coalition-game or experiment carrier is introduced, and
no assertion about stability of allocations in arbitrary nonconvex games
or worldwide novelty is made. See MEL #1299 and #676 (both held review
dependencies), Lloyd Shapley (1953), A Value for n-Person Games, and
Blackwell (1953), Equivalent Comparisons of Experiments.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset MathEconLib.Probability MathEconLib.Decision
open scoped BigOperators

namespace MathEconLib.Examples.MarginalOrders

variable {I Θ Y Z A : Type*} [Fintype I] [DecidableEq I]
  [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

/-- Allocation of a coalition-specific decision value by an existing
lottery of arrival orders. -/
def informationShare (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (u : A → Θ → ℝ) (d : FinDist (OrderOf I)) (i : I) : ℝ :=
  d.expect (fun r => pay (fun S => decisionValue π (P S) u) r i)

/-- The exact efficiency identity does not require supermodularity.
Pay only improvements relative to the empty coalition. -/
theorem informationShare_sum (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (u : A → Θ → ℝ) (d : FinDist (OrderOf I)) :
    (∑ i, informationShare π P u d i) =
      decisionValue π (P univ) u - decisionValue π (P ∅) u := by
  have he : (∑ i, informationShare π P u d i) =
      d.expect (fun r => ∑ i, pay (fun S => decisionValue π (P S) u) r i) := by
    simp only [informationShare, FinDist.expect_eq_sum, smul_sum]
    rw [sum_comm]
  rw [he]
  have ht (r : OrderOf I) :
      (∑ i, pay (fun S => decisionValue π (P S) u) r i) =
        decisionValue π (P univ) u - decisionValue π (P ∅) u := by
    exact telescope (fun S => decisionValue π (P S) u)
      (fun i => (r i).val) (Fin.val_injective.comp r.injective) univ
  simp only [ht, FinDist.expect_const]

/-- The coarser coalition experiment is a native stochastic garbling. -/
def garbledCoalition (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) : Finset I → Θ → FinDist Z :=
  fun S θ => FinDist.finMixture (P S θ) (M S)

/-- The information gain of a coalition after removing its garbling. -/
def coalitionGain (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) (u : A → Θ → ℝ) (S : Finset I) : ℝ :=
  decisionValue π (P S) u - decisionValue π (garbledCoalition P M S) u

omit [Fintype I] [DecidableEq I] in
/-- Every coalition weakly gains from the more informative experiment. -/
theorem coalitionGain_nonneg (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) (u : A → Θ → ℝ) (S : Finset I) :
    0 ≤ coalitionGain π P M u S :=
  sub_nonneg.mpr (decisionValue_garble_le π (P S) u (M S))

/-- Change in an individual payment is exactly the expected marginal
contribution to the coalition-gain function. -/
theorem informationShare_change (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) (u : A → Θ → ℝ)
    (d : FinDist (OrderOf I)) (i : I) :
    informationShare π P u d i -
      informationShare π (garbledCoalition P M) u d i =
        d.expect (fun r => pay (coalitionGain π P M u) r i) := by
  rw [informationShare, informationShare, ← FinDist.expect_sub]
  have he (r : OrderOf I) :
      pay (fun S => decisionValue π (P S) u) r i -
        pay (fun S => decisionValue π (garbledCoalition P M S) u) r i =
          pay (coalitionGain π P M u) r i := by
    unfold pay coalitionGain
    ring
  simp only [he]

/-- The improvement is distributed efficiently, adjusted for the change
in the outside baseline of the empty coalition. -/
theorem informationShare_change_sum (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) (u : A → Θ → ℝ)
    (d : FinDist (OrderOf I)) :
    (∑ i, (informationShare π P u d i -
      informationShare π (garbledCoalition P M) u d i)) =
        coalitionGain π P M u univ - coalitionGain π P M u ∅ := by
  rw [sum_sub_distrib, informationShare_sum, informationShare_sum]
  unfold coalitionGain
  ring

/-- Increasing differences between information refinement and adding
a specified participant suffice for the participant's share not falling.
The hypothesis is imposed only on coalitions not already containing i.
It is stronger than Blackwell monotonicity of each coalition value. -/
theorem informationShare_mono_of_gain (π : FinDist Θ) (P : Finset I → Θ → FinDist Y)
    (M : Finset I → Y → FinDist Z) (u : A → Θ → ℝ)
    (d : FinDist (OrderOf I)) (i : I)
    (hgain : ∀ S : Finset I, i ∉ S →
      coalitionGain π P M u S ≤ coalitionGain π P M u (insert i S)) :
    informationShare π (garbledCoalition P M) u d i ≤ informationShare π P u d i := by
  rw [← sub_nonneg, informationShare_change]
  apply d.expect_nonneg
  intro r
  unfold pay
  apply sub_nonneg.mpr
  exact hgain _ (by simp [prior])

end MathEconLib.Examples.MarginalOrders
