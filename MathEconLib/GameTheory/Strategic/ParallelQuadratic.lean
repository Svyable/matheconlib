/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Exact parallel-response stability for finite quadratic potential games

The frozen local responses use the old profile, not sequentially refreshed
neighbors. Separating local gains from the interaction of simultaneous
changes gives a necessary and sufficient quadratic stability certificate.

The finite-step quadratic separation is motivated by Michael Sharpe /
Project 89, `Foundation/Rung0_Substrate/FiniteStepAlternatingCoherenceAscent.lean`
at ed27b49b32482ef6e32e59a56f8c2878c891894c
(`sync_spine_energy_quad_identity`, unit-circle degree-inertia sufficient bound).
This independently derived scalar specialization uses arbitrary separable
payoffs and proves a converse over all finite menus. The quadratic expansion
and proximal stabilization underlying it are classical. No oscillator,
convergence-rate or physical model is asserted here.
-/

@[expose] public noncomputable section
namespace MathEconLib.GameTheory.ParallelQuadratic

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- The interaction form, with entries indexed by economic agents. -/
def bilinear (K : I → I → ℝ) (x y : I → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * x i * y j

/-- Separable profits plus symmetric quadratic interaction. -/
def potential (K : I → I → ℝ) (u : I → ℝ → ℝ) (x : I → ℝ) : ℝ :=
  (∑ i, u i (x i)) + bilinear K x x / 2

/-- Local gain net of adjustment cost, evaluated at the common old profile. -/
def localGain (K : I → I → ℝ) (d : I → ℝ) (u : I → ℝ → ℝ)
    (x : I → ℝ) (i : I) (a : ℝ) : ℝ :=
  u i a - u i (x i) + (∑ j, K i j * (a - x i) * x j) -
    d i * (a - x i)^2 / 2

/-- Quadratic form of the interaction matrix plus the diagonal adjustment weights. -/
def correction (K : I → I → ℝ) (d z : I → ℝ) : ℝ :=
  bilinear K z z + ∑ i, d i * (z i)^2

/-- Positive semidefiniteness in real quadratic-form coordinates. No numerical
matrix spectrum or diagonal-dominance test is assumed. -/
def Stable (K : I → I → ℝ) (d : I → ℝ) : Prop :=
  ∀ z, 0 ≤ correction K d z

private theorem bilinear_add_left (K : I → I → ℝ) (x y z : I → ℝ) :
    bilinear K (x + y) z = bilinear K x z + bilinear K y z := by
  simp [bilinear, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem bilinear_add_right (K : I → I → ℝ) (x y z : I → ℝ) :
    bilinear K x (y + z) = bilinear K x y + bilinear K x z := by
  simp [bilinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem bilinear_swap (K : I → I → ℝ)
    (hK : ∀ i j, K i j = K j i) (x y : I → ℝ) :
    bilinear K x y = bilinear K y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hK i j]
  ring

/-- Exact change in the potential under one simultaneous profile change. -/
theorem potential_gap (K : I → I → ℝ) (d : I → ℝ) (u : I → ℝ → ℝ)
    (hK : ∀ i j, K i j = K j i) (x y : I → ℝ) :
    potential K u y - potential K u x =
      (∑ i, localGain K d u x i (y i)) + correction K d (y - x) / 2 := by
  have hy : y = x + (y - x) := by abel
  have hq : bilinear K y y = bilinear K x x +
      2 * bilinear K (y - x) x + bilinear K (y - x) (y - x) := by
    conv_lhs => rw [hy]
    rw [bilinear_add_left, bilinear_add_right, bilinear_add_right,
      bilinear_swap K hK x (y - x)]
    ring
  unfold potential localGain correction
  rw [hq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.sub_apply,
    ← Finset.sum_div]
  change _ = ((∑ i, u i (y i)) - (∑ i, u i (x i)) +
    bilinear K (y - x) x - (∑ i, d i * (y i - x i)^2) / 2) +
    (bilinear K (y - x) (y - x) + ∑ i, d i * (y i - x i)^2) / 2
  ring

/-- An unchanged local action has exactly zero gain. -/
@[simp] theorem localGain_self (K : I → I → ℝ) (d : I → ℝ)
    (u : I → ℝ → ℝ) (x : I → ℝ) (i : I) :
    localGain K d u x i (x i) = 0 := by
  simp [localGain]

/-- Nonnegative individual proximal gains and a semidefinite correction
certify monotone simultaneous improvement. -/
theorem potential_le_of_stable (K : I → I → ℝ) (d : I → ℝ)
    (u : I → ℝ → ℝ) (hK : ∀ i j, K i j = K j i)
    (hs : Stable K d) (x y : I → ℝ)
    (hg : ∀ i, 0 ≤ localGain K d u x i (y i)) :
    potential K u x ≤ potential K u y := by
  have hsum : 0 ≤ ∑ i, localGain K d u x i (y i) :=
    Finset.sum_nonneg fun i _ => hg i
  have hc := hs (y - x)
  linarith [potential_gap K d u hK x y]

/-- Local maximizers on finite menus containing the old action. -/
def IsMenuResponse (K : I → I → ℝ) (d : I → ℝ) (u : I → ℝ → ℝ)
    (M : I → Finset ℝ) (x y : I → ℝ) : Prop :=
  ∀ i, y i ∈ M i ∧ ∀ a ∈ M i,
    localGain K d u x i a ≤ localGain K d u x i (y i)

/-- Characterization uniform over all finite menus and all separable payoffs.
Necessity is witnessed already by two-point menus; ties are allowed. -/
theorem stable_iff_universal_menu_response (K : I → I → ℝ) (d : I → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    Stable K d ↔
      ∀ (u : I → ℝ → ℝ) (M : I → Finset ℝ) (x y : I → ℝ),
        (∀ i, x i ∈ M i) → IsMenuResponse K d u M x y →
          potential K u x ≤ potential K u y := by
  classical
  constructor
  · intro hs u M x y hx hy
    apply potential_le_of_stable K d u hK hs x y
    intro i
    simpa using (hy i).2 (x i) (hx i)
  · intro hu z
    let u : I → ℝ → ℝ := fun i a => d i * a^2 / 2
    let M : I → Finset ℝ := fun i => {0, z i}
    have hg (i : I) (a : ℝ) : localGain K d u 0 i a = 0 := by
      simp [localGain, u]
    have hx : ∀ i, (0 : I → ℝ) i ∈ M i := by
      intro i
      simp [M]
    have hy : IsMenuResponse K d u M 0 z := by
      intro i
      refine ⟨by simp [M], ?_⟩
      intro a _
      rw [hg, hg]
    have h := hu u M 0 z hx hy
    have he := potential_gap K d u hK 0 z
    simp only [hg, Finset.sum_const_zero, sub_zero, zero_add] at he
    linarith

/-- Native strategic game for frozen local gains. Other players' new actions
are deliberately not consulted in the parallel response stage. -/
def frozenGame (K : I → I → ℝ) (d : I → ℝ) (u : I → ℝ → ℝ)
    (x : I → ℝ) : StrategicGame I (fun _ => ℝ) ℝ where
  payoff i a := localGain K d u x i (a i)

/-- A Nash equilibrium of the native frozen game restricted to finite menus
is exactly a simultaneous local maximizing response. -/
theorem restricted_nash_iff_menuResponse [DecidableEq I]
    (K : I → I → ℝ) (d : I → ℝ) (u : I → ℝ → ℝ) (M : I → Finset ℝ)
    (x : I → ℝ) (y : ∀ i, {a : ℝ // a ∈ M i}) :
    ((frozenGame K d u x).comapActions
      (fun _ a => a.val)).IsNash y ↔
        IsMenuResponse K d u M x (fun i => (y i).val) := by
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h i
    refine ⟨(y i).property, ?_⟩
    intro a ha
    simpa [frozenGame] using h i ⟨a, ha⟩
  · intro h i a
    simpa [frozenGame] using (h i).2 a.val a.property

end MathEconLib.GameTheory.ParallelQuadratic
