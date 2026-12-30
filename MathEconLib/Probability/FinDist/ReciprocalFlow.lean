/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reciprocal stationary flows

The current-times-log-force expression from classical stochastic thermodynamics
also describes the asymmetry of a discrete finite transition table. This
development adapts the mechanism of Michael Sharpe / Project 89 and contributors,
Foundation/Rung0_Substrate/FiniteMarkovThermodynamics.lean at
ed27b49b32482ef6e32e59a56f8c2878c891894c (Apache-2.0), particularly the
edge balance equality case, to native FinDist and sparse reciprocal support.

No continuous-time generator, physical entropy claim, or additional distribution
carrier is introduced. The reciprocal-support premise is essential: Lean's
totalized logarithm at zero is not extended-real relative entropy.
-/

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S]

public section

/-- One-step joint probability mass of an ordered pair of states. -/
def edgeFlow (p : FinDist S) (P : S → FinDist S) (i j : S) : ℝ :=
  p.pmf i * (P i).pmf j

/-- A zero flow must have zero reverse flow. -/
def ReciprocalFlow (p : FinDist S) (P : S → FinDist S) : Prop :=
  ∀ i j, edgeFlow p P i j = 0 ↔ edgeFlow p P j i = 0

/-- The edge-pair asymmetry of a reciprocal flow, in natural logarithmic units. -/
noncomputable def flowEntropyProduction (p : FinDist S) (P : S → FinDist S) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, (edgeFlow p P i j - edgeFlow p P j i) *
    (Real.log (edgeFlow p P i j) - Real.log (edgeFlow p P j i))

private theorem flow_nonneg (p : FinDist S) (P : S → FinDist S) (i j : S) :
    0 ≤ edgeFlow p P i j :=
  mul_nonneg (p.nonneg i) ((P i).nonneg j)

private theorem scalar_positive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a = 0 ↔ b = 0) (hne : a ≠ b) :
    0 < (a - b) * (Real.log a - Real.log b) := by
  have ha' : 0 < a := lt_of_le_of_ne ha (fun h ↦ hne (h.symm.trans (hs.mp h.symm).symm))
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h ↦ hne ((hs.mpr h.symm).trans h))
  rcases lt_or_gt_of_ne hne with h | h
  · have hl : Real.log a < Real.log b := Real.strictMonoOn_log ha' hb' h
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hl)
  · have hl : Real.log b < Real.log a := Real.strictMonoOn_log hb' ha' h
    exact mul_pos (sub_pos.mpr h) (sub_pos.mpr hl)

theorem flowPair_nonneg (p : FinDist S) (P : S → FinDist S) (h : ReciprocalFlow p P)
    (i j : S) :
    0 ≤ (edgeFlow p P i j - edgeFlow p P j i) *
      (Real.log (edgeFlow p P i j) - Real.log (edgeFlow p P j i)) := by
  by_cases he : edgeFlow p P i j = edgeFlow p P j i
  · simp [he]
  · exact (scalar_positive (flow_nonneg p P i j) (flow_nonneg p P j i) (h i j) he).le

theorem flowEntropyProduction_nonneg (p : FinDist S) (P : S → FinDist S)
    (h : ReciprocalFlow p P) : 0 ≤ flowEntropyProduction p P :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ flowPair_nonneg p P h i j)

theorem flowEntropyProduction_eq_zero_iff (p : FinDist S) (P : S → FinDist S)
    (h : ReciprocalFlow p P) :
    flowEntropyProduction p P = 0 ↔ ∀ i j, edgeFlow p P i j = edgeFlow p P j i := by
  constructor
  · intro hz i j
    unfold flowEntropyProduction at hz
    have hsum : (∑ i, ∑ j, (edgeFlow p P i j - edgeFlow p P j i) *
        (Real.log (edgeFlow p P i j) - Real.log (edgeFlow p P j i))) = 0 := by
      linarith only [hz]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ flowPair_nonneg p P h i j).mp hsum i Finset.mem_univ
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      flowPair_nonneg p P h i j).mp hrow j Finset.mem_univ
    by_contra hn
    exact (scalar_positive (flow_nonneg p P i j) (flow_nonneg p P j i) (h i j) hn).ne' hp
  · intro he
    unfold flowEntropyProduction
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [he i j, sub_self, zero_mul]

/-- Symmetrization removes the factor of one half by transposing the finite sum. -/
theorem flowEntropyProduction_eq_oriented (p : FinDist S) (P : S → FinDist S) :
    flowEntropyProduction p P =
      ∑ i, ∑ j, edgeFlow p P i j *
        (Real.log (edgeFlow p P i j) - Real.log (edgeFlow p P j i)) := by
  let f := edgeFlow p P
  have hs : (∑ i, ∑ j, f j i * (Real.log (f i j) - Real.log (f j i))) =
      -(∑ i, ∑ j, f i j * (Real.log (f i j) - Real.log (f j i))) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ i j, f i j * (Real.log (f j i) - Real.log (f i j)) =
        -(f i j * (Real.log (f i j) - Real.log (f j i))) by intro i j; ring,
      Finset.sum_neg_distrib]
  unfold flowEntropyProduction
  change (1 / 2 : ℝ) * ∑ i, ∑ j, (f i j - f j i) *
    (Real.log (f i j) - Real.log (f j i)) = _
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hs]
  ring

/-- Pairwise balance implies stock stationarity, even with zero masses. -/
theorem stationary_of_edgeFlow_balance (p : FinDist S) (P : S → FinDist S)
    (h : ∀ i j, edgeFlow p P i j = edgeFlow p P j i) : finMixture p P = p := by
  apply Subtype.ext
  funext j
  change (∑ i, edgeFlow p P i j) = p.pmf j
  calc
    _ = ∑ i, edgeFlow p P j i := Finset.sum_congr rfl fun i _ ↦ h i j
    _ = p.pmf j := by simp only [edgeFlow, ← Finset.mul_sum, sum_one, mul_one]

end

end MathEconLib.Probability.FinDist
