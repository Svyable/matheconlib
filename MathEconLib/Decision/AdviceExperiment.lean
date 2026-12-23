/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BinaryLoss
public import MathEconLib.Decision.NoisyAdvice

/-!
# Noisy recommendations from a finite experiment

The sender recommends a maximizing action, breaking ties toward false. The receiver
observes only a noisy recommendation and can optimize again after seeing it.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : Bool → Θ → ℝ)

/-- Total joint-weighted advantage of action i on the reports favoring it. -/
noncomputable def adviceStake (i : Bool) : ℝ :=
  ∑ y, max (signalPayoff π P u y i - signalPayoff π P u y (!i)) 0

/-- Flip a true recommendation at rate a and a false one at rate b. -/
noncomputable def adviceChannel (a b : unitInterval) (y : Y) : FinDist Bool :=
  if signalPayoff π P u y false < signalPayoff π P u y true then
    FinDist.mixture a (FinDist.pure false) (FinDist.pure true)
  else FinDist.mixture b (FinDist.pure true) (FinDist.pure false)

private theorem advicePart (a b : unitInterval) (i z : Bool) :
    (∑ y, (adviceChannel π P u a b y).pmf z *
      max (signalPayoff π P u y i - signalPayoff π P u y (!i)) 0) =
    (if i then (if z then 1 - (a : ℝ) else (a : ℝ))
      else (if z then (b : ℝ) else 1 - (b : ℝ))) * adviceStake π P u i := by
  rw [adviceStake, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold adviceChannel
  split
  · rename_i h
    cases i <;> cases z <;>
      simp only [FinDist.mixture_pmf, FinDist.pure_pmf] <;> simp [max_eq_right (sub_nonpos.mpr h.le)]
  · rename_i h
    cases i <;> cases z <;>
      simp only [FinDist.mixture_pmf, FinDist.pure_pmf] <;> simp [
        max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Optimal regret from receiving the noisy recommendation instead of the fine report. -/
theorem decisionValue_sub_advice (a b : unitInterval) :
    decisionValue π P u -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) (adviceChannel π P u a b)) u =
      adviceLoss (adviceStake π P u true) (adviceStake π P u false) a b := by
  rw [decisionValue_sub_garble_eq_sum_min, Fintype.sum_bool, adviceLoss]
  exact congrArg₂ (· + ·)
    (congrArg₂ min (advicePart π P u a b true true) (advicePart π P u a b false true))
    (congrArg₂ min (advicePart π P u a b true false) (advicePart π P u a b false false))

/-- Ignoring all reports sacrifices the smaller total stake. -/
theorem decisionValue_sub_blind :
    decisionValue π P u - decisionValue π (fun _ ↦ FinDist.pure ()) u =
      min (adviceStake π P u true) (adviceStake π P u false) := by
  have h (θ : Θ) : FinDist.finMixture (P θ) (fun _ ↦ FinDist.pure ()) = FinDist.pure () := by
    apply FinDist.ext
    intro z
    cases z
    simp only [FinDist.finMixture_pmf, FinDist.pure_pmf_self, mul_one, FinDist.sum_one]
  have e := decisionValue_sub_garble_eq_sum_min π P u (fun _ ↦ FinDist.pure ())
  simp only [h, Fintype.sum_unique, FinDist.pure_pmf, Subsingleton.elim () default,
    ite_true, one_mul] at e
  exact e

/-- Sharp threshold for improvement over the best constant action. -/
theorem blind_lt_advice_iff (e : unitInterval)
    (h : 0 < adviceStake π P u true + adviceStake π P u false) :
    decisionValue π (fun _ ↦ FinDist.pure ()) u <
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) (adviceChannel π P u e e)) u ↔
    min (e : ℝ) (1 - e) < min (adviceStake π P u true) (adviceStake π P u false) /
      (adviceStake π P u true + adviceStake π P u false) := by
  rw [← sub_lt_sub_iff_left (decisionValue π P u), decisionValue_sub_advice,
    decisionValue_sub_blind, adviceLoss_symmetric_lt_iff _ _ _ h]

end MathEconLib.Decision
