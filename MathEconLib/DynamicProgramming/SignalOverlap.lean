/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.RobustBeliefState
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-report mass certificates for partially observed control

Unlike a uniform KL/Pinsker estimate, this support-free certificate propagates differences only
through the mass shared by the two observation kernels. Rewards, transition rows, menu, and
history-dependent policy are unchanged. The residual mass is charged a continuation range.
The optimized-value result evaluates the budgets of the two attaining posterior policies.
The finite common-mass decomposition is classical; no priority claim is made.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.Probability.FinDist

private theorem abs_weighted_sub_le {p q f g L : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : |f| ≤ L) (hg : |g| ≤ L) :
    |p * f - q * g| ≤ min p q * |f - g| + |p - q| * L := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    rw [show p * f - q * g = p * (f - g) + (p - q) * g by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonpos (sub_nonpos.mpr h)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (show 0 ≤ -(p - q) by linarith))
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [show p * f - q * g = q * (f - g) + (p - q) * f by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h))

/-- Different continuations are charged only on shared mass, while the residual mass pays
twice the symmetric absolute payoff bound. No support inclusion is needed. -/
theorem abs_expect_sub_le_overlap {Y : Type*} [Fintype Y]
    (p q : FinDist Y) (f g : Y → ℝ) {L : ℝ}
    (hf : ∀ y, |f y| ≤ L) (hg : ∀ y, |g y| ≤ L) :
    |p.expect f - q.expect g| ≤
      ∑ y, min (p.pmf y) (q.pmf y) * |f y - g y| + 2 * p.tv q * L := by
  simp only [expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ ↦
    abs_weighted_sub_le (p.nonneg y) (q.nonneg y) (hf y) (hg y)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tv]
  ring_nf; exact le_rfl

end MathEconLib.Probability.FinDist

namespace MathEconLib.DynamicProgramming.BeliefState.Model

variable {X A Y : Type*} [Fintype X] [Fintype Y] [Fintype A]
variable (P : Model X A Y) (β : ℝ≥0)

/-- A recursive, history- and policy-dependent common-report budget for a change to signal
kernel `Q`. Only shared report mass propagates the next-history budget. -/
def overlapBudget (Q : A → X → FinDist Y) (σ : List (A × Y) → FinDist A)
    (R : ℝ) : ℕ → List (A × Y) → X → ℝ
  | 0, _, _ => 0
  | n + 1, h, x => (β : ℝ) * ∑ a, (σ h).pmf a * ∑ x', (P.row x a).pmf x' *
      ((∑ y, min ((P.signal a x').pmf y) ((Q a x').pmf y) *
        overlapBudget Q σ R n (h ++ [(a, y)]) x') +
        2 * (P.signal a x').tv (Q a x') * (R * horizonWeight β n))

private theorem abs_sum_mul_le {I : Type*} [Fintype I] (p : FinDist I)
    {f b : I → ℝ} (hb : ∀ i, |f i| ≤ b i) :
    |∑ i, p.pmf i * f i| ≤ ∑ i, p.pmf i * b i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (p.nonneg i)]
  exact mul_le_mul_of_nonneg_left (hb i) (p.nonneg i)

/-- Evaluation certificate for an arbitrary feasible randomized history policy, including
signal kernels with disjoint supports. -/
theorem abs_policyValue_withSignal_sub_le_overlap (Q : A → X → FinDist Y)
    (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ) {R : ℝ}
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (n : ℕ) (h : List (A × Y)) (x : X) :
    |P.policyValue β σ n h x - (P.withSignal Q).policyValue β σ n h x| ≤
      P.overlapBudget β Q σ R n h x := by
  induction n generalizing h x with
  | zero => simp [policyValue, overlapBudget]
  | succ n ih =>
    have hdiff : P.policyValue β σ (n + 1) h x - (P.withSignal Q).policyValue β σ (n + 1) h x =
        (β : ℝ) * ∑ a, (σ h).pmf a * ∑ x', (P.row x a).pmf x' *
          (∑ y, (P.signal a x').pmf y * P.policyValue β σ n (h ++ [(a, y)]) x' -
            ∑ y, (Q a x').pmf y * (P.withSignal Q).policyValue β σ n (h ++ [(a, y)]) x') := by
      rw [policyValue, policyValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [withSignal_reward, withSignal_row, withSignal_signal]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg β.coe_nonneg, overlapBudget]
    refine mul_le_mul_of_nonneg_left (abs_sum_mul_le _ fun a ↦
      abs_sum_mul_le _ fun x' ↦ ?_) β.coe_nonneg
    have H := FinDist.abs_expect_sub_le_overlap (P.signal a x') (Q a x')
      (fun y ↦ P.policyValue β σ n (h ++ [(a, y)]) x')
      (fun y ↦ (P.withSignal Q).policyValue β σ n (h ++ [(a, y)]) x')
      (fun y ↦ P.abs_policyValue_le β σ hσ hR n _ _)
      (fun y ↦ (P.withSignal Q).abs_policyValue_le β σ (by exact hσ) (by exact hR) n _ _)
    simp only [FinDist.expect_eq_sum, smul_eq_mul] at H
    refine H.trans (add_le_add (Finset.sum_le_sum fun y _ ↦ ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (ih _ _)
      (le_min ((P.signal a x').nonneg y) ((Q a x').nonneg y))

/-- Prior-integrated evaluation budget. -/
theorem abs_expect_policyValue_withSignal_sub_le_overlap
    (Q : A → X → FinDist Y) (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ)
    {R : ℝ} (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (n : ℕ) (b : FinDist X) :
    |b.expect (P.policyValue β σ n []) - b.expect ((P.withSignal Q).policyValue β σ n [])| ≤
      b.expect (P.overlapBudget β Q σ R n []) := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum, FinDist.expect_eq_sum, ← Finset.sum_sub_distrib]
  simp only [smul_eq_mul, ← mul_sub]
  exact abs_sum_mul_le b fun x ↦ P.abs_policyValue_withSignal_sub_le_overlap β Q σ hσ hR n [] x

/-- The inequality also controls the optimized posterior value: compare the two attaining
policies, without replacing their local budgets by a uniform worst-cell estimate. -/
theorem abs_beliefValue_withSignal_sub_le_overlap [DecidableEq A]
    (Q : A → X → FinDist Y) {R : ℝ}
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ) (b : FinDist X) :
    |P.beliefValue β n b - (P.withSignal Q).beliefValue β n b| ≤
      max (b.expect (P.overlapBudget β Q (P.posteriorPolicy β n b) R n []))
        (b.expect (P.overlapBudget β Q ((P.withSignal Q).posteriorPolicy β n b) R n [])) := by
  have hP := P.posteriorPolicy_feasible β n b
  have hQ := (P.withSignal Q).posteriorPolicy_feasible β n b
  have eP := abs_le.mp (P.abs_expect_policyValue_withSignal_sub_le_overlap β Q _ hP hR n b)
  have eQ := abs_le.mp (P.abs_expect_policyValue_withSignal_sub_le_overlap β Q _
    (by exact hQ) hR n b)
  have p := P.policyValue_posteriorPolicy β n b
  have q := (P.withSignal Q).policyValue_posteriorPolicy β n b
  have pq := (P.withSignal Q).policyValue_le_beliefValue β _ (by exact hP) n b
  have qp := P.policyValue_le_beliefValue β _ (by exact hQ) n b
  apply abs_le.mpr
  constructor
  · have hm := le_max_right
      (b.expect (P.overlapBudget β Q (P.posteriorPolicy β n b) R n []))
      (b.expect (P.overlapBudget β Q ((P.withSignal Q).posteriorPolicy β n b) R n []))
    linarith [eQ.1]
  · have hm := le_max_left
      (b.expect (P.overlapBudget β Q (P.posteriorPolicy β n b) R n []))
      (b.expect (P.overlapBudget β Q ((P.withSignal Q).posteriorPolicy β n b) R n []))
    linarith [eP.2]

end MathEconLib.DynamicProgramming.BeliefState.Model
