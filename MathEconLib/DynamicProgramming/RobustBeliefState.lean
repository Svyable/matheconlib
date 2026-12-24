/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BeliefState
public import MathEconLib.Probability.FinDist.Pinsker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Misspecified signal models in finite partially observed control

A controller runs the posterior-state recursion of `BeliefState` under a signal law `Q` while
the signal is really drawn from `P.signal`. Menu, rewards and state transitions are known. This
file bounds the loss from acting on the wrong model, in terms of the per-cell divergence
`KL(P.signal a x' ‖ Q a x')`, and shows that the support condition behind the bound cannot be
weakened cellwise.

## Method

For a fixed history-dependent policy, the true and misspecified values differ by a recursion
that splits each continuation into a value error at the next history and a change of signal law
under a bounded continuation. The second term is controlled by Pinsker's inequality in support
form (`FinDist.abs_expect_sub_le_mul_sqrt_klDivReal`), the first by induction. The loss of the
misspecified posterior policy is then at most twice the evaluation gap, because that policy is
optimal for the model it believes.

## Main statements

* `Model.abs_policyValue_withSignal_sub_le`: **evaluation gap.** If rewards are bounded by `R`
  and every feasible cell has `KL(P.signal a x' ‖ Q a x') ≤ ε`, every feasible history-dependent
  policy has true and misspecified values within `2 R √(ε / 2) · gapWeight β n`.
* `Model.misspecifiedLoss_le`: **robustness of the posterior policy.** The posterior policy of
  the misspecified model loses at most `2 · 2 R √(ε / 2) · gapWeight β N` against the true
  optimum, and never gains.
* `Model.misspecifiedLoss_le_discounted`: for `β < 1` the loss is at most
  `4 R √(ε / 2) · β / (1 - β)²`, uniformly in the horizon.
* `gapWeight_one`: undiscounted, `gapWeight 1 N = N (N - 1) / 2`.
* `MissedSupport.missedSupport_loss`: **falsifier.** If the believed signal law misses the true
  support at one reachable cell, the loss can be the full value of information even though the
  divergence is zero at every covered cell, so the bound fails with the support condition
  dropped there.

## Exact support condition

The hypothesis is stated with the support-safe `FinDist.klDiv`, valued in `ℝ≥0∞`:
`klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε` forces `Q a x'` to charge every signal
that `P.signal a x'` charges. The falsifier shows the hypothesis is needed at every cell where
the true model can produce a signal the believed model rules out.

## Labels

Classical ingredients: the belief-state reduction (Åström 1965), Pinsker's inequality, and the
simulation (performance-difference) recursion for a fixed policy. The composition into a
horizon-uniform robustness bound for misspecified observation kernels, with the cellwise
support falsifier, is assembled here.

## References

* Karl J. Åström (1965), *Optimal control of Markov processes with incomplete state
  information*, J. Math. Anal. Appl. 10, 174–205.
  <https://doi.org/10.1016/0022-247X(65)90154-X>.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  §11.6 (Pinsker's inequality).

## Tags

partially observed Markov decision process, model misspecification, robustness,
Kullback–Leibler, Pinsker
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.BeliefState

/-- Undiscounted horizon weight `1 + β + ⋯ + β^(n-1)`. -/
def horizonWeight (β : ℝ≥0) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (β : ℝ) ^ j

theorem horizonWeight_succ (β : ℝ≥0) (n : ℕ) :
    horizonWeight β (n + 1) = 1 + β * horizonWeight β n := by
  simp only [horizonWeight, Finset.sum_range_succ', pow_zero, Finset.mul_sum, pow_succ']
  ring

theorem horizonWeight_nonneg (β : ℝ≥0) (n : ℕ) : 0 ≤ horizonWeight β n :=
  Finset.sum_nonneg fun j _ ↦ pow_nonneg β.coe_nonneg j

/-- Accumulated misspecification weight: `gapWeight β (n + 1) = β (horizonWeight β n +
gapWeight β n)`. -/
def gapWeight (β : ℝ≥0) : ℕ → ℝ
  | 0 => 0
  | n + 1 => β * (horizonWeight β n + gapWeight β n)

theorem gapWeight_nonneg (β : ℝ≥0) (n : ℕ) : 0 ≤ gapWeight β n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact mul_nonneg β.coe_nonneg (add_nonneg (horizonWeight_nonneg β n) ih)

theorem horizonWeight_le (β : ℝ≥0) (hβ : (β : ℝ) < 1) (n : ℕ) :
    horizonWeight β n ≤ (1 - (β : ℝ))⁻¹ := by
  have hpos : 0 < 1 - (β : ℝ) := by linarith
  have hinv : (1 - (β : ℝ))⁻¹ * (1 - β) = 1 := inv_mul_cancel₀ hpos.ne'
  induction n with
  | zero => simp only [horizonWeight, Finset.sum_range_zero]; exact inv_nonneg.mpr hpos.le
  | succ n ih =>
    rw [horizonWeight_succ]
    have e : 1 + (β : ℝ) * (1 - (β : ℝ))⁻¹ = (1 - (β : ℝ))⁻¹ := by
      linear_combination (-1 : ℝ) * hinv
    have := mul_le_mul_of_nonneg_left ih β.coe_nonneg
    linarith

/-- For `β < 1`, the misspecification weight is at most `β / (1 - β)²` at every horizon. -/
theorem gapWeight_le (β : ℝ≥0) (hβ : (β : ℝ) < 1) (n : ℕ) :
    gapWeight β n ≤ β * ((1 - (β : ℝ))⁻¹) ^ 2 := by
  have hpos : 0 < 1 - (β : ℝ) := by linarith
  have hinv : (1 - (β : ℝ))⁻¹ * (1 - β) = 1 := inv_mul_cancel₀ hpos.ne'
  induction n with
  | zero => simp only [gapWeight]; exact mul_nonneg β.coe_nonneg (sq_nonneg _)
  | succ n ih =>
    have hH := horizonWeight_le β hβ n
    have e : (β : ℝ) * ((1 - (β : ℝ))⁻¹ + β * ((1 - (β : ℝ))⁻¹) ^ 2) =
        β * ((1 - (β : ℝ))⁻¹) ^ 2 := by
      linear_combination (-(β : ℝ) * (1 - (β : ℝ))⁻¹) * hinv
    rw [gapWeight]
    calc (β : ℝ) * (horizonWeight β n + gapWeight β n)
        ≤ β * ((1 - (β : ℝ))⁻¹ + β * ((1 - (β : ℝ))⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hH ih) β.coe_nonneg
      _ = β * ((1 - (β : ℝ))⁻¹) ^ 2 := e

/-- Undiscounted, the misspecification weight is `n (n - 1) / 2`. -/
theorem gapWeight_one (n : ℕ) : gapWeight 1 n = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [gapWeight]
  | succ n ih =>
    rw [gapWeight, ih]
    simp only [horizonWeight, NNReal.coe_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_succ]
    ring

private theorem abs_sum_pmf_mul_le {α : Type*} [Fintype α] (d : FinDist α) {g : α → ℝ}
    {c : ℝ} (hg : ∀ i, |g i| ≤ c) : |∑ i, d.pmf i * g i| ≤ c := by
  calc |∑ i, d.pmf i * g i| ≤ ∑ i, |d.pmf i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d.pmf i * c := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (d.nonneg i)]
        exact mul_le_mul_of_nonneg_left (hg i) (d.nonneg i)
    _ = c := by rw [← Finset.sum_mul, d.sum_one, one_mul]

variable {X A Y : Type*} [Fintype X] [Fintype Y]

namespace Model

variable (P : Model X A Y) (β : ℝ≥0)

/-- The same decision problem with the signal law replaced by `Q`. -/
def withSignal (Q : A → X → FinDist Y) : Model X A Y where
  menu := P.menu
  available := P.available
  reward := P.reward
  row := P.row
  signal := Q

@[simp] theorem withSignal_menu (Q : A → X → FinDist Y) : (P.withSignal Q).menu = P.menu := rfl

@[simp] theorem withSignal_reward (Q : A → X → FinDist Y) (x : X) (a : A) :
    (P.withSignal Q).reward x a = P.reward x a := rfl

@[simp] theorem withSignal_row (Q : A → X → FinDist Y) (x : X) (a : A) :
    (P.withSignal Q).row x a = P.row x a := rfl

@[simp] theorem withSignal_signal (Q : A → X → FinDist Y) (a : A) (x : X) :
    (P.withSignal Q).signal a x = Q a x := rfl

/-- Policy values are bounded by the reward bound times the horizon weight. -/
theorem abs_policyValue_le [Fintype A] (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ)
    {R : ℝ} (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R) (n : ℕ) (h : List (A × Y)) (x : X) :
    |P.policyValue β σ n h x| ≤ R * horizonWeight β n := by
  induction n generalizing h x with
  | zero => simp [policyValue, horizonWeight]
  | succ n ih =>
    rw [policyValue]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have key : ∀ a, |(σ h).pmf a * (P.reward x a + (β : ℝ) *
        ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y *
          P.policyValue β σ n (h ++ [(a, y)]) x')| ≤
          (σ h).pmf a * (R * horizonWeight β (n + 1)) := by
      intro a
      by_cases ha : a ∈ P.menu
      · rw [abs_mul, abs_of_nonneg ((σ h).nonneg a)]
        refine mul_le_mul_of_nonneg_left ?_ ((σ h).nonneg a)
        set S := ∑ x', (P.row x a).pmf x' * ∑ y, (P.signal a x').pmf y *
          P.policyValue β σ n (h ++ [(a, y)]) x' with hS
        have hc : |S| ≤ R * horizonWeight β n :=
          abs_sum_pmf_mul_le _ fun x' ↦ abs_sum_pmf_mul_le _ fun y ↦ ih _ _
        have hb : |(β : ℝ) * S| ≤ β * (R * horizonWeight β n) := by
          rw [abs_mul, abs_of_nonneg β.coe_nonneg]
          exact mul_le_mul_of_nonneg_left hc β.coe_nonneg
        rw [horizonWeight_succ]
        linarith [abs_add_le (P.reward x a) ((β : ℝ) * S), hR x a ha]
      · rw [hσ h a ha, zero_mul, abs_zero, zero_mul]
    refine (Finset.sum_le_sum fun a _ ↦ key a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, (σ h).sum_one, one_mul]

/-- **Evaluation gap under a misspecified signal law.** If rewards on the menu are bounded by
`R` and every feasible cell satisfies `KL(P.signal a x' ‖ Q a x') ≤ ε` (which forces support
inclusion), then for every feasible history-dependent policy the true value and the value
computed under `Q` differ by at most `2 R √(ε / 2) · gapWeight β n`. -/
theorem abs_policyValue_withSignal_sub_le [Fintype A] (Q : A → X → FinDist Y)
    (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ) {R ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (hKL : ∀ a ∈ P.menu, ∀ x', FinDist.klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε)
    (n : ℕ) (h : List (A × Y)) (x : X) :
    |P.policyValue β σ n h x - (P.withSignal Q).policyValue β σ n h x| ≤
      2 * R * Real.sqrt (ε / 2) * gapWeight β n := by
  induction n generalizing h x with
  | zero => simp [policyValue, gapWeight]
  | succ n ih =>
    obtain ⟨a₀, ha₀⟩ := P.available
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR x a₀ ha₀)
    have hd0 : 0 ≤ 2 * R * horizonWeight β n :=
      mul_nonneg (mul_nonneg zero_le_two hR0) (horizonWeight_nonneg β n)
    have hdiff : P.policyValue β σ (n + 1) h x - (P.withSignal Q).policyValue β σ (n + 1) h x =
        ∑ a, (σ h).pmf a * ((β : ℝ) * ∑ x', (P.row x a).pmf x' *
          (∑ y, (P.signal a x').pmf y * P.policyValue β σ n (h ++ [(a, y)]) x' -
            ∑ y, (Q a x').pmf y * (P.withSignal Q).policyValue β σ n (h ++ [(a, y)]) x')) := by
      rw [policyValue, policyValue, ← Finset.sum_sub_distrib]
      simp only [withSignal_reward, withSignal_row, withSignal_signal]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have key : ∀ a, |(σ h).pmf a * ((β : ℝ) * ∑ x', (P.row x a).pmf x' *
          (∑ y, (P.signal a x').pmf y * P.policyValue β σ n (h ++ [(a, y)]) x' -
            ∑ y, (Q a x').pmf y * (P.withSignal Q).policyValue β σ n (h ++ [(a, y)]) x'))| ≤
          (σ h).pmf a * ((β : ℝ) * (2 * R * Real.sqrt (ε / 2) * gapWeight β n +
            2 * R * horizonWeight β n * Real.sqrt (ε / 2))) := by
      intro a
      by_cases ha : a ∈ P.menu
      · rw [abs_mul, abs_of_nonneg ((σ h).nonneg a)]
        refine mul_le_mul_of_nonneg_left ?_ ((σ h).nonneg a)
        rw [abs_mul, abs_of_nonneg β.coe_nonneg]
        refine mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le _ fun x' ↦ ?_) β.coe_nonneg
        -- One cell: a value error plus a change of signal law.
        set f : Y → ℝ := fun y ↦ (P.withSignal Q).policyValue β σ n (h ++ [(a, y)]) x' with hf
        change |∑ y, (P.signal a x').pmf y * P.policyValue β σ n (h ++ [(a, y)]) x' -
            ∑ y, (Q a x').pmf y * f y| ≤ _
        have hsplit : ∑ y, (P.signal a x').pmf y * P.policyValue β σ n (h ++ [(a, y)]) x' -
            ∑ y, (Q a x').pmf y * f y =
            ∑ y, (P.signal a x').pmf y * (P.policyValue β σ n (h ++ [(a, y)]) x' - f y) +
              (∑ y, (P.signal a x').pmf y * f y - ∑ y, (Q a x').pmf y * f y) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hsplit]
        have h1 : |∑ y, (P.signal a x').pmf y * (P.policyValue β σ n (h ++ [(a, y)]) x' - f y)|
            ≤ 2 * R * Real.sqrt (ε / 2) * gapWeight β n :=
          abs_sum_pmf_mul_le _ fun y ↦ ih _ _
        have hq : ∀ y, |f y| ≤ R * horizonWeight β n := fun y ↦
          (P.withSignal Q).abs_policyValue_le β σ (by exact hσ) (by exact hR) n _ _
        have hspan : ∀ y y', f y - f y' ≤ 2 * R * horizonWeight β n := by
          intro y y'
          have h₁ := abs_le.mp (hq y)
          have h₂ := abs_le.mp (hq y')
          linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        have hk := hKL a ha x'
        have hs : (P.signal a x').support ⊆ (Q a x').support :=
          (FinDist.klDiv_ne_top_iff _ _).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
        have hkr : FinDist.klDivReal (P.signal a x') (Q a x') hs ≤ ε := by
          rw [FinDist.klDiv_eq_ofReal hs] at hk
          exact (ENNReal.ofReal_le_ofReal_iff hε).1 hk
        have hpin := FinDist.abs_expect_sub_le_mul_sqrt_klDivReal (P.signal a x') (Q a x') hs hspan
        simp only [FinDist.expect_eq_sum, smul_eq_mul] at hpin
        have hmono : 2 * R * horizonWeight β n *
            Real.sqrt (FinDist.klDivReal (P.signal a x') (Q a x') hs / 2) ≤
              2 * R * horizonWeight β n * Real.sqrt (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hd0
        exact (abs_add_le _ _).trans (add_le_add h1 (hpin.trans hmono))
      · rw [hσ h a ha, zero_mul, abs_zero, zero_mul]
    refine (Finset.sum_le_sum fun a _ ↦ key a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, (σ h).sum_one, one_mul, gapWeight]
    ring

/-- The evaluation gap integrated against the prior. -/
theorem abs_expect_policyValue_withSignal_sub_le [Fintype A] (Q : A → X → FinDist Y)
    (σ : List (A × Y) → FinDist A) (hσ : P.Feasible σ) {R ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (hKL : ∀ a ∈ P.menu, ∀ x', FinDist.klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε)
    (N : ℕ) (b₀ : FinDist X) :
    |b₀.expect (P.policyValue β σ N []) - b₀.expect ((P.withSignal Q).policyValue β σ N [])| ≤
      2 * R * Real.sqrt (ε / 2) * gapWeight β N := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum, ← Finset.sum_sub_distrib]
  simp only [smul_eq_mul, ← mul_sub]
  exact abs_sum_pmf_mul_le b₀ fun x ↦
    P.abs_policyValue_withSignal_sub_le β Q σ hσ hε hR hKL N [] x

/-- **Robustness of the misspecified posterior policy.** Acting on the posterior recursion of
the believed signal law `Q` never beats the true optimum, and loses at most
`2 · 2 R √(ε / 2) · gapWeight β N` when every feasible cell has
`KL(P.signal a x' ‖ Q a x') ≤ ε`. -/
theorem misspecifiedLoss_le [Fintype A] [DecidableEq A] (Q : A → X → FinDist Y) {R ε : ℝ}
    (hε : 0 ≤ ε) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (hKL : ∀ a ∈ P.menu, ∀ x', FinDist.klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε)
    (N : ℕ) (b₀ : FinDist X) :
    0 ≤ P.beliefValue β N b₀ -
        b₀.expect (P.policyValue β ((P.withSignal Q).posteriorPolicy β N b₀) N []) ∧
      P.beliefValue β N b₀ -
        b₀.expect (P.policyValue β ((P.withSignal Q).posteriorPolicy β N b₀) N []) ≤
        2 * (2 * R * Real.sqrt (ε / 2) * gapWeight β N) := by
  have hQf : P.Feasible ((P.withSignal Q).posteriorPolicy β N b₀) :=
    (P.withSignal Q).posteriorPolicy_feasible β N b₀
  have h0 := P.policyValue_le_beliefValue β _ hQf N b₀
  refine ⟨by linarith, ?_⟩
  have h1 := P.policyValue_posteriorPolicy β N b₀
  have h2 := (P.withSignal Q).policyValue_le_beliefValue β (P.posteriorPolicy β N b₀)
    (by exact P.posteriorPolicy_feasible β N b₀) N b₀
  have h3 := (P.withSignal Q).policyValue_posteriorPolicy β N b₀
  have e1 := abs_le.mp (P.abs_expect_policyValue_withSignal_sub_le β Q _
    (P.posteriorPolicy_feasible β N b₀) hε hR hKL N b₀)
  have e2 := abs_le.mp (P.abs_expect_policyValue_withSignal_sub_le β Q _ hQf hε hR hKL N b₀)
  linarith [e1.1, e1.2, e2.1, e2.2]

/-- **Horizon-uniform robustness.** For `β < 1` the misspecification loss is at most
`4 R √(ε / 2) · β / (1 - β)²` at every horizon. -/
theorem misspecifiedLoss_le_discounted [Fintype A] [DecidableEq A] (Q : A → X → FinDist Y)
    (hβ : (β : ℝ) < 1) {R ε : ℝ} (hε : 0 ≤ ε) (hR : ∀ x, ∀ a ∈ P.menu, |P.reward x a| ≤ R)
    (hKL : ∀ a ∈ P.menu, ∀ x', FinDist.klDiv (P.signal a x') (Q a x') ≤ ENNReal.ofReal ε)
    (N : ℕ) (b₀ : FinDist X) :
    P.beliefValue β N b₀ -
        b₀.expect (P.policyValue β ((P.withSignal Q).posteriorPolicy β N b₀) N []) ≤
      4 * R * Real.sqrt (ε / 2) * (β * ((1 - (β : ℝ))⁻¹) ^ 2) := by
  obtain ⟨x, -⟩ := b₀.exists_pmf_pos
  obtain ⟨a₀, ha₀⟩ := P.available
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR x a₀ ha₀)
  have hc : 0 ≤ 4 * R * Real.sqrt (ε / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hR0) (Real.sqrt_nonneg _)
  have hl := (P.misspecifiedLoss_le β Q hε hR hKL N b₀).2
  have hg := mul_le_mul_of_nonneg_left (gapWeight_le β hβ N) hc
  linarith

end Model

/-! ### Falsifier: the believed law misses the true support at one cell -/

namespace MissedSupport

open Model

/-- The believed signal law always reports `true`. It misses the true signal `false` in the
hidden state `false`. -/
def believed : Bool → Bool → FinDist Bool := fun _ _ ↦ FinDist.pure true

/-- The fair coin prior. -/
def coin : FinDist Bool :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp only [Fintype.sum_bool]; norm_num⟩

/-- The misspecified model: `Dropped.model` with the believed signal law. -/
def misspecified : Model Bool Bool Bool := Dropped.model.withSignal believed

private theorem sum_pure_mul {S : Type*} [Fintype S] [DecidableEq S] (s : S) (f : S → ℝ) :
    ∑ x, (FinDist.pure s).pmf x * f x = f s := by
  have := FinDist.expect_pure s f
  rwa [FinDist.expect_eq_sum] at this

/-- A constant signal law leaves the prediction unchanged. -/
theorem garblingPosterior_const {S T : Type*} [Fintype S] [Fintype T] (μ : FinDist S)
    (κ : FinDist T) (t : T) : FinDist.garblingPosterior μ (fun _ ↦ κ) t = μ := by
  have hmix : (FinDist.finMixture μ fun _ ↦ κ).pmf t = κ.pmf t := by
    rw [FinDist.finMixture_pmf, ← Finset.sum_mul, μ.sum_one, one_mul]
  rcases eq_or_lt_of_le (κ.nonneg t) with h0 | hpos
  · unfold FinDist.garblingPosterior
    split_ifs with hc
    · rw [hmix, ← h0] at hc
      exact absurd hc (lt_irrefl 0)
    · rfl
  · refine FinDist.ext _ _ fun s ↦ ?_
    have hm := FinDist.garblingPosterior_mass μ (fun _ ↦ κ) s t
    rw [hmix] at hm
    have : κ.pmf t * (FinDist.garblingPosterior μ (fun _ ↦ κ) t).pmf s = κ.pmf t * μ.pmf s := by
      rw [hm, mul_comm]
    exact mul_left_cancel₀ hpos.ne' this

theorem predict_eq (b : FinDist Bool) (a : Bool) : misspecified.predict b a = b := by
  refine FinDist.ext _ _ fun x' ↦ ?_
  simp only [Model.predict, FinDist.finMixture_pmf]
  change ∑ x, b.pmf x * (FinDist.pure x).pmf x' = b.pmf x'
  rw [Fintype.sum_bool]
  cases x' <;> simp

theorem posterior_eq (b : FinDist Bool) (a y : Bool) : misspecified.posterior b a y = b := by
  rw [Model.posterior, predict_eq]
  exact garblingPosterior_const b (FinDist.pure true) y

theorem beliefAlong_eq (b : FinDist Bool) (h : List (Bool × Bool)) :
    misspecified.beliefAlong b h = b := by
  induction h generalizing b with
  | nil => rfl
  | cons e t ih =>
    change misspecified.beliefAlong (misspecified.posterior b e.1 e.2) t = b
    rw [posterior_eq, ih]

/-- A policy that reads only the length of the history earns nothing on average in
`Dropped.model` from the fair coin: the two hidden states cancel. -/
theorem openLoop_value (τ : ℕ → FinDist Bool) (n : ℕ) :
    ∀ h h' : List (Bool × Bool), h.length = h'.length →
      Dropped.model.policyValue 1 (fun g ↦ τ g.length) n h true +
        Dropped.model.policyValue 1 (fun g ↦ τ g.length) n h' false = 0 := by
  induction n with
  | zero => intro h h' _; simp [policyValue]
  | succ n ih =>
    intro h h' hl
    rw [policyValue, policyValue, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ht : ∑ x', ((Dropped.model).row true a).pmf x' * ∑ y,
        ((Dropped.model).signal a x').pmf y *
          Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h ++ [(a, y)]) x' =
        Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h ++ [(a, true)]) true := by
      change ∑ x', (FinDist.pure true).pmf x' * ∑ y, (FinDist.pure x').pmf y *
          Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h ++ [(a, y)]) x' = _
      rw [sum_pure_mul true, sum_pure_mul true]
    have hf : ∑ x', ((Dropped.model).row false a).pmf x' * ∑ y,
        ((Dropped.model).signal a x').pmf y *
          Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h' ++ [(a, y)]) x' =
        Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h' ++ [(a, false)]) false := by
      change ∑ x', (FinDist.pure false).pmf x' * ∑ y, (FinDist.pure x').pmf y *
          Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h' ++ [(a, y)]) x' = _
      rw [sum_pure_mul false, sum_pure_mul false]
    have hrec := ih (h ++ [(a, true)]) (h' ++ [(a, false)]) (by simp [hl])
    have hr : Dropped.model.reward true a + Dropped.model.reward false a = 0 := by
      cases a <;> simp [Dropped.model]
    have hτ : (τ h.length).pmf a = (τ h'.length).pmf a := by rw [hl]
    rw [ht, hf]
    simp only [NNReal.coe_one, one_mul]
    linear_combination (τ h'.length).pmf a * hr + (τ h'.length).pmf a * hrec +
      (Dropped.model.reward true a +
        Dropped.model.policyValue 1 (fun g ↦ τ g.length) n (h ++ [(a, true)]) true) * hτ

theorem coin_pmf : coin.pmf = Dropped.half := rfl

/-- **Falsifier.** In the act-or-pass problem with a perfectly informative signal, the believed
law `believed` misses the true signal at the hidden state `false`, and its divergence from the
truth is zero at every cell it covers. The bound `misspecifiedLoss_le` with `ε = 0` on the
covered cells would force zero loss, yet the misspecified posterior policy loses at least
`1/2`, the whole value of the signal, at horizon two from the fair coin. -/
theorem missedSupport_loss :
    (∀ a, ¬ (Dropped.model.signal a false).support ⊆ (believed a false).support) ∧
    (∀ a x', ∀ hs : (Dropped.model.signal a x').support ⊆ (believed a x').support,
      FinDist.klDivReal (Dropped.model.signal a x') (believed a x') hs = 0) ∧
    1 / 2 ≤ Dropped.model.beliefValue 1 2 coin -
      coin.expect (Dropped.model.policyValue 1 (misspecified.posteriorPolicy 1 2 coin) 2 []) := by
  refine ⟨fun a hs ↦ ?_, fun a x' hs ↦ ?_, ?_⟩
  · have hmem : false ∈ (Dropped.model.signal a false).support := by
      rw [FinDist.mem_support]
      change 0 < (FinDist.pure false).pmf false
      rw [FinDist.pure_pmf_self]
      exact one_pos
    have h2 := hs hmem
    rw [FinDist.mem_support] at h2
    have : (believed a false).pmf false = 0 := FinDist.pure_pmf_of_ne (by decide)
    linarith
  · cases x'
    · exfalso
      have hmem : false ∈ (Dropped.model.signal a false).support := by
        rw [FinDist.mem_support]
        change 0 < (FinDist.pure false).pmf false
        rw [FinDist.pure_pmf_self]
        exact one_pos
      have h2 := hs hmem
      rw [FinDist.mem_support] at h2
      have : (believed a false).pmf false = 0 := FinDist.pure_pmf_of_ne (by decide)
      linarith
    · exact FinDist.klDivReal_self (FinDist.pure true)
  · have hpol : misspecified.posteriorPolicy 1 2 coin =
        fun g ↦ FinDist.pure (misspecified.beliefGreedy 1 (2 - (g.length + 1)) coin) := by
      funext g
      rw [Model.posteriorPolicy, beliefAlong_eq]
    have hzero : coin.expect (Dropped.model.policyValue 1
        (misspecified.posteriorPolicy 1 2 coin) 2 []) = 0 := by
      have h2 := openLoop_value
        (fun k ↦ FinDist.pure (misspecified.beliefGreedy 1 (2 - (k + 1)) coin)) 2 [] [] rfl
      have h2' : Dropped.model.policyValue 1
          (fun g ↦ FinDist.pure (misspecified.beliefGreedy 1 (2 - (g.length + 1)) coin)) 2 []
            true +
          Dropped.model.policyValue 1
            (fun g ↦ FinDist.pure (misspecified.beliefGreedy 1 (2 - (g.length + 1)) coin)) 2 []
              false = 0 := h2
      rw [hpol, FinDist.expect_eq_sum, Fintype.sum_bool]
      simp only [smul_eq_mul]
      change (1 / 2 : ℝ) * _ + 1 / 2 * _ = 0
      linear_combination (1 / 2 : ℝ) * h2'
    have hv : 1 / 2 ≤ Dropped.model.beliefValue 1 2 coin := by
      rw [Model.beliefValue_eq_massValue, coin_pmf]
      exact Dropped.droppedSignal_value.2
    rw [hzero, sub_zero]
    exact hv

end MissedSupport

/-! ### The dynamic converse fails at unreachable states -/

namespace Unreachable

open Model

/-- Every action moves the hidden state to `true`, and the signal reveals the new state. The
reward `r` is arbitrary and the menu has both actions. -/
def model (r : Bool → Bool → ℝ) : Model Bool Bool Bool where
  menu := Finset.univ
  available := Finset.univ_nonempty
  reward := r
  row := fun _ _ ↦ FinDist.pure true
  signal := fun _ x' ↦ FinDist.pure x'

/-- Compression to no signal at all. -/
def blindKernel : Bool → Bool → FinDist Unit := fun _ _ ↦ FinDist.pure ()

theorem joint_true (r : Bool → Bool → ℝ) (a : Bool) (m : Bool → ℝ) :
    (model r).joint a true m = (∑ x, m x) • (FinDist.pure true).pmf := by
  funext x'
  simp only [Model.joint, model, Pi.smul_apply, smul_eq_mul]
  cases x' <;> simp [FinDist.pure_pmf]

theorem joint_false (r : Bool → Bool → ℝ) (a : Bool) (m : Bool → ℝ) :
    (model r).joint a false m = 0 := by
  funext x'
  simp only [Model.joint, model, Pi.zero_apply]
  cases x' <;> simp [FinDist.pure_pmf]

theorem joint_blind (r : Bool → Bool → ℝ) (a : Bool) (u : Unit) (m : Bool → ℝ) :
    ((model r).compress blindKernel).joint a u m = (∑ x, m x) • (FinDist.pure true).pmf := by
  cases u
  rw [joint_compress, Fintype.sum_bool, joint_true, joint_false]
  have h1 : (blindKernel a true).pmf u = 1 := FinDist.pure_pmf_self ()
  rw [h1, one_smul, smul_zero, add_zero]

/-- **Lossless for every reward.** Dropping the signal loses nothing, for every reward, discount,
horizon and nonnegative mass. -/
theorem lossless (r : Bool → Bool → ℝ) (β : ℝ≥0) (n : ℕ) (m : Bool → ℝ) :
    ((model r).compress blindKernel).massValue β n m = (model r).massValue β n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [Model.massValue_succ, Model.massValue_succ]
    refine Finset.sup'_congr _ rfl fun a _ ↦ ?_
    simp only [Model.massQ, Fintype.sum_unique, Fintype.sum_bool, joint_blind, joint_true,
      joint_false, Model.massValue_zero_mass, add_zero, ih]
    rfl

private theorem unit_eq (d e : FinDist Unit) : d = e :=
  FinDist.ext _ _ fun u ↦ by
    have h1 := d.sum_one
    have h2 := e.sum_one
    rw [Fintype.sum_unique] at h1 h2
    cases u
    exact h1.trans h2.symm

/-- **Not Blackwell-sufficient.** No kernel recovers the original signal from the compressed
one: the original signal separates the two hidden states. -/
theorem not_sufficient (r : Bool → Bool → ℝ) :
    ¬ ∃ ρ : Bool → Unit → FinDist Bool, ∀ a x',
      FinDist.finMixture (FinDist.finMixture ((model r).signal a x') (blindKernel a)) (ρ a) =
        (model r).signal a x' := by
  rintro ⟨ρ, hρ⟩
  have ht := hρ true true
  have hf := hρ true false
  rw [unit_eq (FinDist.finMixture ((model r).signal true true) (blindKernel true))
    (FinDist.finMixture ((model r).signal true false) (blindKernel true))] at ht
  have heq : (model r).signal true true = (model r).signal true false := ht.symm.trans hf
  have h := congrArg (fun d : FinDist Bool ↦ d.pmf true) heq
  simp [model, FinDist.pure_pmf] at h

/-- **Counterexample to the dynamic converse.** A compression can be lossless for every reward,
discount, horizon and prior without being Blackwell-sufficient, because the signal at a hidden
state that no transition reaches never matters. Two actions are available. -/
theorem lossless_not_sufficient :
    (∀ (r : Bool → Bool → ℝ) (β : ℝ≥0) (n : ℕ) (b : FinDist Bool),
      ((model r).compress blindKernel).beliefValue β n b = (model r).beliefValue β n b) ∧
    ∀ r : Bool → Bool → ℝ, ¬ ∃ ρ : Bool → Unit → FinDist Bool, ∀ a x',
      FinDist.finMixture (FinDist.finMixture ((model r).signal a x') (blindKernel a)) (ρ a) =
        (model r).signal a x' := by
  refine ⟨fun r β n b ↦ ?_, not_sufficient⟩
  rw [beliefValue_eq_massValue, beliefValue_eq_massValue]
  exact lossless r β n b.pmf

end Unreachable

end MathEconLib.DynamicProgramming.BeliefState
