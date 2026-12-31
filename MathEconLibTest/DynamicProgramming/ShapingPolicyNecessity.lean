/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Policy-necessity signatures, boundary cases, and the fixed-problem control

Signature pins for the policy-invariance characterization of
potential-based shaping (tie preservation on the deterministic test
family), the `β = 0` and `t = s` boundary corollaries, and the
fixed-problem counterexample: a two-state problem at `β = 1 / 2` with
nonpotential shaping where the originally strictly optimal stay policy
remains optimal after shaping.  The counterexample is the control
showing that universal quantification over rewards and kernels is
load-bearing: per-problem policy preservation does *not* force a
potential.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

namespace MathEconLibTest.ShapingPolicyNecessity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The headline characterization, at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) :
    (∃ Φ, IsPotentialDifference β Φ F) ↔ TestTiePreserved β hb hb1 F :=
  StochasticKernel.isPotentialDifference_iff_test_tie_preserved β hb hb1 F

/-- Necessity, at its exact statement: tie preservation on the test
family yields the explicit stay potential. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (h : TestTiePreserved β hb hb1 F) :
    IsPotentialDifference β (stayPotential β F) F :=
  StochasticKernel.isPotentialDifference_of_test_tie_preserved β hb hb1 F h

/-- The stay kernel's shaped value, at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (s₀ u : S) :
    (StochasticKernel.dirac s₀ s₀).valueOf β hb hb1
        ((StochasticKernel.dirac s₀ s₀).shapingMean F) u =
      F u u / (1 - (β u : ℝ)) :=
  StochasticKernel.valueOf_dirac_self_apply β hb hb1 F s₀ u

/-- The jump kernel's shaped value at its source, at its exact
statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) {s t : S} (hst : t ≠ s) :
    (StochasticKernel.dirac s t).valueOf β hb hb1
        ((StochasticKernel.dirac s t).shapingMean F) s =
      F s t + (β s : ℝ) * (F t t / (1 - (β t : ℝ))) :=
  StochasticKernel.valueOf_dirac_jump_apply β hb hb1 F hst

/-- Converse, at its exact statement: a potential difference makes
every kernel's shaped value at zero base reward exactly `-Φ`. -/
example (P : StochasticKernel S) (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) {Φ : S → ℝ} {F : S → S → ℝ}
    (hF : IsPotentialDifference β Φ F) :
    P.valueOf β hb hb1 (P.shapingMean F) = -Φ :=
  P.valueOf_shapingMean_eq_neg_of_isPotentialDifference β hb hb1 hF

/-- The unrestricted hypothesis implies the test-family hypothesis,
at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ)
    (hstay : ∀ s, (StochasticKernel.dirac s s).AllStateShapingOptimal
      β hb hb1 F)
    (hjump : ∀ s t, (StochasticKernel.dirac s t).AllStateShapingOptimal
      β hb hb1 F) :
    TestTiePreserved β hb hb1 F :=
  StochasticKernel.test_tie_preserved_of_allStateShapingOptimal β hb hb1
    F hstay hjump

/-- Boundary case `t = s`, at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (s : S) :
    (β s : ℝ) * stayPotential β F s - stayPotential β F s = F s s :=
  stayPotential_self_apply β hb hb1 F s

/-- Boundary case `β s = 0`, at its exact statement. -/
example (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (h : TestTiePreserved β hb hb1 F) {s : S}
    (hβ : β s = 0) (t : S) :
    F s t = F s s :=
  StochasticKernel.potentialDifference_apply_of_beta_eq_zero β hb hb1 F h
    hβ t

/-- At zero base reward every kernel has value zero, at its exact
statement. -/
example (P : StochasticKernel S) (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) :
    P.valueOf β hb hb1 (0 : S → ℝ) = 0 :=
  P.valueOf_zero β hb hb1

/-! ## The fixed-problem counterexample

States and actions are `Fin 2`.  Action `0` (stay) self-loops with
reward `0`; action `1` (switch) swaps the state with reward `-2`.  The
discount is the constant `β = 1 / 2`.  The shaping is
`F 0 1 = 1` and `F = 0` elsewhere, which is *not* a potential
difference.  Nevertheless the stay policy — the unique original
optimum, with value `0` against the switch value `-4` — remains
optimal after shaping: the shaped switch value is `(-8 / 3, -10 / 3)`,
still below the shaped stay value `0`.  So per-problem policy
preservation cannot replace the universal quantification in the
necessity theorem. -/

private noncomputable def half : ℝ≥0 := 1 / 2

private theorem half_lt_one : half < 1 := by norm_num [half]

private theorem half_coe : ((half : ℝ≥0) : ℝ) = 1 / 2 := by
  norm_num [half]

private def counterF : Fin 2 → Fin 2 → ℝ :=
  fun s s' => if s = 0 ∧ s' = 1 then 1 else 0

private theorem counterF_zero_zero : counterF 0 0 = 0 := by
  simp [counterF]

private theorem counterF_zero_one : counterF 0 1 = 1 := by
  simp [counterF]

private theorem counterF_one_zero : counterF 1 0 = 0 := by
  simp [counterF]

private theorem counterF_one_one : counterF 1 1 = 0 := by
  simp [counterF]

private theorem counterF_self (s : Fin 2) : counterF s s = 0 := by
  fin_cases s <;> simp [counterF]

private theorem counterF_succ (s : Fin 2) :
    counterF s (s + 1) = if s = 0 then 1 else 0 := by
  fin_cases s <;> simp [counterF]

private def counterMDP : FiniteMarkovDecisionProblem (Fin 2) (Fin 2) where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => Finset.univ_nonempty
  reward := fun _ a => if a = 0 then 0 else -2
  transitionProb := fun s a s' =>
    if a = 0 then (if s' = s then 1 else 0)
    else (if s' = s + 1 then 1 else 0)
  transitionProb_nonneg := by
    intro s a s'
    split_ifs <;> norm_num
  transitionProb_sum := by
    intro s a
    fin_cases s <;> fin_cases a <;> simp

private def stayπ : Fin 2 → Fin 2 := fun _ => 0

private def switchπ : Fin 2 → Fin 2 := fun _ => 1

private theorem reward_stay (s : Fin 2) :
    counterMDP.reward s (stayπ s) = 0 := by
  simp [counterMDP, stayπ]

private theorem reward_switch (s : Fin 2) :
    counterMDP.reward s (switchπ s) = -2 := by
  simp [counterMDP, switchπ]

private theorem expectedContinuation_stay (s : Fin 2) :
    counterMDP.expectedContinuation (counterF s) s (stayπ s) =
      counterF s s := by
  have h : counterMDP.expectedContinuation (counterF s) s (stayπ s) =
      ∑ s', counterMDP.transitionProb s (stayπ s) s' * counterF s s' :=
    rfl
  rw [h, Fin.sum_univ_two]
  fin_cases s <;> simp [counterMDP, stayπ, counterF]

private theorem expectedContinuation_switch (s : Fin 2) :
    counterMDP.expectedContinuation (counterF s) s (switchπ s) =
      counterF s (s + 1) := by
  have h : counterMDP.expectedContinuation (counterF s) s (switchπ s) =
      ∑ s', counterMDP.transitionProb s (switchπ s) s' * counterF s s' :=
    rfl
  rw [h, Fin.sum_univ_two]
  fin_cases s <;> simp [counterMDP, switchπ, counterF]

private theorem expect_switch (v : Fin 2 → ℝ) (s : Fin 2) :
    (counterMDP.stochasticKernel switchπ).expect v s = v (s + 1) := by
  rw [StochasticKernel.expect_apply]
  have hterm : ∀ s' : Fin 2,
      (counterMDP.stochasticKernel switchπ).prob s s' * v s' =
        if s' = s + 1 then v s' else 0 := by
    intro s'
    by_cases hs' : s' = s + 1 <;>
      simp [FiniteMarkovDecisionProblem.stochasticKernel, counterMDP,
        switchπ, hs']
  rw [Finset.sum_congr rfl (fun s' _ => hterm s'), Finset.sum_ite_eq']
  simp

private theorem expect_const (P : StochasticKernel (Fin 2)) (x : ℝ)
    (s : Fin 2) :
    P.expect (fun _ => x) s = x := by
  have h : P.expect (fun _ => x) s = ∑ s', P.prob s s' * x := rfl
  rw [h, ← Finset.sum_mul, P.prob_sum, one_mul]

/-- The counterexample shaping admits no potential. -/
example : ¬ ∃ Φ : Fin 2 → ℝ,
    IsPotentialDifference (fun _ => half) Φ counterF := by
  rintro ⟨Φ, hΦ⟩
  have h00 := hΦ 0 0
  have h11 := hΦ 1 1
  have h01 := hΦ 0 1
  rw [counterF_zero_zero] at h00
  rw [counterF_one_one] at h11
  rw [counterF_zero_one] at h01
  simp only [half_coe] at h00 h11 h01
  linarith

/-- The stay policy's shaped value is `0`. -/
private theorem stay_shaped_value :
    (counterMDP.stochasticKernel stayπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (stayπ s) +
          counterMDP.expectedContinuation (counterF s) s (stayπ s)) =
      0 := by
  have hR : (fun s => counterMDP.reward s (stayπ s) +
        counterMDP.expectedContinuation (counterF s) s (stayπ s)) =
      (0 : Fin 2 → ℝ) := by
    funext s
    rw [reward_stay, expectedContinuation_stay, counterF_self]
    simp
  rw [hR]
  exact StochasticKernel.valueOf_zero _ _ _ _

/-- The switch policy's shaped value is `(-8 / 3, -10 / 3)`. -/
private theorem switch_shaped_value :
    (counterMDP.stochasticKernel switchπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (switchπ s) +
          counterMDP.expectedContinuation (counterF s) s (switchπ s)) =
      fun s => if s = 0 then (-8 / 3 : ℝ) else (-10 / 3) := by
  symm
  apply (counterMDP.stochasticKernel switchπ).eq_valueOf
  funext s
  rw [(counterMDP.stochasticKernel switchπ).evalMap_apply,
    expect_switch]
  fin_cases s <;>
    simp [reward_switch, expectedContinuation_switch, counterF_zero_one,
      counterF_one_zero, half_coe] <;> norm_num

/-- The stay policy's unshaped value is `0`. -/
private theorem stay_orig_value :
    (counterMDP.stochasticKernel stayπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (stayπ s)) = 0 := by
  have hR : (fun s => counterMDP.reward s (stayπ s)) =
      (0 : Fin 2 → ℝ) := by
    funext s
    rw [reward_stay]
    rfl
  rw [hR]
  exact StochasticKernel.valueOf_zero _ _ _ _

/-- The switch policy's unshaped value is `-4`. -/
private theorem switch_orig_value :
    (counterMDP.stochasticKernel switchπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (switchπ s)) =
      fun _ => -4 := by
  have hR : (fun s => counterMDP.reward s (switchπ s)) =
      (fun _ => (-2 : ℝ)) := by
    funext s
    rw [reward_switch]
  symm
  apply (counterMDP.stochasticKernel switchπ).eq_valueOf
  funext s
  rw [hR, (counterMDP.stochasticKernel switchπ).evalMap_apply,
    expect_const]
  norm_num [half_coe]

/-- The counterexample, assembled: the stay policy is the strict
original optimum (`0` against `-4`) and remains optimal after
nonpotential shaping (shaped switch value `(-8 / 3, -10 / 3)` below
the shaped stay value `0`). -/
example : ∀ s : Fin 2,
    (counterMDP.stochasticKernel switchπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (switchπ s) +
          counterMDP.expectedContinuation (counterF s) s (switchπ s)) s ≤
    (counterMDP.stochasticKernel stayπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (stayπ s) +
          counterMDP.expectedContinuation (counterF s) s (stayπ s)) s ∧
    (counterMDP.stochasticKernel switchπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (switchπ s)) s ≤
    (counterMDP.stochasticKernel stayπ).valueOf (fun _ => half)
        (fun _ => le_rfl) half_lt_one
        (fun s => counterMDP.reward s (stayπ s)) s := by
  intro s
  rw [switch_shaped_value, stay_shaped_value, switch_orig_value,
    stay_orig_value]
  fin_cases s <;> simp <;> norm_num

end MathEconLibTest.ShapingPolicyNecessity
