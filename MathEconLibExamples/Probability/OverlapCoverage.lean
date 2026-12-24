/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.OverlapCertificate
import Mathlib.Tactic.Linarith

/-!
# Coverage with correlated channels

Three readings of the restricted-overlap certificate
`MathEconLib.Probability.FinDist.OverlapCertificate`. Each uses `FinDist.probEvent` for its
events and introduces no new definitions.

* **Program coverage under imperfect targeting.** Outreach channels reach households, some of
  them outside the eligible population. Only the eligible part of each channel's reach counts.
  A floor on each channel's eligible reach and a cap on how much that reach overlaps with the
  other channels give a floor on eligible coverage, and so a test for a coverage target.
* **Correlated backup care.** A household lists backup providers whose availability is
  correlated (they share a commute, a school calendar, an illness season). The certificate caps
  the probability of a care gap, a day with no listed provider available.
* **Redundant signals.** A detector combines signals. Counting a copy of a signal again leaves
  the overlap-sum certificate unchanged, so redundancy earns no spurious detection power.
-/

@[expose] public section

namespace MathEconLib.Examples.Probability.OverlapCoverage

open MathEconLib.Probability FinDist

variable {α ι : Type*} [Fintype α] (d : FinDist α)

/-! ### Program coverage under imperfect targeting -/

section Targeting

variable (S : Finset ι) (reach : ι → Set α) [∀ i, DecidablePred (· ∈ reach i)]
  (T : Set α) [DecidablePred (· ∈ T)] (covered : Set α) [DecidablePred (· ∈ covered)]

/-- **Eligible coverage floor.** Channel `i` reaches the eligible population `T` with
probability at least `μ ≥ 0`, and its eligible reach overlaps the eligible reach of the
selected channels by at most `C > 0` in total. Then the eligible households reached by some
selected channel have probability at least `|S| μ² / C`. Reach outside `T` (leakage) neither
helps nor hurts. -/
theorem card_mul_sq_div_le_eligible_coverage
    (hcov : ∀ x, x ∈ covered ↔ x ∈ T ∧ ∃ i ∈ S, x ∈ reach i)
    {μ C : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C) (hp : ∀ i ∈ S, μ ≤ d.probEvent (reach i ∩ T))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, d.probEvent ((reach i ∩ T) ∩ (reach j ∩ T)) ≤ C) :
    (S.card : ℝ) * μ ^ 2 / C ≤ d.probEvent covered :=
  d.card_mul_sq_div_le_probEvent_of_row_le S (fun i ↦ reach i ∩ T) covered
    (fun i hi x hx ↦ by obtain ⟨h1, h2⟩ := hx; exact (hcov x).2 ⟨h2, i, hi, h1⟩) hμ hC hp hrow

/-- **Coverage target test.** If `|S| μ² ≥ τ C`, the eligible coverage meets the target `τ`.
The test uses only per-channel eligible reach and a row cap on overlaps, never an
independence assumption. -/
theorem eligible_coverage_ge_of_target
    (hcov : ∀ x, x ∈ covered ↔ x ∈ T ∧ ∃ i ∈ S, x ∈ reach i)
    {μ C τ : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C) (hp : ∀ i ∈ S, μ ≤ d.probEvent (reach i ∩ T))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, d.probEvent ((reach i ∩ T) ∩ (reach j ∩ T)) ≤ C)
    (htarget : τ * C ≤ (S.card : ℝ) * μ ^ 2) :
    τ ≤ d.probEvent covered := by
  have h := card_mul_sq_div_le_eligible_coverage d S reach T covered hcov hμ hC hp hrow
  rw [div_le_iff₀ hC] at h
  nlinarith [htarget, h, hC]

end Targeting

/-! ### Correlated backup care -/

section BackupCare

variable (S : Finset ι) (available : ι → Set α) [∀ i, DecidablePred (· ∈ available i)]
  (covered gap : Set α) [DecidablePred (· ∈ gap)]

/-- **Care-gap cap.** Each listed provider is available with probability at least `μ ≥ 0`,
and each provider's availability overlaps the listed providers' by at most `C > 0` in total.
A care gap (no listed provider available) has probability at most `1 - |S| μ² / C`. -/
theorem probEvent_gap_le (hcov : ∀ x, x ∈ covered ↔ ∃ i ∈ S, x ∈ available i)
    (hgap : ∀ x, x ∈ gap ↔ x ∉ covered) {μ C : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hp : ∀ i ∈ S, μ ≤ d.probEvent (available i))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, d.probEvent (available i ∩ available j) ≤ C) :
    d.probEvent gap ≤ 1 - (S.card : ℝ) * μ ^ 2 / C := by
  classical
  have h := d.card_mul_sq_div_le_probEvent_of_row_le S available covered
    (fun i hi x hx ↦ (hcov x).2 ⟨i, hi, hx⟩) hμ hC hp hrow
  have hsum := d.probEvent_add_probEvent_of_compl hgap
  linarith

end BackupCare

/-! ### Redundant signals -/

section Signals

/-- **Copies earn nothing.** For `m ≥ 1` copies of one signal event of positive probability,
the overlap-sum certificate `(∑ Pr)² / ∑∑ Pr(∩)` equals the probability of the signal itself,
whatever `m` is. -/
theorem certificate_of_copies_eq {m : ℕ} (hm : 0 < m) (E : Fin m → Set α)
    [∀ i, DecidablePred (· ∈ E i)] (e : Set α) [DecidablePred (· ∈ e)]
    (hE : ∀ i x, x ∈ E i ↔ x ∈ e) (he : 0 < d.probEvent e) :
    (∑ i, d.probEvent (E i)) ^ 2 / ∑ i, ∑ j, d.probEvent (E i ∩ E j) = d.probEvent e := by
  have h1 : ∀ i, d.probEvent (E i) = d.probEvent e := fun i ↦ d.probEvent_congr (hE i)
  have h2 : ∀ i j, d.probEvent (E i ∩ E j) = d.probEvent e := fun i j ↦
    d.probEvent_congr fun x ↦ by rw [Set.mem_inter_iff, hE i, hE j, and_self]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_eq_iff (mul_ne_zero hm'.ne' (mul_ne_zero hm'.ne' he.ne'))]
  ring

/-- **Detection floor.** Any detector that fires whenever some selected signal fires does so
with probability at least the overlap-sum certificate of the signals. -/
theorem certificate_le_probEvent_detect (S : Finset ι) (fire : ι → Set α)
    [∀ i, DecidablePred (· ∈ fire i)] (detect : Set α) [DecidablePred (· ∈ detect)]
    (hdetect : ∀ i ∈ S, fire i ⊆ detect) :
    (∑ i ∈ S, d.probEvent (fire i)) ^ 2 / ∑ i ∈ S, ∑ j ∈ S, d.probEvent (fire i ∩ fire j) ≤
      d.probEvent detect := by
  simpa only [one_mul] using d.sq_sum_mul_probEvent_div_le S fire detect hdetect fun _ ↦ 1

end Signals

end MathEconLib.Examples.Probability.OverlapCoverage
