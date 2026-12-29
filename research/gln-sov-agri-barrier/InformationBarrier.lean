/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.Histogram
public import MathEconLib.Decision.ThresholdEncoding
public import MathEconLibExamples.Decision.DiagnosticHistogram
public import AgriLib.DownsideReport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Observable reports cannot recover hidden downside

This optional cross-source client composes GLN-03, SOV-02 and AgriLib's
A053 at the precise revisions pinned by the isolated workflow. No lending
or crop-state observation is assumed. The encoder and its downstream
response can see only the public report. No encoder fee is charged.
The net value of acting is the target shortfall, possibly negative.
Prepared with OpenAI Codex.
-/

@[expose] public noncomputable section

open Finset AgriLib.Risk
open MathEconLib.Decision MathEconLib.Decision.ThresholdEncoding
open MathEconLib.Decision.Histogram

namespace MathEconLib.Examples.InformationBarrier

variable {S H M : Type*} [Fintype S] [Fintype H] [DecidableEq H]
variable (w x : S → ℝ) (t : ℝ) (r : S → H)

/-- Signed weighted benefit of acting on a public report cell. -/
def net (h : H) : ℝ := ∑ i ∈ univ with r i = h, w i * (t - x i)

/-- Welfare of an encoder and action rule that see only the public report. -/
def visiblePayoff (e : H → M) (p : M → Bool) : ℝ :=
  ∑ i, (if p (e (r i)) then w i * (t - x i) else 0)

/-- Aggregating by report proves that the encoder cannot distinguish states in its fibre. -/
theorem visiblePayoff_cells (e : H → M) (p : M → Bool) :
    visiblePayoff w x t r e p = ∑ h, (if p (e h) then net w x t r h else 0) := by
  unfold visiblePayoff
  rw [← sum_fiberwise univ r (fun i => if p (e (r i)) then w i * (t - x i) else 0)]
  apply sum_congr rfl
  intro h _
  by_cases he : p (e h) = true
  · simp only [he, ite_true, net]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp [he]
  · simp only [he]
    apply sum_eq_zero
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp [he]

/-- No report-measurable code and downstream action rule beats the full report. -/
theorem visible_le_pooled (e : H → M) (p : M → Bool) :
    visiblePayoff w x t r e p ≤ pooledDownside w x t r := by
  rw [visiblePayoff_cells]
  unfold pooledDownside
  apply sum_le_sum
  intro h _
  change (if p (e h) then net w x t r h else 0) ≤ max 0 (net w x t r h)
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- An observable zero threshold on the net cell value is sufficient.
This is not the hidden-state shortage indicator. -/
theorem threshold_attains :
    visiblePayoff w x t r (binaryEncoder (net w x t r) 0) id =
      pooledDownside w x t r := by
  rw [visiblePayoff_cells]
  unfold pooledDownside
  apply sum_congr rfl
  intro h _
  change (if binaryEncoder (net w x t r) 0 h then net w x t r h else 0) =
    max 0 (net w x t r h)
  by_cases he : 0 ≤ net w x t r h
  · simp [binaryEncoder, he]
  · simp [binaryEncoder, he, max_eq_left (le_of_not_ge he)]

/-- SOV-02 provides a canonical representative producing the same observable bit. -/
theorem snapped_attains [Nonempty H] :
    snap (net w x t r) 0 ∈ representatives (net w x t r) ∧
      visiblePayoff w x t r (binaryEncoder (net w x t r) (snap (net w x t r) 0)) id =
        pooledDownside w x t r := by
  refine ⟨snap_mem (net w x t r) 0, ?_⟩
  rw [binary_snap]
  exact threshold_attains w x t r

/-- The exact irreducible gap, reusing AgriLib's A053 cancellation identity. -/
theorem visible_loss_bound (e : H → M) (p : M → Bool) :
    (∑ h, cancelled w x t r h) ≤
      downsideExposure w x t - visiblePayoff w x t r e p := by
  rw [← pooling_gap]
  exact sub_le_sub_left (visible_le_pooled w x t r e p) _

/-- The measurable bit attains the exact cancellation floor. -/
theorem threshold_loss_exact :
    downsideExposure w x t - visiblePayoff w x t r (binaryEncoder (net w x t r) 0) id =
      ∑ h, cancelled w x t r h := by
  rw [threshold_attains, pooling_gap]

end MathEconLib.Examples.InformationBarrier

namespace MathEconLib.Examples.InformationBarrier.Diagnostic

open MathEconLib.Examples.DiagnosticHistogram
open MathEconLib.Examples.InformationBarrier

abbrev Scenario := Bool × Bool × Bool

def word (s : Scenario) : Fin 2 → Bool :=
  fun i => if i = 0 then s.2.1 else s.2.2

def report (s : Scenario) : Fin 3 :=
  if s.2.1 then (if s.2.2 then 2 else 1) else if s.2.2 then 1 else 0

def harvest (s : Scenario) : ℝ := if s.1 then 4 else 0

def weight (s : Scenario) : ℝ :=
  if s.2.1 = s.1 ∧ s.2.2 = s.1 then 5 / 16 else 1 / 16

/-- The eight scenario weights are exactly a fair prior times GLN-03's correlated report law. -/
theorem weight_matches_experiment (s : Scenario) :
    weight s = (1 / 2 : ℝ) * experiment.kernel s.1 (word s) := by
  have he : word s = (fun _ => s.1) ↔ s.2.1 = s.1 ∧ s.2.2 = s.1 := by
    constructor
    · intro h
      exact ⟨by simpa [word] using congrFun h 0, by simpa [word] using congrFun h 1⟩
    · rintro ⟨h₁,h₂⟩
      funext i
      simp [word, h₁,h₂]
  simp only [weight, experiment, he]
  split_ifs <;> norm_num

theorem weights_nonneg (s : Scenario) : 0 ≤ weight s := by
  unfold weight
  split_ifs <;> norm_num

/-- The public report is a bounded histogram code, not the latent crop state. -/
theorem report_count (s : Scenario) (a : Bool) :
    letterCount (word s) a = if a then (report s).val else 2 - (report s).val := by
  rcases s with ⟨θ,b,c⟩
  cases a <;> cases b <;> cases c <;>
    norm_num [word, report, letterCount, Finset.card_filter, Fin.sum_univ_two]

/-- GLN-03: replacing ordered reports by their public histogram does not
remove any additional signal payoff, for either act/pass response. -/
theorem order_blind_payoff (s s' : Scenario) (h : report s = report s') (a : Bool) :
    signalPayoff (fun _ => 1 / 2) experiment
      (fun θ z => if z then (2 : ℝ) - (if θ then 4 else 0) else 0) (word s) a =
    signalPayoff (fun _ => 1 / 2) experiment
      (fun θ z => if z then (2 : ℝ) - (if θ then 4 else 0) else 0) (word s') a := by
  have he : letterCount (word s) = letterCount (word s') := by
    funext b
    rw [report_count, report_count, h]
  exact signalPayoff_eq_of_letterCount_eq experiment _ _ experiment_exchangeable he a

/-- The hidden-state full-information benchmark and report-visible optimum differ. -/
theorem diagnostic_values :
    downsideExposure weight harvest 2 = 1 ∧ pooledDownside weight harvest 2 report = 1/2 := by
  constructor
  · norm_num [downsideExposure, weight, harvest, Fintype.sum_prod_type,
      Fintype.sum_bool, max_def]
  · unfold pooledDownside
    rw [Fin.sum_univ_three]
    simp_rw [Finset.sum_filter]
    norm_num [weight, harvest, report, Fintype.sum_prod_type, Fintype.sum_bool, max_def]

/-- Even an unrestricted finite report encoder cannot exceed one half. -/
theorem diagnostic_upper {M : Type*} (e : Fin 3 → M) (p : M → Bool) :
    visiblePayoff weight harvest 2 report e p ≤ 1/2 := by
  rw [← diagnostic_values.2]
  exact visible_le_pooled weight harvest 2 report e p

/-- The canonical observable binary threshold achieves one half, exactly. -/
theorem diagnostic_attains :
    visiblePayoff weight harvest 2 report
      (binaryEncoder (net weight harvest 2 report) (snap (net weight harvest 2 report) 0)) id =
        1/2 := by
  rw [(snapped_attains weight harvest 2 report).2, diagnostic_values.2]

end MathEconLib.Examples.InformationBarrier.Diagnostic

#print axioms MathEconLib.Examples.InformationBarrier.visiblePayoff_cells
#print axioms MathEconLib.Examples.InformationBarrier.visible_le_pooled
#print axioms MathEconLib.Examples.InformationBarrier.threshold_attains
#print axioms MathEconLib.Examples.InformationBarrier.snapped_attains
#print axioms MathEconLib.Examples.InformationBarrier.visible_loss_bound
#print axioms MathEconLib.Examples.InformationBarrier.threshold_loss_exact
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.weight_matches_experiment
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.weights_nonneg
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.report_count
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.order_blind_payoff
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.diagnostic_values
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.diagnostic_upper
#print axioms MathEconLib.Examples.InformationBarrier.Diagnostic.diagnostic_attains
