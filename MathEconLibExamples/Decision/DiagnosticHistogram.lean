/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.Histogram
import Mathlib.Tactic.NormNum

/-!
# Repeated diagnostic reports

A decision maker observes two binary reports about a binary state. With
probability one half both reports reveal the state; otherwise the four
ordered report pairs have equal probability. This explicitly permits
correlated reports. Correct decisions pay one, incorrect decisions pay
zero. Equal-count reports then admit a common optimal decision.
Prepared with OpenAI Codex.
-/

@[expose] public section

namespace MathEconLib.Examples.DiagnosticHistogram

open Finset MathEconLib.Decision MathEconLib.Decision.Histogram

open Classical in
noncomputable def experiment : FiniteExperiment Bool (Fin 2 → Bool) where
  kernel θ w := 1 / 8 + if w = (fun _ => θ) then 1 / 2 else 0
  kernel_nonneg := by
    intro θ w
    change 0 ≤ (1 / 8 : ℝ) + if w = (fun _ => θ) then 1 / 2 else 0
    split_ifs <;> norm_num
  kernel_sum_one := by
    intro θ
    classical
    change (∑ w : Fin 2 → Bool, ((1 / 8 : ℝ) + if w = (fun _ => θ) then 1 / 2 else 0)) = 1
    norm_num [Finset.sum_add_distrib, Fintype.card_pi, Finset.prod_const]

/-- Each state's report distribution is invariant under swapping reports. -/
theorem experiment_exchangeable (θ : Bool) (w : Fin 2 → Bool)
    (σ : Equiv.Perm (Fin 2)) : experiment.kernel θ (w ∘ σ) = experiment.kernel θ w := by
  have heq : (w ∘ σ = fun _ => θ) ↔ w = fun _ => θ := by
    constructor
    · intro h
      funext i
      simpa [Function.comp_def] using congrFun h (σ.symm i)
    · rintro rfl
      rfl
  simp [experiment, heq]

/-- A binary prediction can be optimized once per realized report histogram. -/
theorem shared_decision (w : Fin 2 → Bool) :
    ∃ a : Bool, ∀ w₀, letterCount w₀ = letterCount w →
      ∀ b : Bool, signalPayoff (fun _ => 1 / 2) experiment
        (fun θ z => if θ = z then 1 else 0) w₀ b ≤
      signalPayoff (fun _ => 1 / 2) experiment
        (fun θ z => if θ = z then 1 else 0) w₀ a :=
  exists_common_optimal_action experiment (fun _ => 1 / 2)
    (fun θ z => if θ = z then 1 else 0) experiment_exchangeable w

end MathEconLib.Examples.DiagnosticHistogram

#print axioms MathEconLib.Examples.DiagnosticHistogram.experiment_exchangeable
#print axioms MathEconLib.Examples.DiagnosticHistogram.shared_decision
