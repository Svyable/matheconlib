/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Dynamic signal comparison through the public API. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.DynamicProgramming.SignalDecision
open MathEconLib.Probability MathEconLib.Decision NNReal

noncomputable section

variable {S Θ A Y Z : Type*} [Fintype S] [Fintype Θ] [Fintype A] [Nonempty A]
  [Fintype Y] [Fintype Z] (E : Environment S Θ A) (P : S → Θ → FinDist Y)
  (Q : S → Θ → FinDist Z) (β : ℝ≥0) (hβ : β < 1)

example (w : S → ℝ) (s : S) :
    bellman (model E P) β w s = decisionValue (E.prior s) (P s) (payoff E β w s) :=
  bellman_eq_decisionValue E P β w s

example [Nonempty Θ] [Nonempty Y] (D b : S → ℝ)
    (hD : ∀ s a a' t, payoff E β (valueFunction (model E Q) β hβ) s a' t -
      payoff E β (valueFunction (model E Q) β hβ) s a t ≤ D s)
    (hb : ∀ s t a, deficiency (P s) (Q s) * D s +
      (β : ℝ) * (E.row s t a).expect b ≤ b s) :
    valueFunction (model E P) β hβ - valueFunction (model E Q) β hβ ≤ b :=
  value_sub_le_of_budget E P Q β hβ D b hD hb

example :
    valueFunction (model (guessing Bool) (fun _ t ↦ FinDist.pure t)) (1/2) (by norm_num) () -
      valueFunction (model (guessing Bool) (fun _ _ ↦ FinDist.pure ())) (1/2) (by norm_num) () =
      1 := by
  rw [guessing_gap]
  norm_num

-- An accurate prediction earns a unit next period. Current rewards have zero
-- action spread everywhere, yet losing the signal has a strictly positive cost.
private def delayed : Environment Bool Bool Bool where
  prior _ := FinDist.uniform
  reward s _ _ := if s then 1 else 0
  row _ t a := FinDist.pure (t == a)

example (s t a b : Bool) : delayed.reward s t b - delayed.reward s t a = 0 := sub_self _

private def reveal : Bool → Bool → FinDist Bool := fun _ t ↦ FinDist.pure t
private def silence : Bool → Bool → FinDist Unit := fun _ _ ↦ FinDist.pure ()

example :
    valueFunction (model delayed reveal) (1/2) (by norm_num) false -
      valueFunction (model delayed silence) (1/2) (by norm_num) false ≥ 1/2 := by
  let v : Bool → ℝ := fun s ↦ if s then 2 else 1
  let w : Bool → ℝ := fun s ↦ if s then 3/2 else 1/2
  have hv : v ≤ bellman (model delayed reveal) (1/2) v := by
    intro s
    refine le_trans ?_ (score_le_bellman _ _ _ _ (a := id) (by simp [model]))
    rw [score_eq_rulePayoff]
    cases s <;> norm_num [rulePayoff, payoff, delayed, reveal, FinDist.expect_pure,
      FinDist.expect_const, v]
  have hw : bellman (model delayed silence) (1/2) w ≤ w := by
    intro s
    apply Finset.sup'_le
    intro r _
    rw [score_eq_rulePayoff]
    simp only [rulePayoff, payoff, delayed, silence, FinDist.expect_pure]
    cases s <;> cases h : r () <;>
      norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, w]
  have h₁ := le_of_bellman_bounds _ _ (by norm_num) hv (fixed _ _ (by norm_num)).le false
  have h₂ := le_of_bellman_bounds _ _ (by norm_num) (fixed _ _ (by norm_num)).ge hw false
  exact le_trans (by norm_num [v, w] : (1:ℝ)/2 ≤ v false - w false) (sub_le_sub h₁ h₂)

example [Nonempty Θ] [Nonempty Y] (R : S → FinDist S) :
    ∃ p : S → FinDist Θ, ∃ g : S → Y → Θ → ℝ, (∀ s, g s ∈ Set.Icc 0 1) ∧
      IsLeast {b : S → ℝ | ∀ s, deficiency (P s) (Q s) + (β : ℝ) * (R s).expect b ≤ b s}
        (valueFunction (model (markov R p g) P) β hβ -
          valueFunction (model (markov R p g) Q) β hβ) :=
  exists_markov_least_budget P Q β hβ R

end
