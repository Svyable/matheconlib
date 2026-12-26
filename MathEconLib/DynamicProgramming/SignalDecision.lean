/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Deficiency
public import MathEconLib.DynamicProgramming.LossBudget
import Mathlib.Tactic.Linarith

/-!
# The discounted cost of replacing a signal

At each observed state a fresh shock is drawn, a report is observed, and an
action is chosen. Both reward and transition can depend on the shock and
action. All persistent information relevant to future draws must be in the
observed state. A decision rule on reports is a single Bellman action.

Use the spread across actions of reward plus discounted continuation at the
replacement value. This accounts for changes in future opportunities even
when immediate rewards coincide. The static randomization result comes from
Decision.Deficiency, and DynamicProgramming.LossBudget handles recurrence.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.Decision NNReal
open MathEconLib.DynamicProgramming.StochasticBellman

namespace MathEconLib.DynamicProgramming.SignalDecision

/-- The primitives held fixed when comparing observation channels. -/
structure Environment (S Θ A : Type*) [Fintype S] [Fintype Θ] where
  /-- Conditional shock distribution at the current state. -/
  prior : S → FinDist Θ
  /-- Return after the action is chosen. -/
  reward : S → Θ → A → ℝ
  /-- Transition after the action is chosen. -/
  row : S → Θ → A → FinDist S

variable {S Θ A Y Z : Type*} [Fintype S] [Fintype Θ] [Fintype A] [Nonempty A]
  [Fintype Y] [Fintype Z] (E : Environment S Θ A) (P : S → Θ → FinDist Y)
  (Q : S → Θ → FinDist Z) (β : ℝ≥0)

/-- The planner chooses a contingent action for each possible report. -/
def model : Model S (Y → A) := by
  classical
  exact {
    menu := fun _ ↦ Finset.univ
    available := fun _ ↦ Finset.univ_nonempty
    reward := fun s r ↦ rulePayoff (E.prior s) (P s) (fun a t ↦ E.reward s t a) r
    row := fun s r ↦ FinDist.finMixture (E.prior s) fun t ↦
      FinDist.finMixture (P s t) fun y ↦ E.row s t (r y) }

/-- Payoff in the conditional static decision at a reference continuation. -/
def payoff (w : S → ℝ) (s : S) (a : A) (t : Θ) : ℝ :=
  E.reward s t a + (β : ℝ) * (E.row s t a).expect w

private theorem affine {X : Type*} [Fintype X] (p : FinDist X) (f g : X → ℝ) (d : ℝ) :
    p.expect (fun x ↦ f x + d * g x) = p.expect f + d * p.expect g := by
  refine (p.expect_add f (d • g)).trans ?_
  exact congrArg (p.expect f + ·) (p.expect_smul d g)

private theorem avg_le {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) (c d b : ℝ)
    (h : ∀ x, c + d * f x ≤ b) : c + d * p.expect f ≤ b := by
  have e := p.expect_mono _ (fun _ ↦ b) h
  rw [affine, FinDist.expect_const, FinDist.expect_const] at e
  exact e

/-- Evaluate a rule without constructing posterior distributions. -/
theorem score_eq_rulePayoff (w : S → ℝ) (s : S) (r : Y → A) :
    score (model E P) β w s r = rulePayoff (E.prior s) (P s) (payoff E β w s) r := by
  simp only [score, model, rulePayoff, payoff, FinDist.expect_finMixture, affine]

/-- The Bellman update is exactly a static decision at continuation payoffs. -/
theorem bellman_eq_decisionValue (w : S → ℝ) (s : S) :
    bellman (model E P) β w s = decisionValue (E.prior s) (P s) (payoff E β w s) := by
  apply le_antisymm
  · obtain ⟨r, _, h⟩ := attained (model E P) β w s
    rw [h, score_eq_rulePayoff]
    exact rulePayoff_le_decisionValue _ _ _ _
  · obtain ⟨r, h⟩ := exists_rulePayoff_eq_decisionValue (E.prior s) (P s) (payoff E β w s)
    rw [← h, ← score_eq_rulePayoff]
    exact score_le_bellman _ _ _ _ (by simp [model])

variable [Nonempty Θ] [Nonempty Y] (hβ : β < 1)

/-- Price a change of channel at the replacement model's optimal continuation. -/
theorem residual_le_deficiency_mul (D : S → ℝ)
    (hD : ∀ s a b t, payoff E β (valueFunction (model E Q) β hβ) s b t -
      payoff E β (valueFunction (model E Q) β hβ) s a t ≤ D s) (s : S) :
    bellman (model E P) β (valueFunction (model E Q) β hβ) s -
      valueFunction (model E Q) β hβ s ≤ deficiency (P s) (Q s) * D s := by
  have h := decisionValue_sub_le_deficiency_mul (E.prior s) (P s) (Q s) _ (hD s)
  rw [← bellman_eq_decisionValue, ← bellman_eq_decisionValue, fixed] at h
  exact h

/-- Statewise lifetime loss. The budget need only be checked on primitive
shock-action pairs, without enumerating contingent rules. -/
theorem value_sub_le_of_budget (D b : S → ℝ)
    (hD : ∀ s a a' t, payoff E β (valueFunction (model E Q) β hβ) s a' t -
      payoff E β (valueFunction (model E Q) β hβ) s a t ≤ D s)
    (hb : ∀ s t a, deficiency (P s) (Q s) * D s +
      (β : ℝ) * (E.row s t a).expect b ≤ b s) :
    valueFunction (model E P) β hβ - valueFunction (model E Q) β hβ ≤ b := by
  apply valueFunction_sub_le_of_budget _ _ _ _ _ _ (residual_le_deficiency_mul E P Q β hβ D hD)
  intro s r _
  simp only [model, FinDist.expect_finMixture]
  apply avg_le
  intro t
  apply avg_le
  exact fun y ↦ hb s t (r y)

/-- If the product of deficiency and spread is uniformly bounded by c,
the lifetime value difference is bounded by the discounted sum of c. -/
theorem value_sub_le_uniform (D : S → ℝ) (c : ℝ)
    (hD : ∀ s a b t, payoff E β (valueFunction (model E Q) β hβ) s b t -
      payoff E β (valueFunction (model E Q) β hβ) s a t ≤ D s)
    (hc : ∀ s, deficiency (P s) (Q s) * D s ≤ c) (s : S) :
    valueFunction (model E P) β hβ s - valueFunction (model E Q) β hβ s ≤
      c / (1 - (β : ℝ)) :=
  valueFunction_sub_le_of_uniform _ _ _ _ _ (fun i ↦
    (residual_le_deficiency_mul E P Q β hβ D hD i).trans (hc i)) s

/-- When actions cannot affect the transition, immediate spreads suffice. -/
theorem value_sub_le_of_exogenous (D : S → ℝ) (c : ℝ)
    (hr : ∀ s t a b, E.row s t a = E.row s t b)
    (hD : ∀ s a b t, E.reward s t b - E.reward s t a ≤ D s)
    (hc : ∀ s, deficiency (P s) (Q s) * D s ≤ c) (s : S) :
    valueFunction (model E P) β hβ s - valueFunction (model E Q) β hβ s ≤
      c / (1 - (β : ℝ)) := by
  refine value_sub_le_uniform E P Q β hβ D c ?_ hc s
  intro i a b t
  unfold payoff
  rw [hr i t b a, add_sub_add_right_eq_sub]
  exact hD i a b t

omit [Nonempty Θ] [Nonempty Y] in
/-- Garbling the report at each state weakly lowers discounted value. -/
theorem value_garble_le (K : S → Y → FinDist Z) :
    valueFunction (model E (fun s t ↦ FinDist.finMixture (P s t) (K s))) β hβ ≤
      valueFunction (model E P) β hβ := by
  apply le_of_bellman_bounds _ β hβ (fixed _ _ hβ).ge
  intro s
  refine le_trans ?_ (congrFun (fixed (model E P) β hβ) s).le
  rw [bellman_eq_decisionValue, bellman_eq_decisionValue]
  exact decisionValue_garble_le _ _ _ _

section Markov

variable (R : S → FinDist S) (π : S → FinDist Θ) (u : S → A → Θ → ℝ)

/-- A sequence of decision problems indexed by an exogenous Markov chain.
The shock distribution and the observation channel can vary by state. -/
def markov : Environment S Θ A where
  prior := π
  reward s t a := u s a t
  row s _ _ := R s

omit [Nonempty Θ] [Nonempty Y] in
/-- Each visit earns the static optimum before continuing along the chain. -/
theorem markov_value_eq (s : S) :
    valueFunction (model (markov R π u) P) β hβ s =
      decisionValue (π s) (P s) (u s) +
        (β : ℝ) * (R s).expect (valueFunction (model (markov R π u) P) β hβ) := by
  let M := model (markov R π u) P
  let v := valueFunction M β hβ
  have he (r : Y → A) : score M β v s r =
      rulePayoff (π s) (P s) (u s) r + (β : ℝ) * (R s).expect v := by
    simp only [M, score, model, markov, FinDist.expect_finMixture, FinDist.expect_const]
  apply le_antisymm
  · obtain ⟨r, _, hr⟩ := attained M β v s
    exact ((congrFun (fixed M β hβ) s).symm.trans (hr.trans (he r))).le.trans
      (add_le_add (rulePayoff_le_decisionValue _ _ _ _) le_rfl)
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue (π s) (P s) (u s)
    rw [← hr]
    exact (he r).symm.le.trans ((score_le_bellman M β v s (by simp [M, model])).trans_eq
      (congrFun (fixed M β hβ) s))

/-- A single family of bounded menus and priors realizes the least discounted
deficiency budget simultaneously at all initial states. The menus need only
one action per target report. -/
theorem exists_markov_least_budget :
    ∃ p : S → FinDist Θ, ∃ g : S → Y → Θ → ℝ, (∀ s, g s ∈ Set.Icc 0 1) ∧
      IsLeast {b : S → ℝ | ∀ s, deficiency (P s) (Q s) + (β : ℝ) * (R s).expect b ≤ b s}
        (valueFunction (model (markov R p g) P) β hβ -
          valueFunction (model (markov R p g) Q) β hβ) := by
  have hx (s : S) : ∃ p : FinDist Θ, ∃ g : Y → Θ → ℝ, g ∈ Set.Icc 0 1 ∧
      decisionValue p (P s) g - decisionValue p (Q s) g = deficiency (P s) (Q s) := by
    obtain ⟨_, _, h⟩ := deficiency_attained (P s) (Q s)
    exact h
  choose p g hg he using hx
  refine ⟨p, g, hg, ?_⟩
  let M := model (markov R p g) P
  let N := model (markov R p g) Q
  let d := valueFunction M β hβ - valueFunction N β hβ
  have hd (s : S) : deficiency (P s) (Q s) + (β : ℝ) * (R s).expect d = d s := by
    change deficiency (P s) (Q s) + (β : ℝ) * (R s).expect
      (fun i ↦ valueFunction M β hβ i - valueFunction N β hβ i) = d s
    unfold d M N
    rw [FinDist.expect_sub, Pi.sub_apply, ← he s]
    conv_rhs =>
      rw [markov_value_eq, markov_value_eq Q]
    ring
  change IsLeast _ d
  refine ⟨fun s ↦ (hd s).le, ?_⟩
  intro b hb
  apply le_of_bellman_bounds (budgetModel M (fun s ↦ deficiency (P s) (Q s))) β hβ
  · intro s
    obtain ⟨r, hr⟩ := M.available s
    refine le_trans ?_ (score_le_bellman _ _ _ _ hr)
    simpa only [score, budgetModel, M, model, markov, FinDist.expect_finMixture,
      FinDist.expect_const] using (hd s).ge
  · intro s
    apply Finset.sup'_le
    intro r _
    simpa only [score, budgetModel, M, model, markov, FinDist.expect_finMixture,
      FinDist.expect_const] using hb s

/-- The same witness dominates every other bounded decision problem along
the chain, even with a different finite action set and different priors. -/
theorem exists_worst_markov_decision :
    ∃ p : S → FinDist Θ, ∃ g : S → Y → Θ → ℝ, (∀ s, g s ∈ Set.Icc 0 1) ∧
      ∀ (B : Type*) [Fintype B] [Nonempty B] (q : S → FinDist Θ) (f : S → B → Θ → ℝ),
        (∀ s, f s ∈ Set.Icc 0 1) →
        valueFunction (model (markov R q f) P) β hβ -
          valueFunction (model (markov R q f) Q) β hβ ≤
        valueFunction (model (markov R p g) P) β hβ -
          valueFunction (model (markov R p g) Q) β hβ := by
  obtain ⟨p, g, hg, h⟩ := exists_markov_least_budget P Q β hβ R
  refine ⟨p, g, hg, ?_⟩
  intro B _ _ q f hf
  apply value_sub_le_of_budget _ _ _ _ _ (fun _ ↦ 1)
  · intro s a b t
    simp only [payoff, markov, add_sub_add_right_eq_sub]
    exact (sub_le_self _ (show 0 ≤ f s a t from (hf s).1 a t)).trans ((hf s).2 b t)
  · intro s t a
    rw [mul_one]
    exact h.1 s

end Markov

section Guess

variable (Θ : Type*) [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]

/-- Repeatedly predict a fresh uniform draw, receiving one for a correct guess. -/
def guessing : Environment Unit Θ Θ where
  prior _ := FinDist.uniform
  reward _ t a := if t = a then 1 else 0
  row _ _ _ := FinDist.pure ()

/-- The uniform bound is sharp at every discount and alphabet size. Revelation
versus silence loses exactly (1 − 1/n) per period in repeated guessing. -/
theorem guessing_gap :
    valueFunction (model (guessing Θ) (fun _ t ↦ FinDist.pure t)) β hβ () -
      valueFunction (model (guessing Θ) (fun _ _ ↦ FinDist.pure ())) β hβ () =
      (1 - (Fintype.card Θ : ℝ)⁻¹) / (1 - (β : ℝ)) := by
  let R := model (guessing Θ) (fun _ t ↦ FinDist.pure t)
  let N := model (guessing Θ) (fun _ _ ↦ FinDist.pure ())
  let v := valueFunction R β hβ
  let w := valueFunction N β hβ
  apply le_antisymm
  · refine value_sub_le_of_exogenous _ _ _ β hβ (fun _ ↦ 1) _ (by intros; rfl) ?_ ?_ ()
    · intro s a b t
      simp only [guessing]
      split_ifs <;> norm_num
    · intro s
      rw [deficiency_perfect_noInfo, mul_one]
  have hv : 1 + (β : ℝ) * v () ≤ v () := by
    have h := (score_le_bellman R β v () (a := id) (by simp [R, model])).trans_eq
      (congrFun (fixed R β hβ) ())
    rw [score_eq_rulePayoff] at h
    simpa only [rulePayoff, guessing, payoff, FinDist.expect_pure, id_eq, ite_true,
      FinDist.expect_const] using h
  have hw : w () = (Fintype.card Θ : ℝ)⁻¹ + (β : ℝ) * w () := by
    obtain ⟨r, _, hr⟩ := attained N β w ()
    have h := (congrFun (fixed N β hβ) ()).symm.trans hr
    rw [score_eq_rulePayoff] at h
    simp only [rulePayoff, guessing, payoff, FinDist.expect_pure, affine,
      FinDist.expect_const] at h
    simpa [FinDist.expect_eq_sum, FinDist.uniform_pmf] using h
  change _ ≤ v () - w ()
  apply (div_le_iff₀ (sub_pos.mpr (show (β : ℝ) < 1 from hβ))).mpr
  linarith only [hv, hw]

end Guess

end MathEconLib.DynamicProgramming.SignalDecision

end
