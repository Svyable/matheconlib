/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.Bellman
import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Robust action certification for deterministic Bellman problems

D is the computed model and E a possible true model. On their common menus the
one-step objective error at v may have arbitrary level. Only its spread matters.
For equal rewards the error is the discounted change in successor value.
-/

open NNReal
namespace MathEconLib.DynamicProgramming.FiniteDecisionProblem

variable {S A : Type*} (D E : FiniteDecisionProblem S A)

/-- Transfer a nominal residual span using only errors on feasible pairs. -/
theorem residual_span_transfer (β : ℝ≥0) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε) :
    ∀ x y, (v x - E.bellman β v x) - (v y - E.bellman β v y) ≤ δ + ε := by
  intro x y
  obtain ⟨a, ha, hxa⟩ := D.exists_bellman_eq β v x
  obtain ⟨b, hb, hyb⟩ := E.exists_bellman_eq β v y
  have hb' : b ∈ D.feasible y := by rwa [hm y]
  have ha' : a ∈ E.feasible x := by rwa [← hm x]
  linarith only [hr x y, he x y a b ha hb', hxa, hyb,
    E.objective_le_bellman β v x ha', D.objective_le_bellman β v y hb']

variable [Fintype S]

/-- A nominal gap certifies a true optimal action before convergence.
The error budget covers both the local comparison and residual transfer.
A common successor in the true model permits exact cancellation. -/
theorem robust_action_of_gap (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ D.feasible s)
    (hg : ∀ b ∈ D.feasible s,
      (E.transition s a = E.transition s b ∧ E.reward s b ≤ E.reward s a) ∨
      ε + (β : ℝ) * ((δ + ε) / (1 - (β : ℝ))) ≤
        D.objective β v s a - D.objective β v s b) :
    E.valueFunction β hβ s = E.objective β (E.valueFunction β hβ) s a := by
  refine E.valueFunction_eq_objective_of_gap β hβ v
    (D.residual_span_transfer E β v hm hr he) s (a := a) (by rwa [← hm s]) ?_
  intro b hb
  rw [← hm s] at hb
  rcases hg b hb with h | h
  · exact Or.inl h
  · right
    linarith only [h, he s s a b ha hb]

#print axioms residual_span_transfer
#print axioms robust_action_of_gap

end MathEconLib.DynamicProgramming.FiniteDecisionProblem

namespace RobustBellman

open MathEconLib.Probability

variable {S A : Type*} [Fintype S]

/-- Expectations under two arbitrary rows differ by at most the span. -/
theorem row_span (P Q : FinDist S) (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) :
    (P.expect v - P.expect w) - (Q.expect v - Q.expect w) ≤ d := by
  let f := fun i ↦ v i - w i
  have hi (i : S) : f i ≤ d + Q.expect f := by
    have hh := Q.expect_mono (fun _ ↦ f i) (fun j ↦ d + f j)
      (fun j ↦ sub_le_iff_le_add.mp (h i j))
    rwa [Q.expect_const, Q.expect_const_add] at hh
  have hh := P.expect_mono f (fun _ ↦ d + Q.expect f) hi
  rw [P.expect_const] at hh
  rw [← P.expect_sub, ← Q.expect_sub]
  exact sub_le_iff_le_add.mpr hh

/-- The observed table q may use any approximate transition model. Its row maxima
are m. For every stochastic model whose one-step errors have spread at most ε,
certify the selected action at any Bellman solution w. No error bound on w is assumed. -/
theorem stochastic_action_of_gap (β : ℝ≥0) (hβ : β < 1)
    (F : S → Finset A) (P : S → A → FinDist S) (r q : S → A → ℝ)
    (v m w : S → ℝ) {δ ε : ℝ}
    (hm : ∀ i, (∃ a ∈ F i, m i = q i a) ∧ ∀ a ∈ F i, q i a ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (he : ∀ i j a b, a ∈ F i → b ∈ F j →
      (r j b + (β : ℝ) * (P j b).expect v - q j b) -
      (r i a + (β : ℝ) * (P i a).expect v - q i a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, (P s a = P s b ∧ r s b ≤ r s a) ∨
      ε + (β : ℝ) * ((δ + ε) / (1 - (β : ℝ))) ≤ q s a - q s b) :
    w s = r s a + (β : ℝ) * (P s a).expect w := by
  let e := fun p : S × S ↦ (v p.1 - w p.1) - (v p.2 - w p.2)
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ e
    ⟨(s, s), Finset.mem_univ _⟩
  have bound (p t : FinDist S) := mul_le_mul_of_nonneg_left
    (row_span p t v w (d := e (i, j)) (fun x y ↦ hmax (x, y) (Finset.mem_univ _)))
    β.coe_nonneg
  have hs : e (i, j) ≤ (δ + ε) / (1 - (β : ℝ)) := by
    obtain ⟨c, hc, hci⟩ := (hm i).1
    obtain ⟨d, hd, hdj⟩ := (hw j).1
    have h := bound (P i c) (P j d)
    apply (le_div_iff₀ (sub_pos.mpr (show (β : ℝ) < 1 from hβ))).2
    dsimp only [e] at h ⊢
    linarith only [h, hr i j, he i j c d hc hd, hci, hdj, (hw i).2 c hc, (hm j).2 d hd]
  refine le_antisymm ?_ ((hw s).2 a ha)
  obtain ⟨b, hb, hsb⟩ := (hw s).1
  rw [hsb]
  rcases hg b hb with ⟨hp, hreward⟩ | hgap
  · rw [hp]
    linarith only [hreward]
  · have h := (bound (P s a) (P s b)).trans (mul_le_mul_of_nonneg_left hs β.coe_nonneg)
    linarith only [h, hgap, he s s a b ha hb]

#print axioms row_span
#print axioms stochastic_action_of_gap

end RobustBellman
