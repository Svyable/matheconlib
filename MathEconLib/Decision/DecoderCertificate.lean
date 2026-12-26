/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Deficiency
import Mathlib.Tactic.Linarith

/-!
# Verifying approximate decoder and prior certificates

A feasible decoder gives an upper bound and any normalized decision problem
gives a lower bound. Their difference controls how much probability an
approximately least-favorable prior can put on states with slack.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {Θ : Type*} [Fintype Θ]

/-- A quantitative form of support on maximizers. Any set whose outcomes
fall at least g below a ceiling b has mass times g at most the mean shortfall.
Multiplication avoids dividing by zero when the margin vanishes. -/
theorem mass_mul_gap_le_sub_expect (π : FinDist Θ) (f : Θ → ℝ) (s : Finset Θ)
    {b g : ℝ} (hb : ∀ t, f t ≤ b) (hs : ∀ t ∈ s, f t + g ≤ b) :
    (∑ t ∈ s, π.pmf t) * g ≤ b - π.expect f := by
  have he : b - π.expect f = ∑ t, π.pmf t * (b - f t) := by
    change b - π.expect f = π.expect (fun t ↦ b - f t)
    rw [FinDist.expect_sub, FinDist.expect_const]
  rw [he, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := s) fun t ↦
    mul_nonneg (π.nonneg t) (sub_nonneg.mpr (hb t)))
  exact Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_left (by linarith [hs t ht]) (π.nonneg t)

end MathEconLib.Probability.FinDist

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

/-- Any feasible decoder and any normalized economic witness bracket the
unknown optimum. No optimality assumption on either input is required. -/
theorem deficiency_bracket [Nonempty Θ] [Nonempty Y] (π : FinDist Θ)
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (K : Z → FinDist Y)
    (u : A → Θ → ℝ) (hu : u ∈ Set.Icc 0 1) {d : ℝ} (hd : ∀ t, rowError P Q K t ≤ d) :
    deficiency P Q ∈ Set.Icc (decisionValue π P u - decisionValue π Q u) d :=
  ⟨decisionValue_sub_le_deficiency π P Q u hu,
    (deficiency_le_iff_exists_decoder P Q d).mpr ⟨K, hd⟩⟩

/-- If the upper and lower certificates are close, the prior can put little
mass on states where the decoder beats the uniform budget by a large amount. -/
theorem decoder_slack_mass_le (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (K : Z → FinDist Y) (u : A → Θ → ℝ) (hu : u ∈ Set.Icc 0 1)
    (s : Finset Θ) {d g : ℝ} (hd : ∀ t, rowError P Q K t ≤ d)
    (hs : ∀ t ∈ s, rowError P Q K t + g ≤ d) :
    (∑ t ∈ s, π.pmf t) * g ≤ d - (decisionValue π P u - decisionValue π Q u) :=
  (π.mass_mul_gap_le_sub_expect (rowError P Q K) s hd hs).trans
    (sub_le_sub le_rfl (decisionValue_sub_le_reconstructionError π P Q K u hu))

/-- Complementary slackness across independently chosen optimal witnesses.
Every state charged by the prior binds for every optimal decoder. -/
theorem rowError_eq_of_matching_certificates (π : FinDist Θ)
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (K : Z → FinDist Y)
    (u : A → Θ → ℝ) (hu : u ∈ Set.Icc 0 1) {d : ℝ} (hd : ∀ t, rowError P Q K t ≤ d)
    (he : decisionValue π P u - decisionValue π Q u = d) {t : Θ} (ht : 0 < π.pmf t) :
    rowError P Q K t = d := by
  classical
  have h := decoder_slack_mass_le π P Q K u hu {t} (g := d - rowError P Q K t) hd
    (by intro i hi; simp only [Finset.mem_singleton] at hi; subst i; linarith)
  rw [Finset.sum_singleton, he, sub_self] at h
  exact le_antisymm (hd t) (sub_nonpos.mp (nonpos_of_mul_nonpos_right h ht))

end MathEconLib.Decision
