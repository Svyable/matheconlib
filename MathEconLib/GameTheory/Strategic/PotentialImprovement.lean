/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Potential
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Finite improvement paths and potential error certificates

The native deviation path of an exact potential game cannot revisit a profile
if every deviator obtains a strictly positive payoff gain. Consequently every
finite prefix has at most the number of profiles minus one moves.

More generally, a potential need only upper-bound the unilateral payoff gain
up to an error `δ`. Every path whose gains strictly exceed `δ` still has
distinct vertices. A potential local maximum within an allowed deviation
menu, up to slack `ε`, bounds every allowed payoff gain by `ε + δ`.

The termination result concerns strictly improving paths, not arbitrary
best-response paths with ties or convergence in a continuous action space.
The restricted certificate excludes no deviation outside its stated menu.
This extends the native exact-potential API based on Monderer and Shapley,
*Potential Games*, Games and Economic Behavior 14 (1996), 124–143.
-/

@[expose] public section

namespace MathEconLib.GameTheory.StrategicGame

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

namespace DeviationPath

/-- Every move on the native deviation path gives its deviator payoff gain
strictly above a threshold. -/
def improvesAbove (G : StrategicGame ι A ℝ) (δ : ℝ) :
    (∀ i, A i) → DeviationPath A → Prop
  | _, [] => True
  | a, m :: γ =>
    δ < G.payoff m.1 (Function.update a m.1 m.2) - G.payoff m.1 a ∧
      improvesAbove G δ (Function.update a m.1 m.2) γ

/-- A path with `n` moves has `n+1` vertex occurrences. -/
theorem vertices_length (a : ∀ i, A i) (γ : DeviationPath A) :
    (vertices a γ).length = γ.length + 1 := by
  induction γ generalizing a with
  | nil => simp [vertices]
  | cons m γ ih => simp [vertices, ih]

variable {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ} {δ : ℝ}

/-- If gains are upper-bounded by the potential change plus `δ`, every
vertex of a path improving above `δ` has weakly larger potential than
the starting profile. -/
theorem potential_le_of_mem_vertices
    (hφ : ∀ a i s, G.payoff i (Function.update a i s) - G.payoff i a ≤
      φ (Function.update a i s) - φ a + δ)
    (a : ∀ i, A i) (γ : DeviationPath A) (hγ : improvesAbove G δ a γ)
    {b : ∀ i, A i} (hb : b ∈ vertices a γ) : φ a ≤ φ b := by
  induction γ generalizing a with
  | nil =>
    simp only [vertices, List.mem_singleton] at hb
    subst b
    exact le_rfl
  | cons m γ ih =>
    rcases hγ with ⟨hstep, hrest⟩
    simp only [vertices, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact le_rfl
    · have hlt : φ a < φ (Function.update a m.1 m.2) := by
        linarith [hφ a m.1 m.2]
      exact hlt.le.trans (ih _ hrest hb)

/-- The strict threshold is sufficient even if the potential is only
an approximate upper certificate for payoff gains. -/
theorem vertices_nodup_of_gain_bound
    (hφ : ∀ a i s, G.payoff i (Function.update a i s) - G.payoff i a ≤
      φ (Function.update a i s) - φ a + δ)
    (a : ∀ i, A i) (γ : DeviationPath A) (hγ : improvesAbove G δ a γ) :
    (vertices a γ).Nodup := by
  induction γ generalizing a with
  | nil => simp [vertices]
  | cons m γ ih =>
    rcases hγ with ⟨hstep, hrest⟩
    rw [vertices, List.nodup_cons]
    refine ⟨?_, ih _ hrest⟩
    intro hm
    have hl := potential_le_of_mem_vertices hφ (Function.update a m.1 m.2) γ hrest hm
    linarith [hφ a m.1 m.2]

/-- The number of moves is strictly below the total number of distinct
profiles. No chosen update schedule can evade this bound. -/
theorem length_lt_card_of_gain_bound [Fintype (∀ i, A i)]
    (hφ : ∀ a i s, G.payoff i (Function.update a i s) - G.payoff i a ≤
      φ (Function.update a i s) - φ a + δ)
    (a : ∀ i, A i) (γ : DeviationPath A) (hγ : improvesAbove G δ a γ) :
    γ.length < Fintype.card (∀ i, A i) := by
  have hc := (vertices_nodup_of_gain_bound hφ a γ hγ).length_le_card
  rw [vertices_length] at hc
  exact Nat.lt_of_succ_le hc

/-- The finite improvement property for exact potential games, at the
native path level. -/
theorem length_lt_card_of_exact [Fintype (∀ i, A i)]
    (hφ : G.IsExactPotential φ) (a : ∀ i, A i) (γ : DeviationPath A)
    (hγ : improvesAbove G 0 a γ) :
    γ.length < Fintype.card (∀ i, A i) := by
  apply length_lt_card_of_gain_bound (φ := φ) (δ := 0) _ a γ hγ
  intro b i s
  rw [hφ b i s, add_zero]

end DeviationPath

/-- An approximate potential maximizer on an allowed deviation menu gives
a restricted payoff-gain certificate. The potential error and local
optimization slack add without a player-count factor. -/
theorem restricted_gain_le_of_potential
    {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ} {δ ε : ℝ}
    (a : ∀ i, A i) (allowed : ∀ i, A i → Prop)
    (herror : ∀ i s, allowed i s →
      G.payoff i (Function.update a i s) - G.payoff i a ≤
        φ (Function.update a i s) - φ a + δ)
    (hlocal : ∀ i s, allowed i s → φ (Function.update a i s) ≤ φ a + ε) :
    ∀ i s, allowed i s → G.payoff i (Function.update a i s) ≤ G.payoff i a + (ε + δ) := by
  intro i s hs
  linarith [herror i s hs, hlocal i s hs]

/-- With an exact potential and every unilateral action allowed, local
potential optimality up to `ε` yields the same payoff tolerance. -/
theorem IsExactPotential.epsilon_deviation_le
    {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ} {ε : ℝ}
    (hφ : G.IsExactPotential φ) (a : ∀ i, A i)
    (hlocal : ∀ i s, φ (Function.update a i s) ≤ φ a + ε) :
    ∀ i s, G.payoff i (Function.update a i s) ≤ G.payoff i a + ε := by
  intro i s
  linarith [hφ a i s, hlocal i s]

end MathEconLib.GameTheory.StrategicGame
