/-
Adapted from constantterm/gln (anonymous repository authors),
ForMathlib/Entropy/MethodOfTypes.lean at
9924a353b78b2920c20fdf585ae0e302d6206451
(blob 4d9ebc479579d3dd33b7319c66d4af397a4643e8).
Released under Apache 2.0 license as described in the file LICENSE.
Changes: isolate the finite combinatorial lemmas from the donor's entropy
framework, rename the namespace, and connect to MEL's finite decision API.
The MEL adaptation was prepared with OpenAI Codex.
-/
module

public import MathEconLib.Decision.BlackwellGarbling
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Choose
public import Mathlib.Logic.Equiv.Basic

/-!
# Histogram sufficient statistics for permutation-invariant finite experiments

Equal letter counts characterize the orbits of finite samples under index
permutation. Consequently, every permutation-invariant statistic has at most
`(n + 1)^|α|` possible values. For a finite experiment whose likelihood in
each state is invariant under permutations, all samples in a histogram class
have identical signal payoffs and share an optimal action. This is a finite
decision-rule compression result, not a general theorem asserting that
arbitrary dependent sampling is exchangeable or that arbitrary coarsening
preserves information.

The first three results adapt the pinned Apache-licensed
[method-of-types source](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Entropy/MethodOfTypes.lean).
-/

@[expose] public section

namespace MathEconLib.Decision.Histogram

open Finset
variable {α : Type*} {n : ℕ}

open Classical in
/-- Number of occurrences of an observation in a finite sample. -/
noncomputable def letterCount (w : Fin n → α) (a : α) : ℕ :=
  #{l | w l = a}

/-- Reordering observations does not change their counts. -/
theorem letterCount_comp_perm (w : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    letterCount (w ∘ σ) = letterCount w := by
  classical
  exact funext fun _ ↦ card_equiv σ (by simp)

/-- Observations with identical histogram differ by a permutation. -/
theorem exists_perm_of_letterCount_eq {w w₀ : Fin n → α}
    (eq : letterCount w = letterCount w₀) :
    ∃ σ : Equiv.Perm (Fin n), w = w₀ ∘ σ := by
  classical
  have e (a : α) : {l // w l = a} ≃ {l // w₀ l = a} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, letterCount] using congrFun eq a)
  exact ⟨Equiv.ofFiberEquiv e, funext fun l ↦ (Equiv.ofFiberEquiv_map e l).symm⟩

/-- The range of a permutation-invariant statistic grows only polynomially
in sample size for a fixed finite alphabet. -/
theorem card_image_le_of_comp_perm [Fintype α] {β : Type*} [DecidableEq β]
    {τ : (Fin n → α) → β}
    (hτ : ∀ w (σ : Equiv.Perm (Fin n)), τ (w ∘ σ) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) :=
    ⟨letterCount (w b) a, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_of_letterCount_eq
      (funext fun a ↦ congrArg Fin.val (congrFun same a))
    rw [Subtype.ext_iff, ← eq, ← eq, hσ, hτ]
  simpa using Fintype.card_le_of_injective count injective

variable {Θ A : Type*} [Fintype α] [Fintype Θ]

/-- In an exchangeable finite experiment, replacing a sample by another with
the same histogram leaves every signal payoff unchanged. -/
theorem signalPayoff_eq_of_letterCount_eq
    (E : FiniteExperiment Θ (Fin n → α)) (p : Θ → ℝ) (u : Θ → A → ℝ)
    (h : ∀ θ w (σ : Equiv.Perm (Fin n)), E.kernel θ (w ∘ σ) = E.kernel θ w)
    {w w₀ : Fin n → α} (heq : letterCount w = letterCount w₀) (a : A) :
    signalPayoff p E u w a = signalPayoff p E u w₀ a := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_letterCount_eq heq
  simp only [signalPayoff, h]

/-- The decision maker can use a common optimal action for every sample in
any fixed histogram class. In particular this choice is order-blind. -/
theorem exists_common_optimal_action [Finite A] [Nonempty A]
    (E : FiniteExperiment Θ (Fin n → α)) (p : Θ → ℝ) (u : Θ → A → ℝ)
    (h : ∀ θ w (σ : Equiv.Perm (Fin n)), E.kernel θ (w ∘ σ) = E.kernel θ w)
    (w : Fin n → α) :
    ∃ a : A, ∀ w₀, letterCount w₀ = letterCount w →
      ∀ b : A, signalPayoff p E u w₀ b ≤ signalPayoff p E u w₀ a := by
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a => signalPayoff p E u w a)
  refine ⟨a, fun w₀ heq b => ?_⟩
  rw [signalPayoff_eq_of_letterCount_eq E p u h heq b,
    signalPayoff_eq_of_letterCount_eq E p u h heq a]
  exact ha b

/-- Boundary check: a first-position statistic need not be a histogram
statistic. The two samples have equal counts but distinct first observations. -/
theorem first_observation_falsifier :
    ∃ w w₀ : Fin 2 → Bool, letterCount w = letterCount w₀ ∧ w 0 ≠ w₀ 0 := by
  let w : Fin 2 → Bool := fun i => decide (i = 0)
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨w, w ∘ σ, (letterCount_comp_perm w σ).symm, ?_⟩
  decide

end MathEconLib.Decision.Histogram

#print axioms MathEconLib.Decision.Histogram.letterCount_comp_perm
#print axioms MathEconLib.Decision.Histogram.exists_perm_of_letterCount_eq
#print axioms MathEconLib.Decision.Histogram.card_image_le_of_comp_perm
#print axioms MathEconLib.Decision.Histogram.signalPayoff_eq_of_letterCount_eq
#print axioms MathEconLib.Decision.Histogram.exists_common_optimal_action
#print axioms MathEconLib.Decision.Histogram.first_observation_falsifier
