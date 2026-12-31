/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
import MathEconLib.Decision.LimitedMessagesPersuasion
import MathEconLib.Decision.LimitedMessagesThreeStates
import MathEconLib.Decision.OneBitLawSharp

/-!
# Limited messages regressions

Concrete instances of the exact shares, the statements that random messages do
not help and that enough messages lose nothing, and the one-bit law.  The axiom
checks at the end pin the dependency closure to the standard axioms.
-/

open MathEconLib.Decision

namespace MathEconLibTest.Decision.LimitedMessages

/-- One bit about four equally likely states guarantees a quarter of the gain, and no more. -/
example : IsGreatest {c : ℝ | ∀ (A : Type) [Fintype A] [Nonempty A] (u : Fin 4 → A → ℝ),
    c * (experimentValue (fun _ ↦ 1 / 4) (FiniteExperiment.full (Fin 4)) u -
        priorValue (fun _ ↦ 1 / 4) u) ≤
      messageValue (fun _ ↦ 1 / 4) (FiniteExperiment.full (Fin 4)) u 2 -
        priorValue (fun _ ↦ 1 / 4) u} (1 / 4) := by
  have h := isGreatest_share (Θ := Fin 4) (p := fun _ ↦ 1 / 4) (fun _ ↦ by norm_num)
    (k := 2) (by norm_num) (by simp)
  norm_num at h ⊢
  exact h

variable {Θ X A : Type*} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]

/-- One message is worth nothing beyond the prior. -/
example (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ) :
    messageValue p E u 1 = priorValue p u :=
  messageValue_one p E u

/-- As many messages as signals lose nothing. -/
example [Nonempty X] (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ) :
    messageValue p E u (Fintype.card X) = experimentValue p E u :=
  messageValue_card p E u

/-- With payoffs in `[0, 1]` and a binary state, a worthless bit means a worthless signal. -/
example (p : Bool → ℝ) (E : FiniteExperiment Bool X) (u : Bool → A → ℝ) (hp : ∀ θ, 0 ≤ p θ)
    (hp1 : ∑ θ, p θ = 1) (hu : ∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1)
    (h : messageValue p E u 2 - priorValue p u = 0) :
    experimentValue p E u - priorValue p u ≤ 0 := by
  simpa [h] using experimentValue_sub_le_oneBit E hp hp1 hu

#print axioms isGreatest_share
#print axioms isGreatest_share_of_nonneg
#print axioms exists_menu_eq_messageValue
#print axioms experimentValue_le_messageValue_of_isGarbling
#print axioms exists_three_states_attaining_share
#print axioms isGreatest_senderShare
#print axioms experimentValue_sub_le_oneBit
#print axioms experimentValue_sub_le_oneBit_of_quarter
#print axioms isLUB_oneBit

end MathEconLibTest.Decision.LimitedMessages
