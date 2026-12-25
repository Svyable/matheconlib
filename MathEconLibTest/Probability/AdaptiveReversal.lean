/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Adaptive policy reversal regressions

A two-period comparison whose second period depends on the first outcome, the independent
special case, and the zero-period boundary.
-/

open MathEconLib.Probability MathEconLib.Probability.FinDist

noncomputable section

-- Zero periods: the total gain is zero, so "not positive" is certain and the bound is `1`.
example : AdaptivePlay.probTotalLe (AdaptivePlay.done : AdaptivePlay (Fin 2) 0) 0 = 1 := by
  simp [AdaptivePlay.probTotalLe]

-- Two periods. The second period's law and gain are chosen after seeing the first outcome; only
-- the conditional mean floor `1/4` and the range `[-1, 1]` are assumed.
example (d₁ : FinDist (Fin 2)) (g₁ : Fin 2 → ℝ) (d₂ : Fin 2 → FinDist (Fin 2))
    (g₂ : Fin 2 → Fin 2 → ℝ) (h₁ : ∀ b, -1 ≤ g₁ b ∧ g₁ b ≤ 1)
    (h₂ : ∀ b c, -1 ≤ g₂ b c ∧ g₂ b c ≤ 1) (m₁ : 1 / 4 ≤ d₁.expect g₁)
    (m₂ : ∀ b, 1 / 4 ≤ (d₂ b).expect (g₂ b)) :
    AdaptivePlay.probTotalLe
        (AdaptivePlay.step d₁ g₁ fun b =>
          AdaptivePlay.step (d₂ b) (g₂ b) fun _ => AdaptivePlay.done) 0 ≤
      Real.exp (-2 * ((2 : ℕ) : ℝ) * (1 / 4) ^ 2 / (1 - -1) ^ 2) := by
  refine AdaptivePlay.adaptive_reversal_le _ ?_ (by norm_num) (by norm_num)
  simp only [AdaptivePlay.Floor]
  exact ⟨fun b _ => h₁ b, m₁, fun b => ⟨fun c _ => h₂ b c, m₂ b, fun _ => trivial⟩⟩

-- The independent case: ten repetitions of one law.
example (d : FinDist (Fin 2)) (X : Fin 2 → ℝ) (hX : ∀ a, -1 ≤ X a ∧ X a ≤ 1)
    (hμ : 0 ≤ d.expect X) :
    AdaptivePlay.probTotalLe (AdaptivePlay.ofIid d X 10) 0 ≤
      Real.exp (-2 * ((10 : ℕ) : ℝ) * (d.expect X) ^ 2 / (1 - -1) ^ 2) :=
  AdaptivePlay.iid_reversal_le d X (fun a _ => hX a) (by norm_num) hμ 10

#print axioms MathEconLib.Probability.FinDist.expect_exp_neg_mul_le
#print axioms MathEconLib.Probability.FinDist.AdaptivePlay.probTotalLe_le
#print axioms MathEconLib.Probability.FinDist.AdaptivePlay.expMoment_le
#print axioms MathEconLib.Probability.FinDist.AdaptivePlay.adaptive_reversal_le
#print axioms MathEconLib.Probability.FinDist.AdaptivePlay.iid_reversal_le
