/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.ReachableSufficiency

/-!
# Reachable sufficiency regressions

Lossless compression for every reward is exactly sufficiency on reachable cells when the menu has
two actions; the two-action hypothesis cannot be dropped.
-/

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal
open MathEconLib.DynamicProgramming.BeliefState

/-- The forward direction needs only horizon two and the uniform prior mass. -/
example {X A Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y] [DecidableEq A]
    (P : Model X A Y) (κ : A → Y → FinDist Z) {a a' : A} (ha : a ∈ P.menu)
    (ha' : a' ∈ P.menu) (hne : a' ≠ a)
    (hloss : ∀ (r : X → A → ℝ) (β : ℝ≥0),
      ((P.withReward r).compress κ).massValue β 2 (fun _ ↦ 1) =
        (P.withReward r).massValue β 2 (fun _ ↦ 1)) :
    ∃ ρ : Z → FinDist Y, ∀ x', P.Reachable a x' →
      FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) ρ = P.signal a x' :=
  P.reachableSufficient_of_lossless_two κ ha ha' hne hloss

/-- Sufficiency everywhere is in particular sufficiency on reachable cells. -/
example {X A Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y]
    (P : Model X A Y) (κ : A → Y → FinDist Z) (ρ : A → Z → FinDist Y)
    (hρ : ∀ a x', FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) (ρ a) =
      P.signal a x') (β : ℝ≥0) (n : ℕ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (P.compress κ).massValue β n m = P.massValue β n m :=
  P.compress_massValue_eq_of_reachable β κ (fun a _ ↦ ⟨ρ a, fun x' _ ↦ hρ a x'⟩) n m hm

/-- The earlier counterexample is reachable-sufficient: the only reachable state is `true`. -/
example (r : Bool → Bool → ℝ) (a : Bool) :
    ∃ ρ : Unit → FinDist Bool, ∀ x', (Unreachable.model r).Reachable a x' →
      FinDist.finMixture (FinDist.finMixture ((Unreachable.model r).signal a x')
        (Unreachable.blindKernel a)) ρ = (Unreachable.model r).signal a x' := by
  have hm : 1 < (Unreachable.model r).menu.card := by
    rw [show (Unreachable.model r).menu = Finset.univ from rfl]
    decide
  exact ((Unreachable.model r).lossless_iff_reachableSufficient Unreachable.blindKernel hm).1
    (fun r' β n m _ ↦ Unreachable.lossless r' β n m) a (Finset.mem_univ a)

#print axioms Model.compress_massValue_eq_of_reachable
#print axioms Model.reachableSufficient_of_lossless_two
#print axioms Model.lossless_iff_reachableSufficient
#print axioms OneAction.lossless_not_sufficient
