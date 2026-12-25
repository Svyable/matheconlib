/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.BellmanScheduleChambers
import MathEconLibTest.ForMathlib.Order.PosetPolytopes

/-!
# Schedule chambers on the five-point poset of Hibi and Li

The adoption falsifier applied to the poset `a, b < c < g, h`: the schedules
that switch on at `a` and at `b` each keep the decision maker out, their
average does not, and the increment side stays convex. The API pins check
that the transport statements apply to any finite Markov decision problem
with one instrument per tier.
-/

namespace MathEconLibTest.DynamicProgramming.BellmanScheduleChambers

open NNReal MathEconLib.Order MathEconLib.DynamicProgramming
  MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
  MathEconLibTest.Order.PosetPolytopes

/-- The falsifier on the five-point poset: the schedule region is not convex. -/
example (β : ℝ≥0) (hβ : β < 1) :
    ¬ Convex ℝ (orderPolytope Bowtie ∩
      adoptionProblem.scheduleChamber (adoptionDirection Bowtie.c) stayOut β hβ) :=
  (adoption_scheduleChamber_not_convex Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c
    Bowtie.join β hβ).2.2.2.1

/-- The average of the two schedules makes adoption strictly better. -/
example (β : ℝ≥0) (hβ : β < 1) :
    (1 / 2 : ℝ) • upIndicator Bowtie.a + (1 / 2 : ℝ) • upIndicator Bowtie.b ∉
      adoptionProblem.scheduleChamber (adoptionDirection Bowtie.c) stayOut β hβ :=
  (adoption_scheduleChamber_not_convex Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c
    Bowtie.join β hβ).2.2.1

/-- The increment side stays convex. -/
example (β : ℝ≥0) (hβ : β < 1) :
    Convex ℝ (chainPolytope Bowtie ∩
      adoptionProblem.incrementChamber (adoptionDirection Bowtie.c) stayOut β hβ) :=
  (adoption_scheduleChamber_not_convex Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c
    Bowtie.join β hβ).2.2.2.2

/-- Exact transport for any problem with one instrument per tier. -/
example {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)
    (g : Bowtie → S → A → ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0)
    (hβ : β < 1) :
    Set.BijOn orderToChain (orderPolytope Bowtie ∩ D.scheduleChamber g π β hβ)
      (chainPolytope Bowtie ∩ D.incrementChamber g π β hβ) :=
  D.scheduleChamber_bijOn g hπ β hβ

/-- The schedule region is a finite union of linear pieces, one per chamber. -/
example {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)
    (g : Bowtie → S → A → ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0)
    (hβ : β < 1) :
    D.scheduleChamber g π β hβ = ⋃ σ : {σ : Bowtie → Option Bowtie // IsChamber σ},
      {θ | chamberTransfer σ.1 θ = orderToChain θ} ∩
        chamberLinearMap σ.1 ⁻¹' D.incrementChamber g π β hβ :=
  D.scheduleChamber_eq_iUnion g hπ β hβ

/-- When every principal ideal is a chain, the schedule region is convex. -/
example {T S A : Type*} [PartialOrder T] [Fintype T] [Fintype S]
    (D : FiniteMarkovDecisionProblem S A)
    (hchain : ∀ p : T, IsChain (· ≤ ·) (Set.Iic p))
    (g : T → S → A → ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0)
    (hβ : β < 1) :
    Convex ℝ (orderPolytope T ∩ D.scheduleChamber g π β hβ) :=
  D.convex_scheduleChamber_of_chain hchain g hπ β hβ

end MathEconLibTest.DynamicProgramming.BellmanScheduleChambers
