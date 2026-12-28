/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

namespace ThresholdStability
variable {E I : Type*} [DecidableEq E]

/-- Locally charge the high-threshold rejections and retained common contracts
to the high-threshold incumbent contracts. -/
theorem localCharge (C : Finset E → Finset E) (P : E → Prop) [DecidablePred P]
    (X Y R : Finset E)
    (feasible : ∀ S, C S ⊆ S)
    (substChoice : ∀ {S T}, S ⊆ T → ∀ {e}, e ∈ S → e ∈ C T → e ∈ C S)
    (lad : ∀ {S T}, S ⊆ T → ((C S).filter P).card ≤ ((C T).filter P).card)
    (ir : C Y = Y) (rY : R ⊆ Y)
    (rej : ∀ e ∈ R, e ∉ C (insert e X)) :
    (((X ∩ Y) ∪ R).filter P).card ≤ (X.filter P).card := by
  have inc : (X ∩ Y) ∪ R ⊆ X ∪ R := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp he).1
    · exact Finset.mem_union_right _ he
  have hy : (X ∩ Y) ∪ R ⊆ Y := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_inter.mp he).2
    · exact rY he
  have hir : C ((X ∩ Y) ∪ R) = (X ∩ Y) ∪ R := by
    apply Finset.Subset.antisymm (feasible _)
    intro e he
    apply substChoice hy he
    simpa only [ir] using hy he
  have hx : C (X ∪ R) ⊆ X := by
    intro e he
    rcases Finset.mem_union.mp (feasible _ he) with h | h
    · exact h
    · exfalso
      apply rej e h
      apply substChoice (T := X ∪ R) _ (Finset.mem_insert_self _ _) he
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ ha
  rw [← hir]
  exact (lad inc).trans (Finset.card_le_card (Finset.filter_subset_filter _ hx))

/-- Charge each rejected outside contract once, but each common contract twice. -/
theorem aggregate [Fintype I] (x y z g u : ℕ) (X Z G : I → ℕ)
    (h : ∀ i, Z i + G i ≤ X i)
    (hx : ∑ i, X i = 2*x) (hz : ∑ i, Z i = 2*z)
    (hg : ∑ i, G i = g) (hy : y = z + g + u) :
    y + z ≤ 2*x + u := by
  have hh : (∑ i, (Z i + G i)) ≤ ∑ i, X i := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, hx, hz, hg] at hh
  omega

#print axioms localCharge
#print axioms aggregate
end ThresholdStability
