/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.MarkovFlow
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-!
# Growth of the minimum Markov alphabet

The free coordinates of a circulation with fixed mass are the entries outside
one distinguished row. An integral packing in these coordinates gives both
the dimension exponent and the limiting density of lattice points.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.MarkovFlow
open Finset Filter Topology Asymptotics

variable {S : Type} [Fintype S] [DecidableEq S] {s : S} {n m : ℕ}

def dim (S : Type) [Fintype S] := Fintype.card S * (Fintype.card S - 1)
abbrev Row (s : S) := {i : S // i ≠ s}
abbrev Digits (s : S) (m : ℕ) := Row s → S → Fin m

/-- Integer points in a dilation of the mass-one circulation polytope. -/
abbrev Grid (S : Type) [Fintype S] (n : ℕ) :=
  {M : Table S // mass M = n ∧ ∀ i, out M i = incoming M i}

omit [DecidableEq S] in
theorem cellBound (M : Grid S n) (i j : S) : M.val i j < n + 1 := by
  have r : out M.val i ≤ mass M.val :=
    Finset.single_le_sum (f := out M.val) (by intros; omega) (Finset.mem_univ i)
  have e : M.val i j ≤ out M.val i :=
    Finset.single_le_sum (f := M.val i) (by intros; omega) (Finset.mem_univ j)
  have := M.property.1
  omega

instance gridFinite (S : Type) [Fintype S] (n : ℕ) : Fintype (Grid S n) := by
  classical
  apply Fintype.ofInjective (fun M : Grid S n => fun i j : S =>
    (⟨M.val i j, cellBound M i j⟩ : Fin (n+1)))
  intro M N h
  apply Subtype.ext
  funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

def gridCount (S : Type) [Fintype S] (n : ℕ) := Fintype.card (Grid S n)

theorem sameTerm {f g : S → ℕ} (a : S) (h : ∑ i, f i = ∑ i, g i)
    (e : ∀ i, i ≠ a → f i = g i) : f a = g a := by
  have q : ∑ i ∈ univ.erase a, f i = ∑ i ∈ univ.erase a, g i :=
    sum_congr rfl fun i hi => e i (mem_erase.mp hi).1
  rw [← add_sum_erase _ f (mem_univ a), ← add_sum_erase _ g (mem_univ a), q] at h
  omega

theorem grid_ext (s : S) (M N : Grid S n)
    (h : ∀ i, i ≠ s → ∀ j, M.val i j = N.val i j) : M = N := by
  have rows : ∀ i, out M.val i = out N.val i := by
    have aux (i : S) (hi : i ≠ s) : out M.val i = out N.val i :=
      sum_congr rfl fun j _ => h i hi j
    intro i
    by_cases e : i = s
    · subst i
      exact sameTerm s (M.property.1.trans N.property.1.symm) aux
    · exact aux i e
  apply Subtype.ext
  funext i j
  by_cases e : i = s
  · subst i
    have eq : incoming M.val j = incoming N.val j := by
      rw [← M.property.2,← N.property.2,rows]
    exact sameTerm (f := fun u => M.val u j) (g := fun u => N.val u j)
      s eq (fun u hu => h u hu j)
  · exact h i e j

theorem digits_card (s : S) (m : ℕ) : Fintype.card (Digits s m) = m ^ dim S := by
  have h : Fintype.card (Row s) = Fintype.card S - 1 := by
    simp [Row, Fintype.card_subtype_compl (fun i => i = s)]
  simp only [Digits,Fintype.card_fun,Fintype.card_fin,h,← pow_mul,dim]

theorem gridUpper (s : S) (n : ℕ) : gridCount S n ≤ (n + 1) ^ dim S := by
  rw [← digits_card s]
  let f : Grid S n → Digits s (n+1) := fun M i j => ⟨M.val i.val j,cellBound M i.val j⟩
  apply Fintype.card_le_of_injective f
  intro M N e
  exact grid_ext s M N fun i hi j => congrArg Fin.val (congrFun (congrFun e ⟨i,hi⟩) j)

theorem closeUpper (s : S) (n : ℕ) :
    alphabet s n ≤ Fintype.card S * gridCount S (n+1) := by
  choose t ht using fun R : Report s n => R.property.2
  let close (R : Report s n) : Grid S (n+1) :=
    ⟨unitEdge (t R) s + R.val, by rw [mass_add,R.property.1,add_comm],by
      intro i
      rw [row_add,col_add]
      have e := (ht R).1 i
      omega⟩
  rw [alphabet_eq,gridCount,← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun R => (t R,close R))
  intro R Q h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have g : unitEdge (t R) s + R.val = unitEdge (t Q) s + Q.val := congrArg Subtype.val f
  rw [e] at g
  exact Subtype.ext (add_left_cancel g)
end MathEconLib.Examples.MarkovFlow
#check Fintype.card_subtype_compl
#check Fintype.card_subtype_neq
#check Finset.add_sum_erase
#check Finset.sum_erase_add
#check Fintype.card_fun
#check Nat.div_eq_of_lt_le
#check Asymptotics.isTheta_iff
#check Asymptotics.isTheta_iff_exists_const
#check Asymptotics.isTheta_iff_isBigO_isBigO
#check tendsto_natCast_atTop_atTop
#check tendsto_order
#check tendsto_natCast_div_add_atTop
#check tendsto_const_nhds
#check csSup_le
#check exists_lt_of_lt_csSup
#check tendsto_const_nhds.div_atTop
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check Nat.div_mul_le_self
#check Nat.lt_div_mul_add
#check Nat.div_add_mod
#check Fintype.ofInjective
#check Fintype.card_subtype
#check Fintype.card_subtype_eq
#check Asymptotics.IsBigO.of_bound
#check Asymptotics.IsTheta
#check Filter.Tendsto.isBigO
#check Asymptotics.isTheta_of_tendsto_nhds_ne_zero
#check Asymptotics.isTheta_of_tendsto_nhds_ne_zero'
#check tendsto_const_nhds
#check Filter.Tendsto.const_div_atTop
#check tendsto_natCast_div_add_atTop
