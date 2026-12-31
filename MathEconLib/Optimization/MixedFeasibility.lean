/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed finite linear feasibility alternative

This is the exact generic algebraic proof originally used privately by
Identification.MomentBands, at verified source
e2e71695931e8365b5738ec6b2761d7d722da5b8 (source blob
70632ccf3eaaa907c6fece0968efa11f942290b8), checked in the shared
independent replay run 52917682134. It is extracted once into the
native finite LP namespace; the historical moment-band receipt is unchanged.
No finance or probability carrier is needed.

The proof is the Farkas alternative with nonnegative slack columns for
arbitrary signed upper rows. It uses Alexis Akira Toda's algebraic Farkas
theorem (#881) and the mixed LP bill in #1361. There is no assumption of
a feasible primal, nonnegative row bounds, rank or strict feasibility.
A later maintainer-approved integration can make dependent clients consume
this leaf instead of keeping an internal proof. No originality claim.
-/

@[expose] public noncomputable section

open BigOperators Matrix

namespace MathEconLib.Optimization.FiniteLP

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

private def dotFunctional {K : Type*} [Fintype K] (a : K → ℝ) :
    Module.Dual ℝ (K → ℝ) where
  toFun := fun q => dotProduct a q
  map_add' := by
    intro v w
    simp [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Equality rows followed by upper rows. Nonnegative slacks affect
only their own upper row, thus forcing the corresponding price nonnegative. -/
private def slackMatrix [DecidableEq R] (A : Matrix R I ℝ) (S : Matrix J I ℝ) :
    Matrix (J ⊕ R) (I ⊕ R) ℝ :=
  fun r i => match r,i with
  | .inl j, .inl i => S j i
  | .inl _, .inr _ => 0
  | .inr r, .inl i => A r i
  | .inr r, .inr s => if r = s then 1 else 0

/-- Mixed feasibility alternative, proved via slack columns and the native
linear-functional Farkas theorem. Unlike strong LP duality this direction
does not take an initial feasible primal as a hypothesis. -/
theorem balanced_iff_nonneg_bill (A : Matrix R I ℝ) (u : R → ℝ)
    (S : Matrix J I ℝ) (b : J → ℝ) :
    (∃ x : I → ℝ, Balanced A u S b x) ↔
      ∀ (p : R → ℝ) (q : J → ℝ), Supports A S 0 p q →
        0 ≤ dotProduct u p + dotProduct b q := by
  classical
  constructor
  · rintro ⟨x,hx⟩ p q hp
    simpa [dotProduct] using weak_mixed hx hp
  · intro h
    let C := slackMatrix A S
    let t : J ⊕ R → ℝ := Sum.elim b u
    let a (i : I ⊕ R) : Module.Dual ℝ (J ⊕ R → ℝ) := dotFunctional (C.transpose i)
    let g : Module.Dual ℝ (J ⊕ R → ℝ) := dotFunctional t
    have hvalid (y : J ⊕ R → ℝ) (hy : ∀ i ∈ Finset.univ, 0 ≤ a i y) :
        0 ≤ g y := by
      let p : R → ℝ := fun r => y (.inr r)
      let q : J → ℝ := fun j => y (.inl j)
      have hp : ∀ r, 0 ≤ p r := by
        intro r
        have hr := hy (.inr r) (Finset.mem_univ _)
        simpa [a,C,slackMatrix,dotFunctional,dotProduct,Fintype.sum_sum_type,
          p,ite_mul] using hr
      have hs : Supports A S 0 p q := by
        refine ⟨hp, fun i => ?_⟩
        have hi := hy (.inl i) (Finset.mem_univ _)
        simpa [a,C,slackMatrix,dotFunctional,dotProduct,Fintype.sum_sum_type,
          p,q,Matrix.mulVec,add_comm] using hi
      simpa [g,t,dotFunctional,dotProduct,Fintype.sum_sum_type,p,q,add_comm]
        using h p q hs
    obtain ⟨x,hx,he⟩ := Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg
      Finset.univ a g hvalid
    have hrow : C.mulVec x = t := by
      funext j
      have ev (v : J ⊕ R → ℝ) : dotFunctional v (Pi.single j 1) = v j := by
        change dotProduct v (Pi.single j 1) = v j
        exact dotProduct_single_one v j
      have hj := LinearMap.congr_fun he (Pi.single j 1)
      simp only [g,a,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ev,
        Matrix.transpose_apply] at hj
      simpa [Matrix.mulVec,dotProduct,mul_comm] using hj.symm
    let w : I → ℝ := fun i => x (.inl i)
    refine ⟨w,⟨⟨fun i => hx (.inl i), ?_⟩, ?_⟩⟩
    · intro r
      have hr := congrFun hrow (.inr r)
      have hh : (A.mulVec w) r + x (.inr r) = u r := by
        simpa [C,t,w,slackMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,ite_mul]
          using hr
      linarith [hx (.inr r)]
    · intro j
      have hj := congrFun hrow (.inl j)
      simpa [C,t,w,slackMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type] using hj

/-- Infeasibility is witnessed by a strictly negative bill under a
zero-objective supporting price system. -/
theorem not_balanced_iff_negative_bill (A : Matrix R I ℝ) (u : R → ℝ)
    (S : Matrix J I ℝ) (b : J → ℝ) :
    (¬ ∃ x : I → ℝ, Balanced A u S b x) ↔
      ∃ (p : R → ℝ) (q : J → ℝ), Supports A S 0 p q ∧
        dotProduct u p + dotProduct b q < 0 := by
  rw [balanced_iff_nonneg_bill]
  push Not
  rfl

end MathEconLib.Optimization.FiniteLP
