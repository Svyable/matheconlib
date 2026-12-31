/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasibility of finite moment bands

A finite distribution over admissible latent types is restricted by exact
moments and interval-valued moments. One common probability law must satisfy
all the restrictions, including total mass one. The native finite LP API
represents the constraints; Toda's algebraic Farkas lemma gives the
alternative even when the admissible set is empty.

Hansen's method-of-moments framework motivates checking compatibility before
identification. This is an exact finite population-moment result, not an
asymptotic GMM, inference, or sampling theorem. It complements the
pre-feasible sharp target bounds in ResponseMomentBounds (#83), the
report-kernel equality feasibility in ReportMomentFeasibility (#17), and
Tetsuya Kaji's unrestricted-coefficient sensitivity sets in MEL #1747.
An empty moment set is distinct from a nonempty but underidentified model.

Prior mathematical mechanisms: Farkas' alternative, Alexis Akira Toda's
MEL #881, and the mixed LP API in #1361; no originality claim.
-/

@[expose] public noncomputable section

namespace MathEconLib.Identification.MomentBands

open MathEconLib.Probability
open MathEconLib.Optimization.FiniteLP
open BigOperators Matrix

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

/-- Append the total-mass row to the exact observed moments. -/
def momentRows (m : J → I → ℝ) : Matrix (Unit ⊕ J) I ℝ :=
  Sum.elim (fun _ _ => 1) m

def momentTargets (b : J → ℝ) : Unit ⊕ J → ℝ := Sum.elim (fun _ => 1) b

/-- Upper rows first, then negated lower rows. -/
def intervalRows (f : R → I → ℝ) : Matrix (R ⊕ R) I ℝ :=
  Sum.elim f fun r i => -f r i

def intervalTargets (l u : R → ℝ) : R ⊕ R → ℝ :=
  Sum.elim u fun r => -l r

/-- A single native probability law meets all population moments. -/
def Compatible (d : FinDist I) (m : J → I → ℝ) (b : J → ℝ)
    (f : R → I → ℝ) (l u : R → ℝ) : Prop :=
  (∀ j, d.expect (m j) = b j) ∧
    ∀ r, l r ≤ d.expect (f r) ∧ d.expect (f r) ≤ u r

omit [Fintype J] [Fintype R] in
private theorem dot_expect (d : FinDist I) (c : I → ℝ) :
    dotProduct c d.pmf = d.expect c := by
  simp only [FinDist.expect, dotProduct, smul_eq_mul, mul_comm]

omit [Fintype J] [Fintype R] in
private theorem expect_neg_row (d : FinDist I) (f : I → ℝ) :
    d.expect (fun i => -f i) = -d.expect f := by
  simp [FinDist.expect, Finset.sum_neg_distrib]

omit [Fintype J] [Fintype R] in
/-- Exact equivalence to the existing mixed LP model, including mass one. -/
theorem compatible_iff_balanced (d : FinDist I) (m : J → I → ℝ) (b : J → ℝ)
    (f : R → I → ℝ) (l u : R → ℝ) :
    Compatible d m b f l u ↔
      Balanced (intervalRows f) (intervalTargets l u)
        (momentRows m) (momentTargets b) d.pmf := by
  constructor
  · rintro ⟨he,hb⟩
    refine ⟨⟨d.nonneg, ?_⟩, ?_⟩
    · intro r
      rcases r with r | r
      · change dotProduct (f r) d.pmf ≤ u r
        rw [dot_expect]
        exact (hb r).2
      · change dotProduct (fun i => -f r i) d.pmf ≤ -l r
        rw [dot_expect, expect_neg_row]
        exact neg_le_neg (hb r).1
    · intro j
      rcases j with _ | j
      · simp [momentRows, momentTargets, Matrix.mulVec, dotProduct]
      · change dotProduct (m j) d.pmf = b j
        rw [dot_expect]
        exact he j
  · intro h
    refine ⟨?_, ?_⟩
    · intro j
      have hj := h.2 (.inr j)
      change dotProduct (m j) d.pmf = b j at hj
      simpa only [dot_expect] using hj
    · intro r
      have hlo := h.1.2 (.inr r)
      have hhi := h.1.2 (.inl r)
      change dotProduct (fun i => -f r i) d.pmf ≤ -l r at hlo
      change dotProduct (f r) d.pmf ≤ u r at hhi
      rw [dot_expect, expect_neg_row] at hlo
      rw [dot_expect] at hhi
      exact ⟨by linarith,hhi⟩

omit [Fintype J] [Fintype R] in
/-- Nonnegative variables in the normalized LP reconstruct a FinDist. -/
theorem exists_compatible_iff_balanced (m : J → I → ℝ) (b : J → ℝ)
    (f : R → I → ℝ) (l u : R → ℝ) :
    (∃ d : FinDist I, Compatible d m b f l u) ↔
      ∃ x : I → ℝ, Balanced (intervalRows f) (intervalTargets l u)
        (momentRows m) (momentTargets b) x := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d.pmf,(compatible_iff_balanced d m b f l u).mp hd⟩
  · rintro ⟨x,hx⟩
    have hn : ∑ i, x i = 1 := by
      simpa [momentRows, momentTargets, Matrix.mulVec, dotProduct] using hx.2 (.inl ())
    let d : FinDist I := ⟨x,hx.1.1,hn⟩
    exact ⟨d,(compatible_iff_balanced d m b f l u).mpr hx⟩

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
private theorem balanced_iff_nonneg_bill (A : Matrix R I ℝ) (u : R → ℝ)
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

/-- Exact finite moment feasibility. Every upper/lower price is nonnegative,
while the intercept and exact-moment prices are unrestricted. The price
system needs only nonnegative combined valuation of each latent type. -/
theorem exists_compatible_iff_prices (m : J → I → ℝ) (b : J → ℝ)
    (f : R → I → ℝ) (l u : R → ℝ) :
    (∃ d : FinDist I, Compatible d m b f l u) ↔
      ∀ (p : R ⊕ R → ℝ) (q : Unit ⊕ J → ℝ),
        Supports (intervalRows f) (momentRows m) 0 p q →
          0 ≤ dotProduct (intervalTargets l u) p + dotProduct (momentTargets b) q := by
  rw [exists_compatible_iff_balanced]
  exact balanced_iff_nonneg_bill _ _ _ _

/-- Incompatible moment data has an actual strictly negative price bill.
This includes redundant rows, boundary laws and inconsistent interval bounds. -/
theorem not_compatible_iff_separation (m : J → I → ℝ) (b : J → ℝ)
    (f : R → I → ℝ) (l u : R → ℝ) :
    (¬ ∃ d : FinDist I, Compatible d m b f l u) ↔
      ∃ (p : R ⊕ R → ℝ) (q : Unit ⊕ J → ℝ),
        Supports (intervalRows f) (momentRows m) 0 p q ∧
          dotProduct (intervalTargets l u) p + dotProduct (momentTargets b) q < 0 := by
  rw [exists_compatible_iff_prices]
  push Not
  rfl

end MathEconLib.Identification.MomentBands
