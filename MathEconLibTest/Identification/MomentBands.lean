/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification.MomentBands
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Feasible underidentification and an infeasible moment band

Three latent types have scores 0, 1, 2. A mean of one and a bound on the
mass of type 2 admit both a point mass and a symmetric extreme-type
mixture. The mean is known, not the latent law or the target mass.

Requiring the same score's mean to be both one and at least two is
impossible. A nonnegative lower-row price of one and an unrestricted
exact-row price of one yield zero combined value at every type but a
strictly negative total certificate bill.
-/

@[expose] public noncomputable section
open MathEconLib.Probability MathEconLib.Optimization.FiniteLP
open MathEconLib.Identification.MomentBands Matrix BigOperators

namespace MathEconLibTest.MomentBands

def m (_ : Unit) (i : Fin 3) : ℝ := (i.val : ℝ)

def high (_ : Unit) (i : Fin 3) : ℝ := if i = 2 then 1 else 0

def middle : FinDist (Fin 3) :=
  ⟨![0,1,0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

def splitLaw : FinDist (Fin 3) :=
  ⟨![(1 : ℝ)/2,0,1/2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

/-- Two distinct attainable target values under exactly the same moments. -/
theorem underidentified :
    Compatible middle m (fun _ => 1) high (fun _ => 0) (fun _ => 1/2) ∧
    Compatible splitLaw m (fun _ => 1) high (fun _ => 0) (fun _ => 1/2) ∧
    middle.expect (high ()) = 0 ∧ splitLaw.expect (high ()) = 1/2 := by
  have hmid (i : Fin 3) : middle.pmf i = (![0,1,0] : Fin 3 → ℝ) i := rfl
  have hsplit (i : Fin 3) : splitLaw.pmf i = (![1/2,0,1/2] : Fin 3 → ℝ) i := rfl
  have h₁ : middle.expect (m ()) = 1 ∧ middle.expect (high ()) = 0 := by
    simp only [FinDist.expect,hmid,smul_eq_mul]
    norm_num [m,high,Fin.sum_univ_succ]
  have h₂ : splitLaw.expect (m ()) = 1 ∧ splitLaw.expect (high ()) = 1/2 := by
    simp only [FinDist.expect,hsplit,smul_eq_mul]
    norm_num [m,high,Fin.sum_univ_succ]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,h₁.2,h₂.2⟩
  · intro j
    cases j
    exact h₁.1
  · intro r
    cases r
    rw [h₁.2]
    norm_num
  · intro j
    cases j
    exact h₂.1
  · intro r
    cases r
    rw [h₂.2]
    norm_num

/-- Exact separating multiplier for the incompatible report. -/
theorem negative_bill :
    ∃ (p : Unit ⊕ Unit → ℝ) (q : Unit ⊕ Unit → ℝ),
      Supports (intervalRows m) (momentRows m) 0 p q ∧
      dotProduct (intervalTargets (fun _ => 2) (fun _ => 2)) p +
        dotProduct (momentTargets (fun _ => 1)) q = -1 := by
  let p : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let q : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  refine ⟨p,q,⟨?_,?_⟩,?_⟩
  · rintro (_ | _) <;> norm_num [p]
  · intro i
    change 0 ≤ (∑ r : Unit ⊕ Unit, intervalRows m r i * p r) +
      ∑ j : Unit ⊕ Unit, momentRows m j i * q j
    fin_cases i <;>
      norm_num [p,q,intervalRows,momentRows,m,Fintype.sum_sum_type]
  · norm_num [p,q,intervalTargets,momentTargets,dotProduct,Fintype.sum_sum_type]

/-- An actual failed-feasibility certificate, not absence of a chosen estimator. -/
theorem incompatible :
    ¬ ∃ d : FinDist (Fin 3), Compatible d m (fun _ => 1) m
      (fun _ => 2) (fun _ => 2) := by
  apply (not_compatible_iff_separation m (fun _ => 1) m
    (fun _ => 2) (fun _ => 2)).mpr
  obtain ⟨p,q,hp,hq⟩ := negative_bill
  exact ⟨p,q,hp,by rw [hq]; norm_num⟩

end MathEconLibTest.MomentBands
