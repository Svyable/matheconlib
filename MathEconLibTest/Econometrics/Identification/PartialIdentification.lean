/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Sharp partial identification controls

In a two-arm encouragement design with response types (always-taker, complier,
defier, never-taker), the observed take-up rates `P(D=1|Z=0) = 1/4` and
`P(D=1|Z=1) = 1/2` pin the always-taker share but leave the defier share free in
`[0, 1/2]`. The identified set of the defier share is exactly that closed
interval, attained at both ends; the always-taker share collapses to the
singleton `{1/4}`, matching the point-identification criterion of
`LinearCompletion.lean`.
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability
open scoped BigOperators

private noncomputable def encObs : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![(LinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ),
    (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) +
      (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)]

private noncomputable def encY : Fin 2 → ℝ := ![1 / 4, 1 / 2]

private noncomputable def defierShare : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (2 : Fin 4)

private noncomputable def takerShare : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (0 : Fin 4)

private theorem enc_feasible {q : FinDist (Fin 4)} (hq : encObs q.pmf = encY) :
    q.pmf 0 = 1 / 4 ∧ q.pmf 1 = 1 / 4 := by
  have h0 := congrFun hq (0 : Fin 2)
  have h1 := congrFun hq (1 : Fin 2)
  simp only [encObs, encY, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.add_apply, LinearMap.proj_apply] at h0 h1
  exact ⟨h0, by linarith⟩

private noncomputable def loLaw : FinDist (Fin 4) :=
  ⟨![1 / 4, 1 / 4, 0, 1 / 2], by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]⟩

private noncomputable def hiLaw : FinDist (Fin 4) :=
  ⟨![1 / 4, 1 / 4, 1 / 2, 0], by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons],
    by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]⟩

private theorem loLaw_apply (i : Fin 4) : loLaw i = ![1 / 4, 1 / 4, 0, 1 / 2] i := rfl

private theorem hiLaw_apply (i : Fin 4) : hiLaw i = ![1 / 4, 1 / 4, 1 / 2, 0] i := rfl

private theorem loLaw_feasible : encObs loLaw.pmf = encY := by
  funext j
  fin_cases j <;> norm_num [encObs, encY, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.proj_apply, loLaw_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

private theorem hiLaw_feasible : encObs hiLaw.pmf = encY := by
  funext j
  fin_cases j <;> norm_num [encObs, encY, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.proj_apply, hiLaw_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

private theorem loLaw_defier : defierShare loLaw.pmf = 0 := by
  norm_num [defierShare, LinearMap.proj_apply, loLaw_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

private theorem hiLaw_defier : defierShare hiLaw.pmf = 1 / 2 := by
  norm_num [defierShare, LinearMap.proj_apply, hiLaw_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

/-- The identified set of the defier share is exactly `Icc 0 (1/2)`, with both
endpoints attained. -/
theorem enc_identifiedSet_defier :
    identifiedSet Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
      (fun q => defierShare q.pmf) encY = Set.Icc 0 (1 / 2) := by
  obtain ⟨a, b, pM, pP, hpM, hpP, hpMa, hpPb, hIcc⟩ :=
    identifiedSet_finDist_linear_eq_Icc encObs defierShare encY ⟨loLaw, loLaw_feasible⟩
  have ha : a = 0 := by
    apply le_antisymm
    · have hmem : (0 : ℝ) ∈ identifiedSet Set.univ
          (fun q : FinDist (Fin 4) => encObs q.pmf) (fun q => defierShare q.pmf) encY :=
        mem_identifiedSet.mpr ⟨loLaw, Set.mem_univ _, loLaw_feasible, loLaw_defier⟩
      rw [hIcc] at hmem
      exact (Set.mem_Icc.mp hmem).1
    · rw [← hpMa]
      simp only [defierShare, LinearMap.proj_apply]
      exact pM.nonneg 2
  have hb : b = 1 / 2 := by
    apply le_antisymm
    · rw [← hpPb]
      simp only [defierShare, LinearMap.proj_apply]
      have hsum := pP.sum_one
      rw [Fin.sum_univ_four] at hsum
      have h0 := (enc_feasible hpP).1
      have h1 := (enc_feasible hpP).2
      have h3 := pP.nonneg 3
      linarith
    · have hmem : (1 / 2 : ℝ) ∈ identifiedSet Set.univ
          (fun q : FinDist (Fin 4) => encObs q.pmf) (fun q => defierShare q.pmf) encY :=
        mem_identifiedSet.mpr ⟨hiLaw, Set.mem_univ _, hiLaw_feasible, hiLaw_defier⟩
      rw [hIcc] at hmem
      exact (Set.mem_Icc.mp hmem).2
  rwa [ha, hb] at hIcc

/-- The defier share is not point identified: its interval does not collapse. -/
example : ¬ IsPointIdentified Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
    (fun q => defierShare q.pmf) encY := by
  intro h
  have hab := (identifiedSet_finDist_linear_Icc_endpoints_eq_iff encObs defierShare
    encY enc_identifiedSet_defier).mpr h
  norm_num at hab

/-- The always-taker share is point identified, and the interval criterion agrees:
its identified interval collapses to `{1/4}`. -/
example : IsPointIdentified Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
    (fun q => takerShare q.pmf) encY := by
  obtain ⟨a, b, pM, pP, hpM, hpP, hpMa, hpPb, hIcc⟩ :=
    identifiedSet_finDist_linear_eq_Icc encObs takerShare encY ⟨loLaw, loLaw_feasible⟩
  have ha : a = 1 / 4 := by
    rw [← hpMa]
    simp only [takerShare, LinearMap.proj_apply]
    exact (enc_feasible hpM).1
  have hb : b = 1 / 4 := by
    rw [← hpPb]
    simp only [takerShare, LinearMap.proj_apply]
    exact (enc_feasible hpP).1
  exact (identifiedSet_finDist_linear_Icc_endpoints_eq_iff encObs takerShare encY
    hIcc).mp (ha.trans hb.symm)

-- Both headlines are pinned through the MathEconLib umbrella.
section PublicPins

variable {α Y : Type*} [Fintype α] [AddCommGroup Y] [Module ℝ Y]

example (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y)
    (hne : ∃ p : FinDist α, M p.pmf = y) :
    ∃ a b : ℝ, ∃ pMinus pPlus : FinDist α,
      M pMinus.pmf = y ∧ M pPlus.pmf = y ∧ L pMinus.pmf = a ∧ L pPlus.pmf = b ∧
        identifiedSet Set.univ (fun q : FinDist α => M q.pmf) (fun q => L q.pmf) y
          = Set.Icc a b :=
  identifiedSet_finDist_linear_eq_Icc M L y hne

example (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y) {a b : ℝ}
    (hIcc : identifiedSet Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y = Set.Icc a b) :
    a = b ↔ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y :=
  identifiedSet_finDist_linear_Icc_endpoints_eq_iff M L y hIcc

end PublicPins
