/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.BlackwellConverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Common garbling over a family of priors

A finite experiment comparison holding at each prior separately implies one
kernel on the union of supports for every experiment pair exactly when one
prior covers that union. The fixed-prior supported converse is Victor Xiao's
`decisionValue_le_iff_exists_garbling_on_support`, pinned donor fb9e53fa.

The obstruction uses one fewer report than active states, and two output
reports. Any proper subset of active states admits a garbling, but their
union does not. This concerns comparison for *every* experiment pair, not
whether an individual compatible pair can happen to have a common kernel.
-/

@[expose] public section
namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ : Type} [Fintype Θ] {ι : Type*}

/-- A state occurs with positive probability under at least one family member. -/
def familySupport (π : ι → FinDist Θ) (θ : Θ) : Prop :=
  ∃ i, 0 < (π i).pmf θ

/-- The family has a member whose support contains the union of all supports. -/
def HasCoveringPrior (π : ι → FinDist Θ) : Prop :=
  ∃ i, ∀ θ, familySupport π θ → 0 < (π i).pmf θ

variable (π : ι → FinDist Θ)

/-- The universal implication, with signed payoffs on the target alphabet
as in the native supported Blackwell converse. -/
def CommonGarblingProperty : Prop :=
  ∀ (Y Z : Type) [Fintype Y] [Fintype Z] [Nonempty Z],
    ∀ (P : Θ → FinDist Y) (Q : Θ → FinDist Z),
      (∀ i, ∀ u : Z → Θ → ℝ, decisionValue (π i) Q u ≤ decisionValue (π i) P u) →
      ∃ M : Y → FinDist Z, ∀ θ, familySupport π θ → (P θ).finMixture M = Q θ

/-- The sufficient direction is the existing supported converse at the covering prior. -/
theorem commonGarbling_of_coveringPrior {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Z]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (hc : HasCoveringPrior π)
    (h : ∀ i, ∀ u : Z → Θ → ℝ, decisionValue (π i) Q u ≤ decisionValue (π i) P u) :
    ∃ M : Y → FinDist Z, ∀ θ, familySupport π θ → (P θ).finMixture M = Q θ := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨M, hM⟩ := (decisionValue_le_iff_exists_garbling_on_support (π i) P Q).mp (h i)
  exact ⟨M, fun θ hθ => hM θ (hi θ hθ)⟩

section Obstruction

variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- All reports produce zero except the one marked report, which produces one. -/
noncomputable def markReport (marked : Y) (y : Y) : FinDist (Fin 2) :=
  if y = marked then FinDist.pure 1 else FinDist.pure 0

/-- Uniform mixing has positive mass at one, exactly the reciprocal label count. -/
theorem markReport_uniform_one (marked : Y) :
    ((FinDist.uniform (α := Y)).finMixture (markReport marked)).pmf 1 =
      (Fintype.card Y : ℝ)⁻¹ := by
  rw [FinDist.finMixture_pmf, Finset.sum_eq_single marked]
  · simp [markReport]
  · intro y _ hy
    simp [markReport, hy]
  · simp

/-- The uniform experiment sees exactly one marked report, independently of its name. -/
theorem markReport_uniform_eq (a b : Y) :
    (FinDist.uniform (α := Y)).finMixture (markReport a) =
      (FinDist.uniform (α := Y)).finMixture (markReport b) := by
  apply FinDist.ext
  intro z
  fin_cases z
  · change ((FinDist.uniform (α := Y)).finMixture (markReport a)).pmf 0 =
      ((FinDist.uniform (α := Y)).finMixture (markReport b)).pmf 0
    have ha := FinDist.sum_pmf_two ((FinDist.uniform (α := Y)).finMixture (markReport a))
    have hb := FinDist.sum_pmf_two ((FinDist.uniform (α := Y)).finMixture (markReport b))
    rw [markReport_uniform_one] at ha hb
    exact add_right_cancel (ha.trans hb.symm)
  · change ((FinDist.uniform (α := Y)).finMixture (markReport a)).pmf 1 =
      ((FinDist.uniform (α := Y)).finMixture (markReport b)).pmf 1
    rw [markReport_uniform_one, markReport_uniform_one]

end Obstruction

/-- Full characterization for a nonempty family. The necessity proof constructs
one explicit pair of experiments under the contrary hypothesis. -/
theorem commonGarblingProperty_iff_hasCoveringPrior [Nonempty ι] :
    CommonGarblingProperty π ↔ HasCoveringPrior π := by
  classical
  constructor
  · intro H
    apply Classical.byContradiction
    intro hcover
    have missing (i : ι) : ∃ θ, familySupport π θ ∧ ¬0 < (π i).pmf θ := by
      apply Classical.byContradiction
      intro hn
      apply hcover
      refine ⟨i, ?_⟩
      intro θ hθ
      apply Classical.byContradiction
      intro ht
      exact hn ⟨θ, hθ, ht⟩
    let i0 : ι := Classical.choice inferInstance
    obtain ⟨last, hLast⟩ := FinDist.exists_pmf_pos (π i0)
    obtain ⟨other, hOther, hMiss⟩ := missing i0
    have hOtherNe : other ≠ last := by
      intro he
      subst other
      exact hMiss hLast
    let Y := {θ : Θ // familySupport π θ ∧ θ ≠ last}
    let _ : Fintype Y := Fintype.ofFinite Y
    let y0 : Y := ⟨other, hOther, hOtherNe⟩
    let _ : Nonempty Y := ⟨y0⟩
    let P : Θ → FinDist Y := fun θ =>
      if h : familySupport π θ ∧ θ ≠ last then FinDist.pure ⟨θ, h⟩ else FinDist.uniform
    let Q : Θ → FinDist (Fin 2) := fun θ =>
      if θ = last then (FinDist.uniform (α := Y)).finMixture (markReport y0)
      else FinDist.pure 0
    have P_lower (y : Y) : P y.val = FinDist.pure y := by
      simp [P, y.property]
    have P_last : P last = FinDist.uniform := by simp [P]
    have Q_lower (θ : Θ) (h : θ ≠ last) : Q θ = FinDist.pure 0 := by simp [Q, h]
    have Q_last : Q last = (FinDist.uniform (α := Y)).finMixture (markReport y0) := by simp [Q]
    have hdom (i : ι) :
        ∀ u : Fin 2 → Θ → ℝ, decisionValue (π i) Q u ≤ decisionValue (π i) P u := by
      apply (decisionValue_le_iff_exists_garbling_on_support (π i) P Q).mpr
      obtain ⟨miss, hMissActive, hnot⟩ := missing i
      by_cases he : miss = last
      · refine ⟨fun _ =>FinDist.pure 0, ?_⟩
        intro θ hθ
        have hactive : familySupport π θ := ⟨i, hθ⟩
        have hne : θ ≠ last := by
          intro h
          rw [h, ←he] at hθ
          exact hnot hθ
        let y : Y := ⟨θ, hactive, hne⟩
        change (P y.val).finMixture (fun _ => FinDist.pure 0) = Q θ
        rw [P_lower y, FinDist.finMixture_pure_left, Q_lower θ hne]
      · let marked : Y := ⟨miss, hMissActive, he⟩
        refine ⟨markReport marked, ?_⟩
        intro θ hθ
        by_cases hθlast : θ = last
        · subst θ
          rw [P_last, Q_last]
          exact markReport_uniform_eq marked y0
        · let y : Y := ⟨θ, ⟨i, hθ⟩, hθlast⟩
          have hne : y ≠ marked := by
            intro h
            have hv : θ = miss := congrArg Subtype.val h
            exact hnot (hv ▸ hθ)
          change (P y.val).finMixture (markReport marked) = Q θ
          rw [P_lower y, FinDist.finMixture_pure_left, Q_lower θ hθlast]
          simp [markReport, hne]
    obtain ⟨M, hM⟩ := H Y (Fin 2) P Q hdom
    have hAll (y : Y) : M y = FinDist.pure 0 := by
      have h := hM y.val y.property.1
      rwa [P_lower y, FinDist.finMixture_pure_left, Q_lower y.val y.property.2] at h
    have h := hM last ⟨i0, hLast⟩
    rw [P_last, Q_last] at h
    have hz : ((FinDist.uniform (α := Y)).finMixture M).pmf 1 = 0 := by
      rw [FinDist.finMixture_pmf]
      simp only [hAll, FinDist.pure_pmf_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, Finset.sum_const_zero]
    have hh := congrArg (fun d : FinDist (Fin 2) => d.pmf 1) h
    rw [hz, markReport_uniform_one] at hh
    have hp : 0 < (Fintype.card Y : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    exact (ne_of_gt hp) hh.symm
  · intro hc Y Z _ _ _ P Q h
    exact commonGarbling_of_coveringPrior π P Q hc h

/-- A positive mixture of finitely many priors has exactly their union support. -/
theorem finMixture_familySupport_iff [Fintype ι] (w : FinDist ι)
    (hw : ∀ i, 0 < w.pmf i) (θ : Θ) :
    0 < (w.finMixture π).pmf θ ↔ familySupport π θ := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hz (i : ι) : (π i).pmf θ = 0 :=
      le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) ((π i).nonneg θ)
    rw [FinDist.finMixture_pmf] at h
    simp only [hz, mul_zero, Finset.sum_const_zero, lt_irrefl] at h
  · rintro ⟨i, hi⟩
    rw [FinDist.finMixture_pmf]
    exact (mul_pos (hw i) hi).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (w.nonneg j) ((π j).nonneg θ))
        (Finset.mem_univ i))

/-- A finite family including its uniform mixture admits universal common garbling. -/
theorem commonGarblingProperty_of_uniform_mixture [Fintype ι] [Nonempty ι]
    (h : ∃ i, π i = (FinDist.uniform (α := ι)).finMixture π) :
    CommonGarblingProperty π := by
  obtain ⟨i, hi⟩ := h
  apply (commonGarblingProperty_iff_hasCoveringPrior π).mpr
  refine ⟨i, fun θ hθ => ?_⟩
  rw [hi]
  apply (finMixture_familySupport_iff π _ (fun j => ?_ ) θ).mpr hθ
  rw [FinDist.uniform_pmf]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

end MathEconLib.Decision
