/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.PublicInformation
public import MathEconLib.Welfare.FloorSum

/-!
# Before-risk and after-risk welfare floors in public decisions

All agents use a fixed common cardinal welfare scale. A common randomized decision rule
induces joint realized state/action outcomes. Taking the worst individual expected utility
(ex ante) differs from taking the expectation of the realized worst utility (ex post).
Both criteria permit simulation of arbitrary stochastic garblings, but they can rank actions
in opposite orders. This is not an ordinal welfare or interpersonal scaling result.

For the information order, see Blackwell (1953), DOI 10.1214/aoms/1177729032.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Welfare.PublicInformation

open MathEconLib.Probability

variable {I Ω R A : Type*} [Fintype I] [Nonempty I]
  [Fintype Ω] [Fintype R] [Fintype A]

/-- The minimum of individual ex ante expected utilities under one common policy. -/
noncomputable def exAnteFloor (prior : FinDist Ω) (experiment : Ω → FinDist R)
    (u : I → Ω → A → ℝ) (policy : R → FinDist A) : ℝ :=
  floorScore (fun i p => kernelValue prior experiment u i p) policy

/-- Expected realized worst-individual utility under the same shared random action,
rather than the worst of the individual expectations. -/
noncomputable def exPostFloor (prior : FinDist Ω) (experiment : Ω → FinDist R)
    (u : I → Ω → A → ℝ) (policy : R → FinDist A) : ℝ :=
  kernelValue prior experiment (fun (_ : Unit) ω a => floorScore (fun i => u i ω) a)
    () policy

omit [Fintype Ω] [Fintype A] in
private theorem realizedFloor_le (u : I → Ω → A → ℝ) (i : I) (ω : Ω) (a : A) :
    floorScore (fun j => u j ω) a ≤ u i ω a :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The ex post welfare floor never exceeds the ex ante welfare floor. -/
theorem exPostFloor_le_exAnteFloor (prior : FinDist Ω) (experiment : Ω → FinDist R)
    (u : I → Ω → A → ℝ) (policy : R → FinDist A) :
    exPostFloor prior experiment u policy ≤ exAnteFloor prior experiment u policy := by
  unfold exAnteFloor floorScore
  apply Finset.le_inf'
  intro i _
  unfold exPostFloor kernelValue
  exact prior.expect_mono _ _ fun ω =>
    (FinDist.finMixture (experiment ω) policy).expect_mono _ _
      (realizedFloor_le u i ω)

/-- Equality holds exactly when one fixed group is worst off at all positive-probability
realized state/action pairs. Ties and zero-mass states/actions are allowed. -/
theorem exPostFloor_eq_exAnteFloor_iff
    (prior : FinDist Ω) (experiment : Ω → FinDist R)
    (u : I → Ω → A → ℝ) (policy : R → FinDist A) :
    exPostFloor prior experiment u policy = exAnteFloor prior experiment u policy ↔
    ∃ i, ∀ ω, 0 < prior.pmf ω → ∀ a,
      0 < (FinDist.finMixture (experiment ω) policy).pmf a →
      floorScore (fun j => u j ω) a = u i ω a := by
  classical
  let law : Ω → FinDist A := fun ω => FinDist.finMixture (experiment ω) policy
  let g (i : I) (ω : Ω) (a : A) := floorScore (fun j => u j ω) a - u i ω a
  let G (i : I) (ω : Ω) := (law ω).expect (g i ω)
  have hg (i : I) (ω : Ω) (a : A) : g i ω a ≤ 0 :=
    sub_nonpos.mpr (realizedFloor_le u i ω a)
  have hG (i : I) (ω : Ω) : G i ω ≤ 0 := by
    simpa only [FinDist.expect_const] using
      (law ω).expect_mono (g i ω) (fun _ => (0 : ℝ)) (hg i ω)
  have hgSum (i : I) : prior.expect (G i) =
      exPostFloor prior experiment u policy - kernelValue prior experiment u i policy := by
    unfold G g
    simp_rw [FinDist.expect_sub]
    rfl
  constructor
  · intro he
    obtain ⟨i, _hi, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : I => kernelValue prior experiment u i policy)
    have hmin : exAnteFloor prior experiment u policy =
        kernelValue prior experiment u i policy := hm
    have hz : prior.expect (G i) = 0 := by
      rw [hgSum, he, hmin, sub_self]
    refine ⟨i, fun ω hω a ha => ?_⟩
    have hωzero : G i ω = 0 := by
      have hh := FinDist.eq_expect_of_pmf_pos_of_forall_le_expect
        (d := prior) (f := G i) (fun v => by rw [hz]; exact hG i v) hω
      exact hh.trans hz
    have hazero : g i ω a = 0 := by
      have hh := FinDist.eq_expect_of_pmf_pos_of_forall_le_expect
        (d := law ω) (f := g i ω) (fun b => by
          change g i ω b ≤ G i ω
          rw [hωzero]
          exact hg i ω b) ha
      exact hh.trans hωzero
    exact sub_eq_zero.mp hazero
  · rintro ⟨i, hi⟩
    have hz : prior.expect (G i) = 0 := by
      unfold FinDist.expect
      apply Finset.sum_eq_zero
      intro ω _
      by_cases hω : prior.pmf ω = 0
      · rw [hω, zero_smul]
      · have hω' : 0 < prior.pmf ω := lt_of_le_of_ne (prior.nonneg ω) (Ne.symm hω)
        have hzero : G i ω = 0 := by
          unfold G FinDist.expect
          apply Finset.sum_eq_zero
          intro a _
          by_cases ha : (law ω).pmf a = 0
          · rw [ha, zero_smul]
          · have ha' : 0 < (law ω).pmf a := lt_of_le_of_ne ((law ω).nonneg a) (Ne.symm ha)
            have he := hi ω hω' a ha'
            simp [g, he]
        simp [hzero]
    rw [hgSum] at hz
    have he := sub_eq_zero.mp hz
    apply le_antisymm (exPostFloor_le_exAnteFloor prior experiment u policy)
    rw [he]
    exact Finset.inf'_le _ (Finset.mem_univ i)

variable {S : Type*} [Fintype S]

/-- Both welfare criteria are preserved by the same fine-report randomized simulation
of a coarse policy. No new state information is introduced by simulation. -/
theorem bothFloors_garbling (prior : FinDist Ω) (fine : Ω → FinDist R)
    (garble : R → FinDist S) (u : I → Ω → A → ℝ) (policy : S → FinDist A) :
    exAnteFloor prior fine u (fun r => FinDist.finMixture (garble r) policy) =
      exAnteFloor prior (fun ω => FinDist.finMixture (fine ω) garble) u policy ∧
    exPostFloor prior fine u (fun r => FinDist.finMixture (garble r) policy) =
      exPostFloor prior (fun ω => FinDist.finMixture (fine ω) garble) u policy := by
  constructor
  · unfold exAnteFloor floorScore
    congr 1
    funext i
    exact kernelValue_garbling prior fine garble u policy i
  · exact kernelValue_garbling prior fine garble _ policy ()

/-- Any simultaneously promised pair of lower bounds under a coarse signal remains
attainable under a finer signal. The feasible action support is preserved. -/
theorem bothFloors_guarantee_refines (prior : FinDist Ω) (fine : Ω → FinDist R)
    (garble : R → FinDist S) (u : I → Ω → A → ℝ) (F : Set A) (v w : ℝ)
    (h : ∃ policy : S → FinDist A,
      (∀ s a, a ∉ F → (policy s).pmf a = 0) ∧
      v ≤ exAnteFloor prior (fun ω => FinDist.finMixture (fine ω) garble) u policy ∧
      w ≤ exPostFloor prior (fun ω => FinDist.finMixture (fine ω) garble) u policy) :
    ∃ policy : R → FinDist A,
      (∀ r a, a ∉ F → (policy r).pmf a = 0) ∧
      v ≤ exAnteFloor prior fine u policy ∧ w ≤ exPostFloor prior fine u policy := by
  obtain ⟨policy, hf, hv, hw⟩ := h
  obtain ⟨ha, hb⟩ := bothFloors_garbling prior fine garble u policy
  exact ⟨fun r => FinDist.finMixture (garble r) policy,
    garbling_feasible garble policy F hf, ha.symm ▸ hv, hb.symm ▸ hw⟩

end MathEconLib.Welfare.PublicInformation
