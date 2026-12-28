/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Matching.HousingMarket.StrictCoreUniqueness
public import Mathlib.Data.Finset.Max

/-!
# Coalition incentives of top trading cycles

With strict rankings, all weakly improving joint deviations leave the entire allocation
unchanged. In each original exit round, the earlier houses have already been allocated,
so no agent in the round can obtain a better house. Coalition members receiving no
worse house therefore receive exactly their original house. The round's reassignment
would weakly block the reported strict-core allocation if any other member of the
round received a different house.

The earliest-round comparison was proposed in review of MathEconLib #1590; the
strict-core induction follows the native uniqueness proof of Arthur Freitas Ramos,
David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz. Classical economics
references: Bird (1984), Takamiya (2001), DOI 10.1016/S0165-4896(00)00062-7,
and Sandholtz and Tai (2024), DOI 10.1016/j.econlet.2024.111938 (corrected group
incentive proofs). CSLib Frontier also formalizes group incentive results on a
different housing-market carrier.
-/

@[expose] public section

namespace MathEconLib.Matching.HousingMarket

universe u v

variable {I : Type u} {H : Type v} [Fintype I] {mkt mkt' : HousingMarket I H}

/-- The original early traders alone need to report truthfully for the comparison at i. -/
theorem earliest_le (hendow : mkt'.endow = mkt.endow) {i : I}
    (hpref : ∀ j, mkt.exitRound j < mkt.exitRound i → mkt'.pref j = mkt.pref j) :
    mkt.le i (mkt'.ttcAllocation i) (mkt.ttcAllocation i) := by
  rw [← mkt.not_lt_iff_le]
  intro hlt
  obtain ⟨t, ht⟩ := mkt.ttcAllocation.surjective (mkt'.ttcAllocation i)
  have hround : mkt.exitRound t < mkt.exitRound i := by
    rw [← mkt.exitRound_ttcOwner t]
    exact mkt.exitRound_lt_of_ttcAllocation_lt (by rwa [← mkt.ttcAllocation_apply, ht])
  have hsame := mkt'.isInStrictCore_ttcAllocation.eq_ttcAllocation_of_exitRound_lt
    hendow hpref hround
  exact hround.ne (congrArg _ (mkt'.ttcAllocation.injective (hsame.trans ht)))

/-- Some member of a nonempty coalition cannot strictly gain from its joint report. -/
theorem coalition_le (hendow : mkt'.endow = mkt.endow)
    {S : Finset I} (hne : S.Nonempty)
    (hout : ∀ j, j ∉ S → mkt'.pref j = mkt.pref j) :
    ∃ i ∈ S, mkt.le i (mkt'.ttcAllocation i) (mkt.ttcAllocation i) := by
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image mkt.exitRound hne
  exact ⟨i, hi, earliest_le hendow fun j hj ↦
    hout j fun hjS ↦ hj.not_ge (hmin j hjS)⟩

/-- If every deviating member weakly gains, any strict-core allocation of the reported
market must equal the original TTC allocation, even on outsiders. -/
theorem IsInStrictCore.eq_ttcAllocation_of_coalition_weakly_prefers {x : I ≃ H}
    (hx : mkt'.IsInStrictCore x) (hendow : mkt'.endow = mkt.endow)
    {S : Set I} (hout : ∀ j, j ∉ S → mkt'.pref j = mkt.pref j)
    (hweak : ∀ j ∈ S, mkt.le j (mkt.ttcAllocation j) (x j)) :
    x = mkt.ttcAllocation := by
  classical
  have eqRound : ∀ k : ℕ, ∀ i, mkt.exitRound i = k → x i = mkt.ttcAllocation i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have hle (j : I) (hj : mkt.exitRound j = k) :
          mkt.le j (x j) (mkt.ttcAllocation j) := by
        rw [← mkt.not_lt_iff_le]
        intro hlt
        obtain ⟨t, ht⟩ := mkt.ttcAllocation.surjective (x j)
        have hround : mkt.exitRound t < mkt.exitRound j := by
          rw [← mkt.exitRound_ttcOwner t]
          exact mkt.exitRound_lt_of_ttcAllocation_lt (by rwa [← mkt.ttcAllocation_apply, ht])
        have hxt : x t = x j := (ih _ (hj ▸ hround) t rfl).trans ht
        exact hround.ne (congrArg mkt.exitRound (x.injective hxt))
      have heq (j : I) (hj : mkt.exitRound j = k) (hS : j ∈ S) :
          x j = mkt.ttcAllocation j := by
        let := mkt.pref j
        exact le_antisymm (hle j hj) (hweak j hS)
      by_contra hne
      have hiS : i ∉ S := fun hS ↦ hne (heq i hi hS)
      refine hx {j | mkt.exitRound j = k} ⟨i, hi⟩ mkt.ttcAllocation ?_
        ⟨fun j hj ↦ ?_, i, hi, ?_⟩
      · rw [IsReassignment, hendow]
        exact mkt.isReassignment_ttcAllocation k
      · by_cases hS : j ∈ S
        · rw [heq j hj hS]
          let := mkt'.pref j
          exact le_rfl
        · rw [HousingMarket.le, hout j hS]
          exact hle j hj
      · rw [HousingMarket.lt, hout i hiS]
        let := mkt.pref i
        exact lt_of_le_of_ne (hle i hi) hne
  exact Equiv.ext fun i ↦ eqRound _ i rfl

/-- A harmless joint deviation cannot change anyone's TTC house. -/
theorem ttcAllocation_eq_of_coalition_weakly_prefers
    (hendow : mkt'.endow = mkt.endow) {S : Set I}
    (hout : ∀ j, j ∉ S → mkt'.pref j = mkt.pref j)
    (hweak : ∀ j ∈ S, mkt.le j (mkt.ttcAllocation j) (mkt'.ttcAllocation j)) :
    mkt'.ttcAllocation = mkt.ttcAllocation :=
  mkt'.isInStrictCore_ttcAllocation.eq_ttcAllocation_of_coalition_weakly_prefers
    hendow hout hweak

/-- Strong group strategy-proofness: a joint report cannot benefit every member weakly
and some member strictly. -/
theorem not_coalition_weakly_and_strictly_prefers
    (hendow : mkt'.endow = mkt.endow) {S : Set I}
    (hout : ∀ j, j ∉ S → mkt'.pref j = mkt.pref j) :
    ¬ ((∀ j ∈ S, mkt.le j (mkt.ttcAllocation j) (mkt'.ttcAllocation j)) ∧
      ∃ j ∈ S, mkt.lt j (mkt.ttcAllocation j) (mkt'.ttcAllocation j)) := by
  rintro ⟨hweak, j, _, hstrict⟩
  rw [ttcAllocation_eq_of_coalition_weakly_prefers hendow hout hweak] at hstrict
  let := mkt.pref j
  exact lt_irrefl _ hstrict

/-- Non-bossiness is the singleton restriction: if changing only one report leaves that
agent's house unchanged, the entire allocation is unchanged. -/
theorem ttcAllocation_eq_of_unilateral_eq
    (hendow : mkt'.endow = mkt.endow) {i : I}
    (hout : ∀ j, j ≠ i → mkt'.pref j = mkt.pref j)
    (hi : mkt'.ttcAllocation i = mkt.ttcAllocation i) :
    mkt'.ttcAllocation = mkt.ttcAllocation := by
  apply ttcAllocation_eq_of_coalition_weakly_prefers hendow (S := {i})
  · exact fun j hj ↦ hout j (fun h ↦ hj h)
  · intro j hj
    have hji : j = i := hj
    subst j
    rw [hi]
    let := mkt.pref i
    exact le_rfl

end MathEconLib.Matching.HousingMarket
