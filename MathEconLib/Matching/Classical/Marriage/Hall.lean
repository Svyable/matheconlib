/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.DeferredAcceptance
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall certificates for acceptable and stable marriage coverage

Hall's condition on mutually acceptable edges characterizes an individually rational
matching covering every man. It need not characterize stable coverage. The classical
Gale–Shapley rejection history supplies the missing restriction: Hall's condition on
mutually acceptable unrejected edges at the terminal round is equivalent to a stable
matching covering every man. In particular, an unmatched man has an empty surviving
neighborhood at termination.

The construction uses the existing option-valued `PEquiv` and native simultaneous
proposal rounds. It does not equate ordinary graph feasibility with stability.

## References

* Philip Hall (1935), *On Representatives of Subsets*.
* David Gale and Lloyd S. Shapley (1962), *College Admissions and the Stability of Marriage*.
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket

open Function

variable {M W : Type*} (mkt : MarriageMarket M W)

/-- A mutually acceptable pair not forbidden by the edge set `R`. -/
def SurvivingAcceptable (R : Set (M × W)) (m : M) (w : W) : Prop :=
  mkt.AcceptableM m w ∧ mkt.AcceptableW w m ∧ (m, w) ∉ R

/-- An individually rational pair is mutually strictly acceptable, since a single
option is different from any actual partner in the strict linear preference orders. -/
theorem acceptable_of_ir_pair {μ : M ≃. W}
    (hμ : mkt.IndividuallyRational μ) {m : M} {w : W}
    (hpair : μ m = some w) : mkt.AcceptableM m w ∧ mkt.AcceptableW w m := by
  constructor
  · let := mkt.prefM m
    have h := hμ.1 m
    change none ≤ μ m at h
    rw [hpair] at h
    exact lt_of_le_of_ne h (by simp)
  · let := mkt.prefW w
    have h := hμ.2 w
    change none ≤ μ.symm w at h
    rw [(μ.eq_some_iff).2 hpair] at h
    exact lt_of_le_of_ne h (by simp)

variable [Fintype W]

/-- The finite neighborhood of a proposer subset among mutually acceptable surviving pairs. -/
noncomputable def hallNeighbors (R : Set (M × W)) (A : Finset M) : Finset W :=
  open scoped Classical in
  Finset.univ.filter fun w ↦ ∃ m ∈ A, mkt.SurvivingAcceptable R m w

@[simp] theorem mem_hallNeighbors (R : Set (M × W)) (A : Finset M) (w : W) :
    w ∈ mkt.hallNeighbors R A ↔ ∃ m ∈ A, mkt.SurvivingAcceptable R m w := by
  classical
  simp [hallNeighbors]

/-- Hall's condition for the mutually acceptable graph after forbidding the edges in `R`.
For the empty edge set this is ordinary acceptable matching feasibility. -/
def HallAfter (R : Set (M × W)) : Prop :=
  ∀ A : Finset M, A.card ≤ (mkt.hallNeighbors R A).card

/-- Hall's finite-neighborhood condition is exactly existence of an individually rational
matching covering the proposing side and avoiding the forbidden edges. Stability is not
assumed or concluded. -/
theorem hallAfter_iff_ir_cover (R : Set (M × W)) :
    mkt.HallAfter R ↔ ∃ μ : M ≃. W, mkt.IndividuallyRational μ ∧
      (∀ m, (μ m).isSome) ∧ (∀ p ∈ R, p ∉ mkt.graphOf μ) := by
  classical
  have hHall : mkt.HallAfter R ↔ ∃ f : M → W, Injective f ∧
      ∀ m, mkt.SurvivingAcceptable R m (f m) := by
    unfold HallAfter hallNeighbors
    exact Fintype.all_card_le_filter_rel_iff_exists_injective (mkt.SurvivingAcceptable R)
  rw [hHall]
  constructor
  · rintro ⟨f, hf, ha⟩
    let μ : M ≃. W := {
      toFun := fun m ↦ some (f m)
      invFun := partialInv f
      inv := fun m w ↦ by simpa only [Option.some.injEq] using hf.isPartialInv m w }
    refine ⟨μ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro m
      let := mkt.prefM m
      change none ≤ some (f m)
      exact le_of_lt (ha m).1
    · intro w
      let := mkt.prefW w
      change none ≤ μ.symm w
      cases h : μ.symm w with
      | none => exact le_rfl
      | some m =>
          have he := (μ.eq_some_iff).1 h
          change some (f m) = some w at he
          have he' : f m = w := Option.some.inj he
          subst w
          exact le_of_lt (ha m).2.1
    · intro m
      simp [μ]
    · rintro ⟨m, w⟩ hp hgraph
      have he := mkt.mem_graphOf.mp hgraph
      change some (f m) = some w at he
      have he' : f m = w := Option.some.inj he
      subst w
      exact (ha m).2.2 hp
  · rintro ⟨μ, hμ, hcover, hav⟩
    let f (m : M) : W := (μ m).get (hcover m)
    have he (m : M) : μ m = some (f m) := Option.eq_some_of_isSome (hcover m)
    refine ⟨f, ?_, ?_⟩
    · intro m m' h
      have h1 := (μ.eq_some_iff).2 (he m)
      have h2 := (μ.eq_some_iff).2 (he m')
      rw [h] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro m
      exact ⟨(mkt.acceptable_of_ir_pair hμ (he m)).1,
        (mkt.acceptable_of_ir_pair hμ (he m)).2,
        fun hp ↦ hav (m, f m) hp (mkt.mem_graphOf.mpr (he m))⟩

/-- Ordinary acceptable-neighborhood Hall feasibility, without any stability assertion. -/
theorem hall_initial_iff_ir_cover :
    mkt.HallAfter ∅ ↔ ∃ μ : M ≃. W, mkt.IndividuallyRational μ ∧
      ∀ m, (μ m).isSome := by
  simpa using mkt.hallAfter_iff_ir_cover (∅ : Set (M × W))

variable [Fintype M]

/-- A stable matching covering the proposing side passes the Hall test after every actual
round, because no stable pair is ever rejected. -/
theorem hallAfter_round_of_stable_cover (n : ℕ) {μ : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hc : ∀ m, (μ m).isSome) :
    mkt.HallAfter (mkt.gsRejected n) :=
  (mkt.hallAfter_iff_ir_cover _).2
    ⟨μ, hμ.1, hc, mkt.gs_rejected_not_mem_stable n hμ⟩

/-- A failed Hall test at any reached rejection round rules out every stable matching
covering the proposing side. -/
theorem no_stable_cover_of_hall_failure (n : ℕ) (h : ¬ mkt.HallAfter (mkt.gsRejected n)) :
    ¬ ∃ μ : M ≃. W, mkt.IsStableMatching μ ∧ ∀ m, (μ m).isSome := by
  rintro ⟨μ, hμ, hc⟩
  exact h (mkt.hallAfter_round_of_stable_cover n hμ hc)

/-- Hall's condition after the terminal rejection round is equivalent to proposers all
being matched by the actual man-proposing Gale–Shapley algorithm. -/
theorem hall_terminal_iff_galeShapley_cover :
    mkt.HallAfter (mkt.gsRejected mkt.galeShapleyRoundBound) ↔
      ∀ m, (mkt.galeShapley m).isSome := by
  constructor
  · intro h m
    obtain ⟨ν, hν, hc, hav⟩ := (mkt.hallAfter_iff_ir_cover _).mp h
    by_contra hm
    have hnone := Option.not_isSome_iff_eq_none.mp hm
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc m)
    have hacc := (mkt.acceptable_of_ir_pair hν hw).1
    have hle := mkt.gs_assignment_le_proposal hav m
    change mkt.leM m (ν m) (mkt.galeShapley m) at hle
    rw [hw, hnone] at hle
    let := mkt.prefM m
    exact (not_lt_of_ge hle) hacc
  · exact mkt.hallAfter_round_of_stable_cover _ mkt.stable_galeShapley

/-- The exact Hall obstruction to stable coverage lies in the terminal surviving graph,
not generally in the graph of initially acceptable edges. -/
theorem hall_terminal_iff_stable_cover :
    mkt.HallAfter (mkt.gsRejected mkt.galeShapleyRoundBound) ↔
      ∃ μ : M ≃. W, mkt.IsStableMatching μ ∧ ∀ m, (μ m).isSome := by
  constructor
  · intro h
    exact ⟨mkt.galeShapley, mkt.stable_galeShapley,
      mkt.hall_terminal_iff_galeShapley_cover.mp h⟩
  · rintro ⟨μ, hμ, hc⟩
    exact mkt.hallAfter_round_of_stable_cover _ hμ hc

/-- An unmatched proposer at the terminal round has an empty surviving acceptable
neighborhood; conversely, a matched proposer supplies a surviving acceptable neighbor.
Thus a singleton suffices as a terminal Hall obstruction. -/
theorem galeShapley_none_iff_empty_survivors (m : M) :
    mkt.galeShapley m = none ↔
      mkt.hallNeighbors (mkt.gsRejected mkt.galeShapleyRoundBound) {m} = ∅ := by
  classical
  constructor
  · intro hm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨m', hm', ha⟩ := (mkt.mem_hallNeighbors _ _ _).mp hw
    have hm' : m' = m := Finset.mem_singleton.mp hm'
    subst m'
    have hmem : (m, w) ∈ (mkt.gsRejected mkt.galeShapleyRoundBound)ᶜ := ha.2.2
    have hle := mkt.le_bestM_of_mem (mkt.some_mem_menuM.mpr hmem)
    change mkt.leM m (some w) (mkt.galeShapley m) at hle
    rw [hm] at hle
    let := mkt.prefM m
    exact (not_lt_of_ge hle) ha.1
  · intro h
    cases he : mkt.galeShapley m with
    | none => rfl
    | some w =>
        have ha := mkt.acceptable_of_ir_pair mkt.stable_galeShapley.1 he
        have hav : (m, w) ∉ mkt.gsRejected mkt.galeShapleyRoundBound :=
          fun hr ↦ mkt.gs_rejected_not_mem_stable _ mkt.stable_galeShapley
            (m, w) hr (mkt.mem_graphOf.mpr he)
        have hw : w ∈ mkt.hallNeighbors (mkt.gsRejected mkt.galeShapleyRoundBound) {m} :=
          (mkt.mem_hallNeighbors _ _ _).mpr ⟨m, Finset.mem_singleton_self _, ⟨ha.1, ha.2, hav⟩⟩
        rw [h] at hw
        exact False.elim (Finset.notMem_empty _ hw)

end MathEconLib.Matching.MarriageMarket
