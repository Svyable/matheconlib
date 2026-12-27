/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.MinimumRecruitment

/-!
# Targeted recovery and persistent network disruption

The descending process removes a failed firm when it is willing to operate
given the currently operational firms. Protected firms are committed to
operation. This is the exact complement of irreversible adoption, not a
model of arbitrary forward irreversible failure from a healthy initial state.

The critical-service criterion and cost recursion use only resistant groups
that intersect a prescribed target set. They extend universal recruitment
without a new graph or threshold carrier. See the cascade and cluster model
in Easley and Kleinberg (2010), §19.3, cited in ThresholdCascade.lean, and
the finite minimum recruitment model in MinimumRecruitment.lean.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.ThresholdCascade

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  (willing : Finset ι → Finset ι)

/-- Descending failed groups after simultaneous recovery rounds.
All unprotected firms start failed; already recovered firms stay operational. -/
def failedGroups (protection : Finset ι) : ℕ → Finset ι
  | 0 => protectionᶜ
  | n + 1 => failedGroups protection n \ willing (failedGroups protection n)ᶜ

/-- The failed group can only decrease in a recovery round. -/
theorem failedGroups_step_subset (protection : Finset ι) (n : ℕ) :
    failedGroups willing protection (n+1) ⊆ failedGroups willing protection n := by
  rw [failedGroups]
  exact sdiff_subset

/-- Exact round-by-round complement of the existing adoption process. -/
theorem failedGroups_eq_compl_users (protection : Finset ι) (n : ℕ) :
    failedGroups willing protection n = (users willing protection n)ᶜ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [failedGroups, users, ih, sdiff_eq_inter_compl]

/-- Failed firms remaining after the finite recovery schedule. -/
def persistentDisruption (protection : Finset ι) : Finset ι :=
  failedGroups willing protection (Fintype.card ι - protection.card)

/-- The final failed group is the complement of the existing adoption outcome. -/
theorem persistentDisruption_eq_compl_outcome (protection : Finset ι) :
    persistentDisruption willing protection = (outcome willing protection)ᶜ := by
  exact failedGroups_eq_compl_users willing protection _

/-- The final failed group is the greatest resistant group missed by protection. -/
theorem greatest_persistentDisruption (hm : Monotone willing) (protection : Finset ι) :
    IsGreatest {g : Finset ι | Disjoint protection g ∧ Resistant willing g}
      (persistentDisruption willing protection) := by
  rw [persistentDisruption_eq_compl_outcome]
  exact greatest_holdouts willing hm protection

/-- A critical set is safe exactly when no critical firm remains failed. -/
def criticalSafe (target protection : Finset ι) : Prop :=
  Disjoint target (persistentDisruption willing protection)

/-- Safety of the target is equivalent to full recovery of its members. -/
theorem criticalSafe_iff_subset (target protection : Finset ι) :
    criticalSafe willing target protection ↔ target ⊆ outcome willing protection := by
  rw [criticalSafe, persistentDisruption_eq_compl_outcome,
    ← subset_compl_iff_disjoint_right, compl_compl]

/-- A targeted intervention need hit only resistant groups meeting the target.
Non-disjointness entails that such a group is nonempty. -/
theorem criticalSafe_iff_hits (hm : Monotone willing) (target protection : Finset ι) :
    criticalSafe willing target protection ↔
      ∀ g : Finset ι, Resistant willing g → ¬ Disjoint target g → ¬ Disjoint protection g := by
  have best := greatest_persistentDisruption willing hm protection
  unfold criticalSafe
  constructor
  · intro hs g hr hg hp
    exact hg (hs.mono_right (best.2 ⟨hp, hr⟩))
  · intro h
    by_contra hs
    exact h _ best.1.2 hs best.1.1

/-- Boundary benefit test for the critical-service target, with the existing
break-even adoption rule. -/
theorem criticalSafe_threshold_iff {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [AddLeftMono R] (benefit : ι → ι → R) (cost : ι → R)
    (hb : ∀ i j, 0 ≤ benefit i j) (target protection : Finset ι) :
    criticalSafe (threshold benefit cost) target protection ↔
      ∀ g : Finset ι, ¬ Disjoint target g → Disjoint protection g →
        ∃ i ∈ g, cost i ≤ ∑ j ∈ gᶜ, benefit i j := by
  rw [criticalSafe_iff_hits _ (threshold_mono benefit cost hb)]
  constructor
  · intro h g hg hp
    by_contra hn
    exact h g ((resistant_threshold_iff benefit cost g).mpr
      fun i hi => lt_of_not_ge fun he => hn ⟨i, hi, he⟩) hg hp
  · intro h g hr hg hp
    obtain ⟨i, hi, he⟩ := h g hg hp
    exact (not_le.mpr ((resistant_threshold_iff benefit cost g).mp hr i hi)) he

section Minimum

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- Successful paid additions to the baseline protection for the critical set. -/
def targetPlans (target base : Finset ι) : Finset (Finset ι) :=
  baseᶜ.powerset.filter fun s => Disjoint target (persistentDisruption willing (base ∪ s))

/-- Existing protection is not billed twice. -/
theorem mem_targetPlans {target base s : Finset ι} :
    s ∈ targetPlans willing target base ↔
      Disjoint base s ∧ criticalSafe willing target (base ∪ s) := by
  rw [targetPlans, mem_filter, mem_powerset, subset_compl_iff_disjoint_left, criticalSafe]

/-- Protecting every remaining firm is feasible for every target. -/
theorem targetPlans_nonempty (target base : Finset ι) :
    (targetPlans willing target base).Nonempty := by
  refine ⟨baseᶜ, (mem_targetPlans willing).mpr ⟨disjoint_compl_right, ?_⟩⟩
  rw [union_compl, criticalSafe_iff_subset]
  have h : outcome willing univ = univ :=
    Subset.antisymm (subset_univ _) (seed_subset_users willing univ _)
  rw [h]
  exact subset_univ _

/-- Universal resilience uses precisely the original recruitment plans. -/
theorem targetPlans_univ (base : Finset ι) :
    targetPlans willing univ base = plans willing base := by
  ext s
  rw [mem_targetPlans, mem_plans, criticalSafe_iff_subset, univ_subset_iff]

/-- Exact minimum expenditure on additional protection, by finite enumeration. -/
def minimumTargetCost (target base : Finset ι) : R :=
  ((targetPlans willing target base).image fun s => ∑ i ∈ s, price i).min'
    ((targetPlans_nonempty willing target base).image _)

/-- Universal target recovers the original minimum recruitment cost. -/
theorem minimumTargetCost_univ (base : Finset ι) :
    minimumTargetCost willing price univ base = minimumCost willing price base := by
  simp [minimumTargetCost, minimumCost, targetPlans_univ]

/-- A successful plan attains the targeted minimum. -/
theorem minimumTargetCost_attained (target base : Finset ι) :
    ∃ s ∈ targetPlans willing target base, ∑ i ∈ s, price i =
      minimumTargetCost willing price target base :=
  mem_image.mp (min'_mem _ _)

/-- A feasible plan provides an upper bound on the targeted minimum. -/
theorem minimumTargetCost_le {target base s : Finset ι}
    (hs : s ∈ targetPlans willing target base) :
    minimumTargetCost willing price target base ≤ ∑ i ∈ s, price i :=
  min'_le _ _ (mem_image_of_mem _ hs)

/-- Exact targeted budget feasibility, including the attaining boundary. -/
theorem minimumTargetCost_le_iff (target base : Finset ι) (budget : R) :
    minimumTargetCost willing price target base ≤ budget ↔
      ∃ s, Disjoint base s ∧ criticalSafe willing target (base ∪ s) ∧
        ∑ i ∈ s, price i ≤ budget := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := minimumTargetCost_attained willing price target base
    obtain ⟨hd, hc⟩ := (mem_targetPlans willing).mp hs
    exact ⟨s, hd, hc, he.trans_le h⟩
  · rintro ⟨s, hd, hc, hb⟩
    exact (minimumTargetCost_le willing price ((mem_targetPlans willing).mpr ⟨hd, hc⟩)).trans hb

/-- Static hitting-set criterion for targeted plans. -/
theorem mem_targetPlans_iff_hits (hm : Monotone willing) (target base s : Finset ι) :
    s ∈ targetPlans willing target base ↔ Disjoint base s ∧
      ∀ g : Finset ι, Resistant willing g → ¬ Disjoint target g →
        Disjoint base g → ¬ Disjoint s g := by
  simp only [mem_targetPlans, criticalSafe_iff_hits willing hm, disjoint_union_left, not_and]

/-- The minimum price is attained in the static target-relevant hitting problem. -/
theorem minimumTargetCost_isLeast (hm : Monotone willing) (target base : Finset ι) :
    IsLeast {c : R | ∃ s : Finset ι, Disjoint base s ∧
      (∀ g : Finset ι, Resistant willing g → ¬ Disjoint target g →
        Disjoint base g → ¬ Disjoint s g) ∧
      ∑ i ∈ s, price i = c} (minimumTargetCost willing price target base) := by
  constructor
  · obtain ⟨s, hs, he⟩ := minimumTargetCost_attained willing price target base
    obtain ⟨hd, hh⟩ := (mem_targetPlans_iff_hits willing hm target base s).mp hs
    exact ⟨s, hd, hh, he⟩
  · rintro _ ⟨s, hd, hh, rfl⟩
    exact minimumTargetCost_le willing price
      ((mem_targetPlans_iff_hits willing hm target base s).mpr ⟨hd, hh⟩)

/-- Commit to one new protected firm, then optimize the remaining budget. -/
theorem minimumTargetCost_le_protect {target base : Finset ι} {i : ι} (hi : i ∉ base) :
    minimumTargetCost willing price target base ≤
      price i + minimumTargetCost willing price target (insert i base) := by
  obtain ⟨s, hs, he⟩ := minimumTargetCost_attained willing price target (insert i base)
  obtain ⟨hd, hc⟩ := (mem_targetPlans willing).mp hs
  obtain ⟨his, hds⟩ := disjoint_insert_left.mp hd
  rw [← he, ← sum_insert his]
  apply minimumTargetCost_le willing price
  rw [mem_targetPlans, disjoint_insert_right, union_insert, ← insert_union]
  exact ⟨⟨hi, hds⟩, hc⟩

variable [AddLeftMono R]

/-- Nonnegative prices give a zero-cost stopping rule when the target is safe.
Other noncritical firms may remain failed. -/
theorem minimumTargetCost_eq_zero (hp : ∀ i, 0 ≤ price i) {target base : Finset ι}
    (hc : criticalSafe willing target base) :
    minimumTargetCost willing price target base = 0 := by
  obtain ⟨s, _, he⟩ := minimumTargetCost_attained willing price target base
  refine le_antisymm ?_ (he ▸ sum_nonneg fun i _ => hp i)
  have h : ∅ ∈ targetPlans willing target base := by simp [mem_targetPlans, hc]
  simpa using minimumTargetCost_le willing price h

/-- Exact Bellman equation: any missed resistant group intersecting the target
supplies all necessary branches, each strictly enlarging baseline protection.
Nonnegative prices are not required for this identity. -/
theorem minimumTargetCost_eq_min_protect (hm : Monotone willing) {target base g : Finset ι}
    (hg : g.Nonempty) (hr : Resistant willing g) (ht : ¬ Disjoint target g)
    (hd : Disjoint base g) :
    minimumTargetCost willing price target base =
      (g.image fun i => price i + minimumTargetCost willing price target (insert i base)).min'
        (hg.image _) := by
  apply le_antisymm
  · apply le_min'
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact minimumTargetCost_le_protect willing price (disjoint_left.mp hd.symm hi)
  · obtain ⟨s, hs, he⟩ := minimumTargetCost_attained willing price target base
    obtain ⟨hds, hits⟩ := (mem_targetPlans_iff_hits willing hm target base s).mp hs
    obtain ⟨i, hi, hig⟩ := not_disjoint_iff.mp (hits g hr ht hd)
    have rest : s.erase i ∈ targetPlans willing target (insert i base) := by
      rw [mem_targetPlans, disjoint_insert_left, insert_union, ← union_insert, insert_erase hi]
      exact ⟨⟨notMem_erase _ _, hds.mono_right (erase_subset _ _)⟩,
        ((mem_targetPlans willing).mp hs).2⟩
    refine (min'_le _ _ (mem_image_of_mem _ hig)).trans ?_
    exact (add_le_add_right (minimumTargetCost_le willing price rest) (price i)).trans_eq
      (by rw [← sum_insert (notMem_erase i s), insert_erase hi, he])

/-- Actual critical failure supplies a branching group, not an external oracle. -/
theorem minimumTargetCost_of_failure (hm : Monotone willing) {target base : Finset ι}
    (hc : ¬ criticalSafe willing target base) :
    ∃ h : (persistentDisruption willing base).Nonempty,
      minimumTargetCost willing price target base =
        ((persistentDisruption willing base).image fun i =>
          price i + minimumTargetCost willing price target (insert i base)).min' (h.image _) := by
  obtain ⟨hd, hr⟩ := (greatest_persistentDisruption willing hm base).1
  unfold criticalSafe at hc
  obtain ⟨i, _, hi⟩ := not_disjoint_iff.mp hc
  exact ⟨⟨i, hi⟩, minimumTargetCost_eq_min_protect willing price hm ⟨i, hi⟩ hr hc hd⟩

end Minimum

end MathEconLib.ComparativeStatics.ThresholdCascade
