/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Matching.Contracts.ObservedContractRejections
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Least-cost blockers from nested menu observations

A blocker is an outside contract accepted when offered alone against the incumbent menu.
Scan outsiders in decreasing order of cost. Refuse an outsider if the observations still
admit the entire refusal set. The baseline occupies its own seats throughout the scan.

The proof uses the capacity presentation of laminar matroids (Tara Fife and James Oxley,
*Laminar matroids*, §1, https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf).
For a proposed refusal we displace a single cheaper refusal from the smallest tight menu.
Only menus sharing a tested outsider need to be comparable. The final rationalization
uses the finite choice theorem in `ObservedContractRejections`.
-/

@[expose] public section

namespace MathEconLib.Matching.ObservedContractRejections

open Finset

variable {α W : Type*}

/-- Menus sharing a tested outsider are nested. In particular, laminar menus qualify. -/
def NestedAt (M : Finset (Finset α)) (a : α) : Prop :=
  ∀ Y ∈ M, a ∈ Y → ∀ U ∈ M, a ∈ U → Y ⊆ U ∨ U ⊆ Y

section Scan

variable [DecidableEq α] {M : Finset (Finset α)} {k : ℕ} {S T : Finset α} {a : α}

/-- The set includes the incumbents as well as the refusals. -/
abbrev Fits (M : Finset (Finset α)) (k : ℕ) (S : Finset α) : Prop :=
  ∀ Y ∈ M, (Y ∩ S).card ≤ k

private theorem fits_mono (h : Fits M k T) (hst : S ⊆ T) : Fits M k S :=
  fun Y hy ↦ (card_le_card (inter_subset_inter_left hst)).trans (h Y hy)

/-- Exchange at a failed insertion. Every newly violated menu contains the smallest
violated menu, which has an occupant outside the protected prefix. -/
theorem exchange_refusal (hn : NestedAt M a) (ht : Fits M k T)
    (hst : S ⊆ T) (hs : Fits M k (insert a S))
    (hfail : ¬ Fits M k (insert a T)) :
    ∃ b ∈ T, b ∉ S ∧ Fits M k (insert a (T.erase b)) := by
  have ha : a ∉ T := fun h ↦ hfail (by rwa [insert_eq_of_mem h])
  let bad := M.filter fun Y ↦ k < (Y ∩ insert a T).card
  have hbad : bad.Nonempty := by
    by_contra h
    exact hfail fun Y hy ↦ le_of_not_gt fun hgt ↦ h ⟨Y, mem_filter.mpr ⟨hy, hgt⟩⟩
  have hit : ∀ Y ∈ bad, a ∈ Y := by
    intro Y hy
    obtain ⟨hY, hgt⟩ := mem_filter.mp hy
    by_contra h
    rw [inter_insert_of_notMem h] at hgt
    exact (ht Y hY).not_gt hgt
  obtain ⟨Y, hy, hmin⟩ := exists_min_image bad card hbad
  obtain ⟨hY, hgt⟩ := mem_filter.mp hy
  have hay := hit Y hy
  rw [inter_insert_of_mem hay, card_insert_of_notMem
    (fun h ↦ ha (mem_inter.mp h).2)] at hgt
  have hsmall := hs Y hY
  rw [inter_insert_of_mem hay, card_insert_of_notMem
    (fun h ↦ ha (hst (mem_inter.mp h).2))] at hsmall
  obtain ⟨b, hb, hbs⟩ := exists_mem_notMem_of_card_lt_card
    (show (Y ∩ S).card < (Y ∩ T).card by omega)
  obtain ⟨hby, hbt⟩ := mem_inter.mp hb
  refine ⟨b, hbt, fun h ↦ hbs (mem_inter.mpr ⟨hby, h⟩), ?_⟩
  intro U hu
  by_cases h : k < (U ∩ insert a T).card
  · have hub : U ∈ bad := mem_filter.mpr ⟨hu, h⟩
    have hau := hit U hub
    have hsub : Y ⊆ U := by
      rcases hn Y hY hay U hu hau with hle | hle
      · exact hle
      · exact (eq_of_subset_of_card_le hle (hmin U hub)).symm.subset
    have hbU : b ∈ U ∩ T := mem_inter.mpr ⟨hsub hby, hbt⟩
    rw [inter_insert_of_mem hau, inter_erase]
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem hbU]
    have := ht U hu
    have := card_pos.mpr ⟨b, hbU⟩
    omega
  · exact (card_le_card (inter_subset_inter_left
      (insert_subset_insert a (erase_subset b T)))).trans (le_of_not_gt h)

/-- Try each refusal in the supplied order, preserving every observed capacity. -/
def refusalScan (M : Finset (Finset α)) (k : ℕ) : List α → Finset α → Finset α
  | [], S => S
  | a :: l, S =>
    refusalScan M k l (if Fits M k (insert a S) then insert a S else S)

theorem refusalScan_spec (l : List α) (hs : Fits M k S) :
    S ⊆ refusalScan M k l S ∧ refusalScan M k l S ⊆ S ∪ l.toFinset ∧
    Fits M k (refusalScan M k l S) := by
  induction l generalizing S with
  | nil => exact ⟨Subset.rfl, subset_union_left, hs⟩
  | cons a l ih =>
    rw [refusalScan, List.toFinset_cons]
    split
    next h =>
      obtain ⟨h₁, h₂, h₃⟩ := ih h
      exact ⟨(subset_insert _ _).trans h₁, h₂.trans (by grind), h₃⟩
    next =>
      obtain ⟨h₁, h₂, h₃⟩ := ih hs
      exact ⟨h₁, h₂.trans (by grind), h₃⟩

end Scan

section Weighted

variable [LinearOrder W] {M : Finset (Finset α)} {k : ℕ}
  {S T : Finset α}

/-- Most expensive first. Equal costs may be processed in either order. -/
def byCost (w : α → W) (l : List α) : List α :=
  l.mergeSort (fun a b ↦ decide (w b ≤ w a))

theorem byCost_pairwise (w : α → W) (l : List α) :
    (byCost w l).Pairwise (fun a b ↦ w b ≤ w a) := by
  unfold byCost
  refine List.Pairwise.imp (fun {_ _} h ↦ of_decide_eq_true h)
    (List.pairwise_mergeSort ?_ ?_ l)
  · intro a b c hab hbc
    exact decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _

variable [DecidableEq α]

theorem byCost_toFinset (w : α → W) (l : List α) : (byCost w l).toFinset = l.toFinset := by
  ext
  simp [byCost]

/-- The inferred blockers are precisely the outsiders left after scanning refusals. -/
def greedyBlockers (M : Finset (Finset α)) (X : Finset α) (w : α → W) (l : List α) :
    Finset α :=
  l.toFinset \ refusalScan M X.card (byCost w l) X

variable [AddCommMonoid W] [IsOrderedCancelAddMonoid W]

/-- An arbitrary feasible completion of the prefix saves at most as much as the scan. -/
theorem refusalScan_optimal (w : α → W) (l : List α)
    (hn : ∀ a ∈ l, NestedAt M a) (hw : ∀ a ∈ l, 0 ≤ w a)
    (ho : l.Pairwise (fun a b ↦ w b ≤ w a))
    (ht : Fits M k T) (hst : S ⊆ T) (hl : T ⊆ S ∪ l.toFinset) :
    ∑ a ∈ T, w a ≤ ∑ a ∈ refusalScan M k l S, w a := by
  induction l generalizing S T with
  | nil =>
    rw [List.toFinset_nil, union_empty] at hl
    rw [refusalScan, Subset.antisymm hst hl]
  | cons a l ih =>
    rw [List.toFinset_cons] at hl
    obtain ⟨hwa, ho'⟩ := List.pairwise_cons.mp ho
    have hn' : ∀ b ∈ l, NestedAt M b := fun b hb ↦ hn b (List.mem_cons_of_mem _ hb)
    have hw' : ∀ b ∈ l, 0 ≤ w b := fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)
    rw [refusalScan]
    split
    next hs =>
      by_cases hfit : Fits M k (insert a T)
      · refine le_trans ?_ (ih hn' hw' ho' hfit (insert_subset_insert a hst) (by grind))
        exact sum_le_sum_of_subset_of_nonneg (subset_insert a T)
          (by intro b hb hb'; rw [(mem_insert.mp hb).resolve_right hb']; exact hw a (by simp))
      obtain ⟨b, hb, hbs, hnew⟩ := exchange_refusal (hn a (by simp)) ht hst hs hfit
      have ha : a ∉ T := fun h ↦ hfit (by rwa [insert_eq_of_mem h])
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      have hbl : b ∈ l := List.mem_toFinset.mp
        ((mem_insert.mp ((mem_union.mp (hl hb)).resolve_left hbs)).resolve_left hba)
      refine le_trans ?_ (ih hn' hw' ho' hnew (insert_subset_insert a (by grind)) (by grind))
      rw [sum_insert (fun h ↦ ha (mem_erase.mp h).2), add_comm, ← sum_erase_add T w hb]
      exact add_le_add_right (hwa b hbl) _
    next hs =>
      have ha : a ∉ T := fun h ↦ hs (fits_mono ht (insert_subset h hst))
      exact ih hn' hw' ho' ht hst (by grind)

end Weighted

section Observations

variable [LinearOrder α] {M : Finset (Finset α)} {X V Z : Finset α}

/-- A choice rule rationalizes all the fixed menus and accepts exactly the tested
blockers against the baseline. Behavior on untested outsiders is unrestricted. -/
def FeasibleBlockers (M : Finset (Finset α)) (X V Z : Finset α) : Prop :=
  Z ⊆ V ∧ ∃ C : Finset α → Finset α,
    IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
    C X = X ∧ (∀ Y ∈ M, C Y = Y) ∧ ∀ a ∈ V, a ∈ C (insert a X) ↔ a ∈ Z

/-- Untested alternatives cause no extra constraint in the finite choice model. -/
theorem feasibleBlockers_iff (hbefore : ∀ x ∈ X, ∀ a ∈ V, x < a) :
    FeasibleBlockers M X V Z ↔ Z ⊆ V ∧ Fits M X.card (X ∪ (V \ Z)) := by
  constructor
  · rintro ⟨hz, C, hc, hsub, hlad, _, hx, hy, ha⟩
    refine ⟨hz, fun Y hY ↦ observed_capacity C hc hsub hlad hx (hy Y hY) ?_⟩
    intro a h hacc
    obtain ⟨hv, hn⟩ := mem_sdiff.mp h
    exact hn ((ha a hv).mp hacc)
  · rintro ⟨hz, hfit⟩
    obtain ⟨C, hc, hsub, hlad, hirc, hx, hy, ha⟩ :=
      (rationalizable_refusals_iff X (V \ Z) (M : Set (Finset α))
        (fun x h a hv ↦ hbefore x h a (mem_sdiff.mp hv).1)).mpr hfit
    refine ⟨hz, C, hc, hsub, hlad, hirc, hx, hy, ?_⟩
    intro a hv
    have hn : a ∉ X := fun h ↦ (lt_irrefl a) (hbefore a h a hv)
    simpa only [mem_sdiff, hv, true_and, not_not] using not_congr (ha a hn)

variable [LinearOrder W]

/-- Rationalizability of the output needs no nesting or sign restriction. -/
theorem greedyBlockers_feasible (M : Finset (Finset α)) (X : Finset α)
    (w : α → W) (l : List α) (hbefore : ∀ x ∈ X, ∀ a ∈ l.toFinset, x < a) :
    FeasibleBlockers M X l.toFinset (greedyBlockers M X w l) := by
  have hx : Fits M X.card X := fun _ _ ↦ card_le_card inter_subset_right
  obtain ⟨h₁, _, h₃⟩ := refusalScan_spec (byCost w l) hx
  refine (feasibleBlockers_iff hbefore).mpr ⟨sdiff_subset, fits_mono h₃ ?_⟩
  unfold greedyBlockers
  grind

/-- The least total blocker cost among all rules satisfying the choice axioms.
Only tested costs need to be nonnegative. Repeated tests and ties are allowed. -/
theorem greedyBlockers_min_cost [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    (w : α → W) (l : List α) (hbefore : ∀ x ∈ X, ∀ a ∈ l.toFinset, x < a)
    (hn : ∀ a ∈ l, NestedAt M a) (hw : ∀ a ∈ l, 0 ≤ w a)
    (hz : FeasibleBlockers M X l.toFinset Z) :
    ∑ a ∈ greedyBlockers M X w l, w a ≤ ∑ a ∈ Z, w a := by
  obtain ⟨hz, ht⟩ := (feasibleBlockers_iff hbefore).mp hz
  have hx : Fits M X.card X := fun _ _ ↦ card_le_card inter_subset_right
  obtain ⟨h₁, h₂, _⟩ := refusalScan_spec (byCost w l) hx
  rw [byCost_toFinset] at h₂
  have hl : X ∪ (l.toFinset \ Z) ⊆ X ∪ l.toFinset := union_subset_union_right sdiff_subset
  have hmax := refusalScan_optimal (S := X) w (byCost w l)
    (by simpa [byCost] using hn) (by simpa [byCost] using hw) (byCost_pairwise w l)
    ht subset_union_left (by rwa [byCost_toFinset])
  have hd : Disjoint X l.toFinset :=
    disjoint_left.mpr fun a h hv ↦ lt_irrefl a (hbefore a h a hv)
  have hcomp : (X ∪ l.toFinset) \ (X ∪ (l.toFinset \ Z)) = Z := by
    ext a
    have hdis : a ∈ X → a ∉ l.toFinset := fun h ↦ disjoint_left.mp hd h
    simp only [mem_sdiff, mem_union]
    grind
  have hg : (X ∪ l.toFinset) \ refusalScan M X.card (byCost w l) X =
      greedyBlockers M X w l := by
    unfold greedyBlockers
    ext
    simp only [mem_sdiff, mem_union]
    grind
  have hsum := sum_sdiff (f := w) h₂
  have htotal := sum_sdiff (f := w) hl
  rw [hg] at hsum
  rw [hcomp] at htotal
  exact le_of_add_le_add_right (le_trans (add_le_add_right hmax _)
    (hsum.trans htotal.symm).le)

end Observations

end MathEconLib.Matching.ObservedContractRejections
