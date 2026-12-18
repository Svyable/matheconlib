/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.Basic
public import MathEconLib.ForMathlib.Data.SetFiber

/-!
# Stable outcomes contain at least half of every individually rational outcome

In a many-to-many market with contracts in which every agent's choice function is
substitutable and satisfies the law of aggregate demand, compare an outcome `A`
that no single contract blocks with an individually rational outcome `Y`. Then

  `|Y| + |A ∩ Y| ≤ 2 |A|`.

In particular every stable outcome signs at least half as many contracts as any
individually rational outcome. The bound is attained already in one-to-one
markets. Without the law of aggregate demand, or without substitutability, the
ratio `|Y| / |A|` is unbounded; see
`MathEconLibTest.Matching.StableSize` for the two examples.

The one-to-one case is Gutin, Neary and Yeo (2025), Theorems 1 and 3.

## Main statements

* `ncard_inter_union_rejected_le` — the one-sided counting lemma, for an
  arbitrary agent map and family of choice functions.
* `Market.ncard_add_ncard_inter_le_of_unblocked` — the bound for any outcome
  with no blocking contract; individual rationality of `A` is not needed.
* `Market.PairwiseStable.ncard_add_ncard_inter_le`,
  `Market.Stable.ncard_add_ncard_inter_le` — the bound for (pairwise) stable
  outcomes.
* `Market.Stable.ncard_le_two_mul` — the factor-two form.
* `Market.Stable.ncard_diff_le_two_mul` — the difference form
  `|Y \ A| ≤ 2 |A \ Y|`.

## Proof sketch

Split the contracts of `Y` that are not in `A` into those whose buyer rejects
them when added to `A` and the rest, which their seller rejects since no single
contract blocks `A`. Fix one side and an agent `i`, and let `R` be the rejected
contracts on that side. Agent `i`'s part `T` of `(A ∩ Y) ∪ R` lies in `Y`, so
substitutability (the Chernoff form) and individual rationality of `Y` give
`C_i T = T`. Every contract of `R` is rejected from `A ∪ R` by substitutability,
so `C_i (A ∪ R)` lies in `i`'s part of `A`. The law of aggregate demand applied
to `T ⊆ A ∪ R` gives `|T| ≤ |A_i|`. Summing over agents gives
`|(A ∩ Y) ∪ R| ≤ |A|` on each side, and the two sides add up to the claim.

## References

* Gregory Z. Gutin, Philip R. Neary and Anders Yeo, *Note on the size of a stable matching*
  (2025), arXiv:2505.24637. https://arxiv.org/abs/2505.24637
* John William Hatfield and Scott Duke Kominers, *Contract design and stability
  in many-to-many matching*, Games and Economic Behavior **101** (2017), 78–97.
  https://doi.org/10.1016/j.geb.2016.01.002
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice
open scoped BigOperators

universe u v w

variable {I : Type u} {X : Type w}

/-- **One-sided counting lemma.** Let `f` assign contracts to agents and let
each agent `i` choose with a substitutable, size-monotone choice function `C i`
that chooses only its own contracts. Let `A` and `Y` be finite, let every agent
choose its whole part of `Y` from `Y`, and let `R ⊆ Y` consist of contracts that
their agent rejects when each is added to `A` alone. Then
`|(A ∩ Y) ∪ R| ≤ |A|`. -/
theorem ncard_inter_union_rejected_le (f : X → I) (C : I → ChoiceFunction X)
    (hsupp : ∀ ⦃i Z x⦄, x ∈ C i Z → f x = i)
    (hsub : ∀ i, (C i).Substitutable) (hload : ∀ i, (C i).SizeMonotone)
    {A Y R : Set X} (hA : A.Finite) (hY : Y.Finite)
    (hYir : ∀ i, ({x ∈ Y | f x = i} : Set X) ⊆ C i Y)
    (hRY : R ⊆ Y) (hR : ∀ y ∈ R, y ∉ C (f y) (insert y A)) :
    ((A ∩ Y) ∪ R).ncard ≤ A.ncard := by
  classical
  set U : Set X := (A ∩ Y) ∪ R with hU
  have hUY : U ⊆ Y := Set.union_subset Set.inter_subset_right hRY
  have hUfin : U.Finite := hY.subset hUY
  have hARfin : (A ∪ R).Finite := hA.union (hY.subset hRY)
  have hUAR : U ⊆ A ∪ R := Set.union_subset_union_left R Set.inter_subset_left
  have key : ∀ i, ({x ∈ U | f x = i} : Set X).ncard ≤
      ({x ∈ A | f x = i} : Set X).ncard := by
    intro i
    set T : Set X := {x ∈ U | f x = i} with hT
    have hTY : T ⊆ Y := fun x hx => hUY hx.1
    -- Agent `i` keeps all of `T`: it is chosen from the larger menu `Y`.
    have hTC : C i T = T := by
      refine Set.Subset.antisymm ((C i).choose_subset T) ?_
      intro x hx
      have hxY : x ∈ C i Y := hYir i ⟨hUY hx.1, hx.2⟩
      exact (ChoiceFunction.substitutable_iff_chernoff.mp (hsub i)) hTY ⟨hxY, hx⟩
    have h1 : (C i T).ncard ≤ (C i (A ∪ R)).ncard :=
      (hload i).ncard_le_of_finite hARfin (fun x hx => hUAR hx.1)
    -- Every contract of `R` stays rejected from the larger menu `A ∪ R`.
    have h2 : C i (A ∪ R) ⊆ {x ∈ A | f x = i} := by
      intro x hx
      have hfx : f x = i := hsupp hx
      refine ⟨?_, hfx⟩
      rcases (C i).choose_subset _ hx with hxA | hxR
      · exact hxA
      · exfalso
        have hrej := hR x hxR
        rw [hfx] at hrej
        have hrej' := (hsub i) (Set.subset_union_left : A ⊆ A ∪ R) hrej
        rw [Set.insert_eq_of_mem (Set.mem_union_right A hxR)] at hrej'
        exact hrej' hx
    have hfinA : ({x ∈ A | f x = i} : Set X).Finite := hA.subset fun _ hx => hx.1
    calc T.ncard = (C i T).ncard := by rw [hTC]
      _ ≤ (C i (A ∪ R)).ncard := h1
      _ ≤ _ := Set.ncard_le_ncard h2 hfinA
  have hfin : (A ∪ U).Finite := hA.union hUfin
  have hmem : ∀ x ∈ A ∪ U, f x ∈ hfin.toFinset.image f :=
    fun x hx => Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
  rw [hUfin.ncard_eq_sum_ncard_fiber f _ (fun x hx => hmem x (Or.inr hx)),
    hA.ncard_eq_sum_ncard_fiber f _ (fun x hx => hmem x (Or.inl hx))]
  exact Finset.sum_le_sum fun i _ => key i

namespace Market

variable {B : Type u} {S : Type v} (M : Market B S X)

/-- **Size bound for unblocked outcomes.** Under substitutability and the law of
aggregate demand, if no single contract blocks the finite outcome `A` and the
finite outcome `Y` is individually rational, then `|Y| + |A ∩ Y| ≤ 2 |A|`.
Individual rationality of `A` is not used. -/
theorem ncard_add_ncard_inter_le_of_unblocked (hsub : M.Substitutable)
    (hload : M.SizeMonotone) {A Y : Set X} (hA : A.Finite) (hY : Y.Finite)
    (hblock : ∀ z, ¬ M.Blocks A {z}) (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard := by
  classical
  -- Contracts of `Y` outside `A` that their buyer rejects, and the rest.
  set RB : Set X := {y ∈ Y | y ∉ A ∧ y ∉ M.choiceB (M.buyer y) (insert y A)} with hRB
  set RS : Set X := {y ∈ Y | y ∉ A ∧ y ∈ M.choiceB (M.buyer y) (insert y A)} with hRS
  have hB : ((A ∩ Y) ∪ RB).ncard ≤ A.ncard :=
    ncard_inter_union_rejected_le M.buyer M.choiceB M.buyer_eq_of_mem hsub.1 hload.1
      hA hY (fun b x hx => by rw [hYir.1 b]; exact hx) (fun y hy => hy.1)
      (fun y hy => hy.2.2)
  have hS : ((A ∩ Y) ∪ RS).ncard ≤ A.ncard := by
    refine ncard_inter_union_rejected_le M.seller M.choiceS M.seller_eq_of_mem hsub.2
      hload.2 hA hY (fun s x hx => by rw [hYir.2 s]; exact hx) (fun y hy => hy.1) ?_
    intro y hy hyS
    exact hblock y (M.blocks_singleton_iff.mpr ⟨hy.2.1, hy.2.2, hyS⟩)
  have hRBfin : RB.Finite := hY.subset fun y hy => hy.1
  have hRSfin : RS.Finite := hY.subset fun y hy => hy.1
  have hAYfin : (A ∩ Y).Finite := hA.subset Set.inter_subset_left
  have hd1 : Disjoint (A ∩ Y) RB :=
    Set.disjoint_left.mpr fun y hy hyR => hyR.2.1 hy.1
  have hd2 : Disjoint (A ∩ Y) RS :=
    Set.disjoint_left.mpr fun y hy hyR => hyR.2.1 hy.1
  have hd3 : Disjoint ((A ∩ Y) ∪ RB) RS := by
    refine Set.disjoint_union_left.mpr ⟨hd2, ?_⟩
    exact Set.disjoint_left.mpr fun y hyB hyS => hyB.2.2 hyS.2.2
  have hYeq : Y = ((A ∩ Y) ∪ RB) ∪ RS := by
    ext y
    constructor
    · intro hy
      by_cases hyA : y ∈ A
      · exact Or.inl (Or.inl ⟨hyA, hy⟩)
      · by_cases hyc : y ∈ M.choiceB (M.buyer y) (insert y A)
        · exact Or.inr ⟨hy, hyA, hyc⟩
        · exact Or.inl (Or.inr ⟨hy, hyA, hyc⟩)
    · rintro ((⟨-, hy⟩ | ⟨hy, -⟩) | ⟨hy, -⟩) <;> exact hy
  have e1 : Y.ncard = ((A ∩ Y) ∪ RB).ncard + RS.ncard := by
    conv_lhs => rw [hYeq]
    exact Set.ncard_union_eq hd3 (hAYfin.union hRBfin) hRSfin
  have e2 : ((A ∩ Y) ∪ RS).ncard = (A ∩ Y).ncard + RS.ncard :=
    Set.ncard_union_eq hd2 hAYfin hRSfin
  omega

/-- **Size bound for pairwise stable outcomes.** -/
theorem PairwiseStable.ncard_add_ncard_inter_le (hsub : M.Substitutable)
    (hload : M.SizeMonotone) {A Y : Set X} (hA : A.Finite) (hY : Y.Finite)
    (hAs : M.PairwiseStable A) (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  M.ncard_add_ncard_inter_le_of_unblocked hsub hload hA hY hAs.2 hYir

/-- **Size bound for stable outcomes**: `|Y| + |A ∩ Y| ≤ 2 |A|` for every stable
`A` and individually rational `Y`, in a finite contract market. -/
theorem Stable.ncard_add_ncard_inter_le [Finite X] (hsub : M.Substitutable)
    (hload : M.SizeMonotone) {A Y : Set X} (hAs : M.Stable A)
    (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  M.ncard_add_ncard_inter_le_of_unblocked hsub hload (Set.toFinite A)
    (Set.toFinite Y) (fun z => hAs.2 {z}) hYir

/-- **Factor two**: a stable outcome signs at least half as many contracts as
any individually rational outcome. -/
theorem Stable.ncard_le_two_mul [Finite X] (hsub : M.Substitutable)
    (hload : M.SizeMonotone) {A Y : Set X} (hAs : M.Stable A)
    (hYir : M.IndRational Y) :
    Y.ncard ≤ 2 * A.ncard :=
  le_trans (Nat.le_add_right _ _) (Stable.ncard_add_ncard_inter_le M hsub hload hAs hYir)

/-- **Difference form**: an individually rational outcome has at most twice as
many contracts outside a stable outcome `A` as `A` has outside it. -/
theorem Stable.ncard_diff_le_two_mul [Finite X] (hsub : M.Substitutable)
    (hload : M.SizeMonotone) {A Y : Set X} (hAs : M.Stable A)
    (hYir : M.IndRational Y) :
    (Y \ A).ncard ≤ 2 * (A \ Y).ncard := by
  have h := Stable.ncard_add_ncard_inter_le M hsub hload hAs hYir
  have hY := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y A
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard A Y
  rw [Set.inter_comm] at hY
  omega

end Market

end MathEconLib.Matching
