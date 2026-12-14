/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.ObservedContractRejections
public import MathEconLib.Matching.Contracts.Basic

/-!
# Joint stability across observed contract menus

One buyer and one seller can sign several distinct contracts with each other.
Given a fixed incumbent set, an observation is a set of contracts both sides
choose in full. The same two choice rules must fit every observation. Tested
outside contracts can be allocated to one refusing side if and only if the
resulting assignments respect every observed menu's capacity on both sides.
-/

@[expose] public section

namespace MathEconLib.Matching.ObservedContractRejections

open Finset

variable {α : Type*} [LinearOrder α]

/-- The same pair of choice rules fixes the incumbent and all observed menus
and excludes every tested singleton block precisely when the outsider pool
admits a split satisfying the two menu-capacity bounds. -/
theorem two_sided_stability_iff
    (A V : Finset α) (Menus : Set (Finset α))
    (hBefore : ∀ a ∈ A, ∀ v ∈ V, a < v) :
    (∃ L R : Finset α → Finset α,
      IsChoice L ∧ Substitutes L ∧ AggregateDemand L ∧ Irrelevance L ∧
      IsChoice R ∧ Substitutes R ∧ AggregateDemand R ∧ Irrelevance R ∧
      L A = A ∧ R A = A ∧ (∀ Y ∈ Menus, L Y = Y ∧ R Y = Y) ∧
      ∀ v ∈ V, v ∉ L (insert v A) ∨ v ∉ R (insert v A)) ↔
    ∃ B ⊆ V, ∀ Y ∈ Menus,
      (Y ∩ (A ∪ B)).card ≤ A.card ∧
      (Y ∩ (A ∪ (V \ B))).card ≤ A.card := by
  classical
  constructor
  · rintro ⟨L, R, hLc, hLs, hLl, _, hRc, hRs, hRl, _, hLa, hRa, hM, hSt⟩
    let B := V.filter (fun v => v ∉ L (insert v A))
    refine ⟨B, filter_subset _ _, ?_⟩
    intro Y hY
    refine ⟨observed_capacity L hLc hLs hLl hLa (hM Y hY).1
      (fun v hv => (mem_filter.mp hv).2), ?_⟩
    apply observed_capacity R hRc hRs hRl hRa (hM Y hY).2
    intro v hv
    obtain ⟨hvV, hvB⟩ := mem_sdiff.mp hv
    exact (hSt v hvV).resolve_left fun h => hvB (mem_filter.mpr ⟨hvV, h⟩)
  · rintro ⟨B, hBV, hCap⟩
    have hLBefore : ∀ a ∈ A, ∀ v ∈ B, a < v :=
      fun a ha v hv => hBefore a ha v (hBV hv)
    have hRBefore : ∀ a ∈ A, ∀ v ∈ V \ B, a < v :=
      fun a ha v hv => hBefore a ha v (mem_sdiff.mp hv).1
    obtain ⟨L, hLc, hLs, hLl, hLi, hLa, hLM, hLref⟩ :=
      (rationalizable_refusals_iff A B Menus hLBefore).mpr fun Y hY => (hCap Y hY).1
    obtain ⟨R, hRc, hRs, hRl, hRi, hRa, hRM, hRref⟩ :=
      (rationalizable_refusals_iff A (V \ B) Menus hRBefore).mpr
        fun Y hY => (hCap Y hY).2
    refine ⟨L, R, hLc, hLs, hLl, hLi, hRc, hRs, hRl, hRi, hLa, hRa,
      fun Y hY => ⟨hLM Y hY, hRM Y hY⟩, ?_⟩
    intro v hv
    have hvA : v ∉ A := fun ha => (lt_irrefl v) (hBefore v ha v hv)
    by_cases hvB : v ∈ B
    · exact Or.inl ((hLref v hvA).mpr hvB)
    · exact Or.inr ((hRref v hvA).mpr (mem_sdiff.mpr ⟨hv, hvB⟩))

/-- For one incumbent and pair observations, the common-profile condition
is exactly a two-coloring: each observed pair crosses the refusal partition. -/
theorem pair_stability_iff
    (a : α) (V : Finset α) (Menus : Set (Finset α))
    (hBefore : ∀ v ∈ V, a < v)
    (hPair : ∀ Y ∈ Menus, Y ⊆ V ∧ Y.card = 2) :
    (∃ L R : Finset α → Finset α,
      IsChoice L ∧ Substitutes L ∧ AggregateDemand L ∧ Irrelevance L ∧
      IsChoice R ∧ Substitutes R ∧ AggregateDemand R ∧ Irrelevance R ∧
      L {a} = {a} ∧ R {a} = {a} ∧ (∀ Y ∈ Menus, L Y = Y ∧ R Y = Y) ∧
      ∀ v ∈ V, v ∉ L (insert v {a}) ∨ v ∉ R (insert v {a})) ↔
    ∃ B ⊆ V, ∀ Y ∈ Menus, (Y ∩ B).card = 1 := by
  rw [two_sided_stability_iff {a} V Menus (by simpa)]
  have side : ∀ Y ∈ Menus, ∀ W : Finset α, Y ∩ ({a} ∪ W) = Y ∩ W := by
    intro Y hY W
    ext x
    have hxa : x ∈ Y → x ≠ a := fun hx he =>
      (lt_irrefl a) (hBefore a ((hPair Y hY).1 (he ▸ hx)))
    simp only [mem_inter, mem_union, mem_singleton]
    exact ⟨fun ⟨hy, hw⟩ => ⟨hy, hw.resolve_left (hxa hy)⟩,
      fun ⟨hy, hw⟩ => ⟨hy, Or.inr hw⟩⟩
  have parts : ∀ Y ∈ Menus, ∀ W : Finset α,
      (Y ∩ W).card + (Y ∩ (V \ W)).card = 2 := by
    intro Y hY W
    have he : Y ∩ (V \ W) = Y \ W := by
      ext x
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hy, _, hn⟩ => ⟨hy, hn⟩, fun ⟨hy, hn⟩ =>
        ⟨hy, (hPair Y hY).1 hy, hn⟩⟩
    rw [he, add_comm, card_sdiff_add_card_inter, (hPair Y hY).2]
  constructor
  · rintro ⟨B, hBV, h⟩
    refine ⟨B, hBV, fun Y hY => ?_⟩
    obtain ⟨h1, h2⟩ := h Y hY
    rw [side Y hY, card_singleton] at h1 h2
    have hp := parts Y hY B
    omega
  · rintro ⟨B, hBV, h⟩
    refine ⟨B, hBV, fun Y hY => ?_⟩
    rw [side Y hY, side Y hY, card_singleton]
    have h1 := h Y hY
    have hp := parts Y hY B
    omega

end MathEconLib.Matching.ObservedContractRejections

namespace MathEconLib.Matching.ObservedContractRejections

open Finset MathEconLib.Choice

variable {α : Type*} [Fintype α]

private noncomputable def nativeChoice (C : Finset α → Finset α) (hC : IsChoice C) :
    ChoiceFunction α where
  toFun S := ↑(C (Set.toFinite S).toFinset)
  choose_subset _ _ hx := (Set.Finite.mem_toFinset _).mp (hC _ hx)

private theorem native_on_finset (C : Finset α → Finset α) (hC : IsChoice C)
    (S : Finset α) : nativeChoice C hC (S : Set α) = (C S : Set α) := by
  have he : (Set.toFinite (S : Set α)).toFinset = S := by ext; simp
  change (C (Set.toFinite (S : Set α)).toFinset : Set α) = _
  rw [he]

private theorem native_sub (C : Finset α → Finset α) (hC : IsChoice C)
    (hS : Substitutes C) : (nativeChoice C hC).Substitutable := by
  rw [ChoiceFunction.substitutable_iff_chernoff]
  rintro S T hST x ⟨hx, hxS⟩
  exact hS (fun _ hz => (Set.Finite.mem_toFinset _).mpr
    (hST ((Set.Finite.mem_toFinset _).mp hz))) ((Set.Finite.mem_toFinset _).mpr hxS) hx

private theorem native_lad (C : Finset α → Finset α) (hC : IsChoice C)
    (hL : AggregateDemand C) : (nativeChoice C hC).SizeMonotone := by
  intro S T _ hST
  change (↑(C (Set.toFinite S).toFinset) : Set α).ncard
    ≤ (↑(C (Set.toFinite T).toFinset) : Set α).ncard
  simpa only [Set.ncard_coe_finset] using
    hL (fun _ hz => (Set.Finite.mem_toFinset _).mpr
      (hST ((Set.Finite.mem_toFinset _).mp hz)))

private def soleMarket (L R : ChoiceFunction α) : Market Unit Unit α where
  buyer _ := ()
  seller _ := ()
  choiceB _ := L
  choiceS _ := R
  buyer_eq_of_mem := fun {_ _ _} _ => Subsingleton.elim _ _
  seller_eq_of_mem := fun {_ _ _} _ => Subsingleton.elim _ _

omit [Fintype α] in
private theorem market_ir_iff (M : Market Unit Unit α) (S : Set α) :
    M.IndRational S ↔ M.choiceB () S = S ∧ M.choiceS () S = S := by
  have hB (b : Unit) : M.buyerSide b S = S := by
    ext x
    simp [Subsingleton.elim (M.buyer x) b]
  have hS (s : Unit) : M.sellerSide s S = S := by
    ext x
    simp [Subsingleton.elim (M.seller x) s]
  simp only [Market.IndRational, hB, hS]
  constructor
  · exact fun h => ⟨h.1 (), h.2 ()⟩
  · exact fun h => ⟨fun b => by cases b; exact h.1, fun s => by cases s; exact h.2⟩

/-- Native MathEconLib stability for one buyer and one seller, tested against
all contracts. Labels place incumbent contracts before the other contracts. -/
theorem native_stability_iff
    [LinearOrder α] (A : Finset α) (Menus : Set (Finset α))
    (hBefore : ∀ a ∈ A, ∀ v ∉ A, a < v) :
    (∃ M : Market Unit Unit α, M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable (A : Set α) ∧ ∀ Y ∈ Menus, M.IndRational (Y : Set α)) ↔
    ∃ B ⊆ univ \ A, ∀ Y ∈ Menus,
      (Y ∩ (A ∪ B)).card ≤ A.card ∧
      (Y ∩ (A ∪ ((univ \ A) \ B))).card ≤ A.card := by
  classical
  rw [← two_sided_stability_iff A (univ \ A) Menus
    (fun a ha v hv => hBefore a ha v (mem_sdiff.mp hv).2)]
  constructor
  · rintro ⟨M, hS, hL, hA, hY⟩
    let L := M.choiceB ()
    let R := M.choiceS ()
    have hLs := menuChoice_substitutes L (hS.1 ())
    have hRs := menuChoice_substitutes R (hS.2 ())
    have hLl := menuChoice_aggregateDemand L (hL.1 ())
    have hRl := menuChoice_aggregateDemand R (hL.2 ())
    have fixed (C : ChoiceFunction α) (Y : Finset α) (h : C (Y : Set α) = Y) :
        menuChoice C Y = Y := by
      ext z
      simp [h]
    have hAfix := (market_ir_iff M _).mp hA.1
    refine ⟨menuChoice L, menuChoice R, menuChoice_isChoice _, hLs, hLl,
      irrelevance_of_substitutes_lad hLs hLl, menuChoice_isChoice _, hRs, hRl,
      irrelevance_of_substitutes_lad hRs hRl,
      fixed _ A hAfix.1, fixed _ A hAfix.2, ?_, ?_⟩
    · intro Y hYm
      have hYfix := (market_ir_iff M _).mp (hY Y hYm)
      exact ⟨fixed _ Y hYfix.1, fixed _ Y hYfix.2⟩
    · intro v hv
      by_contra! h
      have hB : v ∈ M.choiceB (M.buyer v) (insert v (A : Set α)) := by
        have he : M.buyer v = () := Subsingleton.elim _ _
        simpa [L, he, Finset.coe_insert] using h.1
      have hR' : v ∈ M.choiceS (M.seller v) (insert v (A : Set α)) := by
        have he : M.seller v = () := Subsingleton.elim _ _
        simpa [R, he, Finset.coe_insert] using h.2
      exact hA.2 {v} (M.blocks_singleton_iff.mpr ⟨(mem_sdiff.mp hv).2, hB, hR'⟩)
  · rintro ⟨L, R, hLc, hLs, hLl, _, hRc, hRs, hRl, _, hLa, hRa, hY, hTest⟩
    let M := soleMarket (nativeChoice L hLc) (nativeChoice R hRc)
    have hSub : M.Substitutable :=
      ⟨fun _ => native_sub L hLc hLs, fun _ => native_sub R hRc hRs⟩
    have hLAD : M.SizeMonotone :=
      ⟨fun _ => native_lad L hLc hLl, fun _ => native_lad R hRc hRl⟩
    have fixed (Y : Finset α) (hl : L Y = Y) (hr : R Y = Y) :
        M.IndRational (Y : Set α) := by
      apply (market_ir_iff M _).mpr
      change nativeChoice L hLc (Y : Set α) = Y ∧ nativeChoice R hRc (Y : Set α) = Y
      simp only [native_on_finset, hl, hr, and_self]
    refine ⟨M, hSub, hLAD, ?_, fun Y hy => fixed Y (hY Y hy).1 (hY Y hy).2⟩
    apply Market.PairwiseStable.stable_of_substitutable M hSub
    refine ⟨fixed A hLa hRa, ?_⟩
    intro v hv
    obtain ⟨hvA, hvL, hvR⟩ := M.blocks_singleton_iff.mp hv
    have hvL' : v ∈ L (insert v A) := by
      change v ∈ nativeChoice L hLc (insert v (A : Set α)) at hvL
      rwa [← Finset.coe_insert, native_on_finset] at hvL
    have hvR' : v ∈ R (insert v A) := by
      change v ∈ nativeChoice R hRc (insert v (A : Set α)) at hvR
      rwa [← Finset.coe_insert, native_on_finset] at hvR
    exact (hTest v (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)).elim
      (fun h => h hvL') (fun h => h hvR')

/-- With a least incumbent label and two-contract observations, a single
native market rationalizes the entire dataset exactly when the pairs admit
a bipartition of the other labels. -/
theorem native_pair_stability_iff [LinearOrder α]
    (a : α) (Menus : Set (Finset α)) (hBefore : ∀ v ≠ a, a < v)
    (hPair : ∀ Y ∈ Menus, a ∉ Y ∧ Y.card = 2) :
    (∃ M : Market Unit Unit α, M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable ({a} : Set α) ∧ ∀ Y ∈ Menus, M.IndRational (Y : Set α)) ↔
    ∃ B ⊆ univ \ {a}, ∀ Y ∈ Menus, (Y ∩ B).card = 1 := by
  let V : Finset α := univ \ {a}
  have hb : ∀ v ∈ V, a < v := by
    intro v hv
    exact hBefore v (by simpa using (Finset.mem_sdiff.mp hv).2)
  have hp : ∀ Y ∈ Menus, Y ⊆ V ∧ Y.card = 2 := by
    intro Y hy
    obtain ⟨ha, hc⟩ := hPair Y hy
    exact ⟨fun v hv => by
      have hne : v ≠ a := fun he => ha (he ▸ hv)
      simp [V, hne], hc⟩
  have hz : ∀ x ∈ ({a} : Finset α), ∀ v ∈ V, x < v := by
    intro x hx v hv
    rw [Finset.mem_singleton.mp hx]
    exact hb v hv
  have hn := native_stability_iff ({a} : Finset α) Menus (by
    intro x hx v hv
    rw [Finset.mem_singleton.mp hx]
    exact hBefore v (by simpa using hv))
  simpa only [Finset.coe_singleton, V] using
    hn.trans ((two_sided_stability_iff {a} V Menus hz).symm.trans
      (pair_stability_iff a V Menus hb hp))

/-- The classification does not assume an order on contract labels.
A priority placing the incumbent first is constructed inside the proof. -/
theorem native_stability_iff_split [DecidableEq α] (A : Finset α) (Menus : Set (Finset α)) :
    (∃ M : Market Unit Unit α, M.Substitutable ∧ M.SizeMonotone ∧
      M.Stable (A : Set α) ∧ ∀ Y ∈ Menus, M.IndRational (Y : Set α)) ↔
    ∃ B ⊆ univ \ A, ∀ Y ∈ Menus,
      (Y ∩ (A ∪ B)).card ≤ A.card ∧
      (Y ∩ (A ∪ ((univ \ A) \ B))).card ≤ A.card := by
  let e := Fintype.equivFin α
  let key (x : α) : ℕ :=
    if x ∈ A then (e x).val else Fintype.card α + (e x).val
  have hinj : Function.Injective key := by
    intro x y h
    apply e.injective
    apply Fin.ext
    have hx := (e x).isLt
    have hy := (e y).isLt
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
      simp only [key, hxA, hyA, ite_true, ite_false] at h <;> omega
  let ord : LinearOrder α := LinearOrder.lift' key hinj
  have hp : ∀ a ∈ A, ∀ v ∉ A, a < v := by
    intro a ha v hv
    change key a < key v
    simp only [key, ha, hv, ite_true, ite_false]
    have hh := (e a).isLt
    omega
  have h := native_stability_iff A Menus hp
  convert h using 1
  congr!

end MathEconLib.Matching.ObservedContractRejections
