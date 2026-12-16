/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Solution: stable outcomes are at least half as large

Same definitions as `Challenge`, with proofs. The main argument splits the contracts of
`Y` outside `A` into those their buyer rejects when added to `A` and the rest, which
their seller rejects because no single contract blocks `A`; on each side a per-agent
count (substitutes in Chernoff form, individual rationality of `Y`, and the law of
aggregate demand) gives `|(A ∩ Y) ∪ R| ≤ |A|`.

Also in MathEconLib (`MathEconLib/Matching/Contracts/StableSize.lean`), stated there
with MathEconLib's contracts library by Scott Duke Kominers.
-/

@[expose] public section

namespace StableSize

universe u v w

/-! ### Definitions (Hatfield–Kominers many-to-many matching with contracts) -/

/-- Each contract names one buyer and one seller. Each agent's choice function picks
a subset of its own contracts from any menu. -/
structure Market (B : Type u) (S : Type v) (X : Type w) where
  /-- The buyer named in a contract. -/
  buyer : X → B
  /-- The seller named in a contract. -/
  seller : X → S
  /-- Each buyer's choice function. -/
  choiceB : B → Set X → Set X
  /-- Each seller's choice function. -/
  choiceS : S → Set X → Set X
  /-- A buyer chooses only its own contracts from the menu. -/
  choiceB_subset : ∀ b Y, choiceB b Y ⊆ {x ∈ Y | buyer x = b}
  /-- A seller chooses only its own contracts from the menu. -/
  choiceS_subset : ∀ s Y, choiceS s Y ⊆ {x ∈ Y | seller x = s}

/-- **Substitutes**: a contract rejected from a menu stays rejected from every larger
menu. -/
def Substitutes {X : Type w} (C : Set X → Set X) : Prop :=
  ∀ (x : X) (Y Z : Set X), Y ⊆ Z → x ∉ C (insert x Y) → x ∉ C (insert x Z)

/-- **Law of aggregate demand**: a larger finite menu never yields fewer chosen
contracts. -/
def AggregateDemand {X : Type w} (C : Set X → Set X) : Prop :=
  ∀ Y Z : Set X, Z.Finite → Y ⊆ Z → (C Y).ncard ≤ (C Z).ncard

namespace Market

variable {B : Type u} {S : Type v} {X : Type w} (M : Market B S X)

/-- Every agent's choice function satisfies substitutes. -/
def Substitutable : Prop :=
  (∀ b, Substitutes (M.choiceB b)) ∧ ∀ s, Substitutes (M.choiceS s)

/-- Every agent's choice function satisfies the law of aggregate demand. -/
def LawOfAggregateDemand : Prop :=
  (∀ b, AggregateDemand (M.choiceB b)) ∧ ∀ s, AggregateDemand (M.choiceS s)

/-- The contracts of `Y` that name buyer `b`. -/
def buyerSide (b : B) (Y : Set X) : Set X := {x ∈ Y | M.buyer x = b}

/-- The contracts of `Y` that name seller `s`. -/
def sellerSide (s : S) (Y : Set X) : Set X := {x ∈ Y | M.seller x = s}

/-- **Individual rationality**: every agent chooses all of its own contracts. -/
def IndRational (A : Set X) : Prop :=
  (∀ b, M.choiceB b A = M.buyerSide b A) ∧ ∀ s, M.choiceS s A = M.sellerSide s A

/-- A nonempty set of new contracts **blocks** `A` if every agent chooses all of
its new contracts from `A ∪ Z`. -/
def Blocks (A Z : Set X) : Prop :=
  Z.Nonempty ∧ Disjoint Z A ∧
    (∀ b, M.buyerSide b Z ⊆ M.choiceB b (A ∪ Z)) ∧
      ∀ s, M.sellerSide s Z ⊆ M.choiceS s (A ∪ Z)

/-- **Stability**: individually rational and unblocked. -/
def Stable (A : Set X) : Prop :=
  M.IndRational A ∧ ∀ Z, ¬ M.Blocks A Z

end Market

/-! ### Proof infrastructure -/

namespace Proof

open scoped BigOperators

variable {I : Type u} {X : Type w}

/-- Count a finite set by fibers over a finite set covering its image. Adapted from
MathEconLib's `Set.Finite.ncard_eq_sum_ncard_fiber` (Scott Duke Kominers, Apache 2.0). -/
theorem ncard_eq_sum_fiber {A : Set X} (hA : A.Finite) (f : X → I) (T : Finset I)
    (hT : ∀ x ∈ A, f x ∈ T) :
    A.ncard = ∑ i ∈ T, ({x ∈ A | f x = i} : Set X).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA,
    Finset.card_eq_sum_card_fiberwise (fun x hx => hT x (hA.mem_toFinset.mp hx))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : ({x ∈ A | f x = i} : Set X).Finite := hA.subset (fun _ hx => hx.1)
  rw [Set.ncard_eq_toFinset_card _ hf]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
    exact hf.mem_toFinset.mpr ⟨hA.mem_toFinset.mp hxA, hxi⟩
  · intro hx
    obtain ⟨hxA, hxi⟩ := hf.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨hA.mem_toFinset.mpr hxA, hxi⟩

/-- **One-sided counting lemma.** If every agent keeps its whole part of `Y` from `Y`,
and every contract of `R ⊆ Y` is rejected by its agent when added to `A` alone, then
`|(A ∩ Y) ∪ R| ≤ |A|`. -/
theorem ncard_inter_union_rejected_le (f : X → I) (C : I → Set X → Set X)
    (hsubset : ∀ i Z, C i Z ⊆ {x ∈ Z | f x = i})
    (hsub : ∀ i, Substitutes (C i)) (hload : ∀ i, AggregateDemand (C i))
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
      refine Set.Subset.antisymm (fun x hx => (hsubset i T hx).1) ?_
      intro x hx
      by_contra hxT
      have hxY : x ∈ C i Y := hYir i ⟨hUY hx.1, hx.2⟩
      have h := hsub i x T Y hTY (by rwa [Set.insert_eq_of_mem hx])
      rw [Set.insert_eq_of_mem (hTY hx)] at h
      exact h hxY
    have h1 : (C i T).ncard ≤ (C i (A ∪ R)).ncard :=
      hload i T (A ∪ R) hARfin (fun x hx => hUAR hx.1)
    -- Every contract of `R` stays rejected from the larger menu `A ∪ R`.
    have h2 : C i (A ∪ R) ⊆ {x ∈ A | f x = i} := by
      intro x hx
      obtain ⟨hxAR, hfx⟩ := hsubset i _ hx
      refine ⟨?_, hfx⟩
      rcases hxAR with hxA | hxR
      · exact hxA
      · exfalso
        have hrej := hR x hxR
        rw [hfx] at hrej
        have hrej' := hsub i x A (A ∪ R) Set.subset_union_left hrej
        rw [Set.insert_eq_of_mem (Set.mem_union_right A hxR)] at hrej'
        exact hrej' hx
    have hfinA : ({x ∈ A | f x = i} : Set X).Finite := hA.subset fun _ hx => hx.1
    calc T.ncard = (C i T).ncard := by rw [hTC]
      _ ≤ (C i (A ∪ R)).ncard := h1
      _ ≤ _ := Set.ncard_le_ncard h2 hfinA
  have hfin : (A ∪ U).Finite := hA.union hUfin
  have hmem : ∀ x ∈ A ∪ U, f x ∈ hfin.toFinset.image f :=
    fun x hx => Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
  rw [ncard_eq_sum_fiber hUfin f _ (fun x hx => hmem x (Or.inr hx)),
    ncard_eq_sum_fiber hA f _ (fun x hx => hmem x (Or.inl hx))]
  exact Finset.sum_le_sum fun i _ => key i

/-- A new contract chosen by both of its agents from `insert z A` blocks `A`. -/
theorem blocks_singleton {B : Type u} {S : Type v} (M : Market B S X) {A : Set X} {z : X}
    (hzA : z ∉ A) (hB : z ∈ M.choiceB (M.buyer z) (insert z A))
    (hS : z ∈ M.choiceS (M.seller z) (insert z A)) : M.Blocks A {z} := by
  refine ⟨Set.singleton_nonempty z, Set.disjoint_singleton_left.mpr hzA, ?_, ?_⟩
  · intro b x hx
    obtain ⟨hxz, hb⟩ := hx
    rw [Set.mem_singleton_iff] at hxz
    subst hxz
    rw [Set.union_singleton, ← hb]
    exact hB
  · intro s x hx
    obtain ⟨hxz, hs⟩ := hx
    rw [Set.mem_singleton_iff] at hxz
    subst hxz
    rw [Set.union_singleton, ← hs]
    exact hS

/-! ### A two-tier choice function for the examples -/

/-- Take `p` alone when it is available; otherwise the available part of `rest`. -/
noncomputable def topThen (p : X) (rest : Set X) (Z : Set X) : Set X := by
  classical exact if p ∈ Z then {p} else Z ∩ rest

theorem mem_topThen {p x : X} {rest Z : Set X} :
    x ∈ topThen p rest Z ↔ (p ∈ Z ∧ x = p) ∨ (p ∉ Z ∧ x ∈ Z ∧ x ∈ rest) := by
  classical
  unfold topThen
  by_cases hp : p ∈ Z <;> simp [hp]

theorem topThen_subset (p : X) (rest Z : Set X) : topThen p rest Z ⊆ Z := by
  intro x hx
  rcases mem_topThen.mp hx with ⟨hp, rfl⟩ | ⟨-, hx, -⟩
  · exact hp
  · exact hx

theorem topThen_subset_fiber {I : Type u} (f : X → I) {p : X} {rest : Set X} {i : I}
    (hp : f p = i) (hrest : ∀ x ∈ rest, f x = i) (Z : Set X) :
    topThen p rest Z ⊆ {x ∈ Z | f x = i} := by
  intro x hx
  refine ⟨topThen_subset p rest Z hx, ?_⟩
  rcases mem_topThen.mp hx with ⟨-, rfl⟩ | ⟨-, -, hr⟩
  · exact hp
  · exact hrest x hr

theorem topThen_substitutes (p : X) (rest : Set X) : Substitutes (topThen p rest) := by
  intro x Y Z hYZ hx hxZ
  rw [mem_topThen] at hx hxZ
  rcases hxZ with ⟨hpZ, rfl⟩ | ⟨hpZ, -, hxr⟩
  · exact hx (Or.inl ⟨Set.mem_insert _ _, rfl⟩)
  · have hpY : x ≠ p ∧ p ∉ Y := by
      refine ⟨fun h => hpZ (h ▸ Set.mem_insert _ _), fun h => hpZ ?_⟩
      exact Set.mem_insert_of_mem _ (hYZ h)
    refine hx (Or.inr ⟨?_, Set.mem_insert _ _, hxr⟩)
    rintro (h | h)
    · exact hpY.1 h.symm
    · exact hpY.2 h

theorem topThen_subsingleton {p : X} {rest : Set X} (hrest : rest.Subsingleton)
    (Z : Set X) : (topThen p rest Z).Subsingleton := by
  intro a ha b hb
  rw [mem_topThen] at ha hb
  rcases ha with ⟨hpZ, rfl⟩ | ⟨hpZ, -, har⟩ <;>
    rcases hb with ⟨hpZ', rfl⟩ | ⟨hpZ', -, hbr⟩
  · rfl
  · exact absurd hpZ hpZ'
  · exact absurd hpZ' hpZ
  · exact hrest har hbr

theorem topThen_aggregateDemand {p : X} {rest : Set X} (hrest : rest.Subsingleton) :
    AggregateDemand (topThen p rest) := by
  intro Y Z hZ hYZ
  rcases Set.eq_empty_or_nonempty (topThen p rest Y) with h | ⟨a, ha⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  · have hle : (topThen p rest Y).ncard ≤ 1 :=
      (Set.ncard_le_one (topThen_subsingleton hrest Y).finite).mpr
        (fun _ hx _ hy => topThen_subsingleton hrest Y hx hy)
    refine hle.trans (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      ((Set.ncard_pos (hZ.subset (topThen_subset p rest Z))).mpr ?_)))
    rw [mem_topThen] at ha
    by_cases hpZ : p ∈ Z
    · exact ⟨p, mem_topThen.mpr (Or.inl ⟨hpZ, rfl⟩)⟩
    · rcases ha with ⟨hpY, -⟩ | ⟨-, haY, har⟩
      · exact absurd (hYZ hpY) hpZ
      · exact ⟨a, mem_topThen.mpr (Or.inr ⟨hpZ, hYZ haY, har⟩)⟩

/-! ### Tightness: a two-by-two marriage market -/

namespace Tight

/-- Contracts `a = (m₁, w₂)`, `b = (m₁, w₁)`, `c = (m₂, w₂)`. -/
inductive K | a | b | c
  deriving DecidableEq

instance : Fintype K := ⟨{.a, .b, .c}, by intro x; cases x <;> simp⟩

/-- Two men and two women. -/
inductive Agent | one | two
  deriving DecidableEq

open K Agent

/-- The man in each contract. -/
def man : K → Agent
  | a => one
  | b => one
  | c => two

/-- The woman in each contract. -/
def woman : K → Agent
  | a => two
  | b => one
  | c => two

/-- `m₁` prefers `a` to `b`; `m₂` accepts `c`. -/
noncomputable def manChoice : Agent → Set K → Set K
  | one => topThen a {b}
  | two => topThen c ∅

/-- `w₂` prefers `a` to `c`; `w₁` accepts `b`. -/
noncomputable def womanChoice : Agent → Set K → Set K
  | one => topThen b ∅
  | two => topThen a {c}

/-- The marriage market as a market with contracts. -/
noncomputable def market : Market Agent Agent K where
  buyer := man
  seller := woman
  choiceB := manChoice
  choiceS := womanChoice
  choiceB_subset := by
    rintro (_ | _) Y
    · exact topThen_subset_fiber man rfl (by simp [man]) Y
    · exact topThen_subset_fiber man rfl (by simp) Y
  choiceS_subset := by
    rintro (_ | _) Y
    · exact topThen_subset_fiber woman rfl (by simp) Y
    · exact topThen_subset_fiber woman rfl (by simp [woman]) Y

theorem substitutable : market.Substitutable :=
  ⟨by rintro (_ | _) <;> exact topThen_substitutes _ _,
    by rintro (_ | _) <;> exact topThen_substitutes _ _⟩

theorem lawOfAggregateDemand : market.LawOfAggregateDemand :=
  ⟨by rintro (_ | _) <;> exact topThen_aggregateDemand (by simp),
    by rintro (_ | _) <;> exact topThen_aggregateDemand (by simp)⟩

theorem stable_a : market.Stable {a} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (_ | _) <;> ext x <;> cases x <;>
      simp [market, manChoice, mem_topThen, man, Market.buyerSide]
  · rintro (_ | _) <;> ext x <;> cases x <;>
      simp [market, womanChoice, mem_topThen, woman, Market.sellerSide]
  · rintro Z ⟨⟨z, hz⟩, hdisj, hB, hS⟩
    have hza : z ≠ a := fun h => Set.disjoint_left.mp hdisj hz (h ▸ rfl)
    cases z with
    | a => exact hza rfl
    | b =>
      have h := hB one ⟨hz, rfl⟩
      simp [market, manChoice, mem_topThen] at h
    | c =>
      have h := hS two ⟨hz, rfl⟩
      simp [market, womanChoice, mem_topThen] at h

theorem indRational_bc : market.IndRational {b, c} := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _) <;> ext x <;> cases x <;>
      simp [market, manChoice, mem_topThen, man, Market.buyerSide]
  · rintro (_ | _) <;> ext x <;> cases x <;>
      simp [market, womanChoice, mem_topThen, woman, Market.sellerSide]

theorem equality : ({b, c} : Set K).ncard + (({a} : Set K) ∩ {b, c}).ncard =
    2 * ({a} : Set K).ncard := by
  have h1 : ({b, c} : Set K).ncard = 2 := Set.ncard_pair (by decide)
  have h2 : (({a} : Set K) ∩ {b, c}) = ∅ := by ext x; cases x <;> simp
  rw [h1, h2, Set.ncard_empty, Set.ncard_singleton]

end Tight

/-! ### One hospital, many doctors

Contracts are `Option (Fin (n + 1))`: `none` is the big doctor's contract and
`some i` is small doctor `i`'s. Every doctor accepts its own contract and one
hospital sells all of them. -/

section OneHospital

variable (n : ℕ)

/-- The small doctors' contracts. -/
def small : Set (Option (Fin (n + 1))) := Set.range some

theorem none_not_mem_small : none ∉ small n := by simp [small]

theorem ncard_small : (small n).ncard = n + 1 := by
  rw [small, Set.ncard_range_of_injective (Option.some_injective _), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- A market with one hospital choosing by `H` and doctors who accept their own
contract. -/
noncomputable def oneHospital (H : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1))))
    (hH : ∀ Z, H Z ⊆ Z) : Market (Option (Fin (n + 1))) Unit (Option (Fin (n + 1))) where
  buyer := id
  seller := fun _ => ()
  choiceB := fun d => topThen d ∅
  choiceS := fun _ => H
  choiceB_subset := fun d Y => topThen_subset_fiber id rfl (by simp) Y
  choiceS_subset := fun _ Y x hx => ⟨hH Y hx, rfl⟩

variable {n}

theorem oneHospital_indRational_iff {H : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1)))}
    {hH : ∀ Z, H Z ⊆ Z} (Y : Set (Option (Fin (n + 1)))) :
    (oneHospital n H hH).IndRational Y ↔ H Y = Y := by
  constructor
  · rintro ⟨-, hS⟩
    have h : H Y = (oneHospital n H hH).sellerSide () Y := hS ()
    rw [h]; ext x; simp [Market.sellerSide, oneHospital]
  · intro h
    refine ⟨fun d => ?_, fun s => ?_⟩
    · ext x
      simp only [oneHospital, mem_topThen, Market.buyerSide, Set.mem_empty_iff_false,
        Set.mem_ofPred_eq, id]
      constructor
      · rintro (⟨hx, rfl⟩ | ⟨-, -, h⟩)
        · exact ⟨hx, rfl⟩
        · exact h.elim
      · rintro ⟨hx, rfl⟩; exact Or.inl ⟨hx, rfl⟩
    · change H Y = _
      rw [h]; ext x; simp [Market.sellerSide, oneHospital]

theorem oneHospital_stable_none {H : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1)))}
    {hH : ∀ Z, H Z ⊆ Z} (hnone : H {none} = {none})
    (hblock : ∀ Z : Set (Option (Fin (n + 1))), Z.Nonempty → none ∉ Z →
      ∃ z ∈ Z, z ∉ H (insert none Z)) :
    (oneHospital n H hH).Stable {none} := by
  refine ⟨(oneHospital_indRational_iff _).mpr hnone, ?_⟩
  rintro Z ⟨hZne, hdisj, -, hS⟩
  have hnZ : none ∉ Z := fun h => Set.disjoint_left.mp hdisj h rfl
  obtain ⟨z, hz, hzH⟩ := hblock Z hZne hnZ
  have h : z ∈ H ({none} ∪ Z) := hS () ⟨hz, rfl⟩
  rw [Set.singleton_union] at h
  exact hzH h

theorem oneHospital_substitutable {H : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1)))}
    {hH : ∀ Z, H Z ⊆ Z} (h : Substitutes H) : (oneHospital n H hH).Substitutable :=
  ⟨fun d => topThen_substitutes d ∅, fun _ => h⟩

theorem oneHospital_lawOfAggregateDemand
    {H : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1)))}
    {hH : ∀ Z, H Z ⊆ Z} (h : AggregateDemand H) :
    (oneHospital n H hH).LawOfAggregateDemand :=
  ⟨fun _ => topThen_aggregateDemand Set.subsingleton_empty, fun _ => h⟩

/-! #### Substitutes without the law of aggregate demand -/

variable (n) in
/-- Take the big contract alone whenever it is offered, otherwise every small one. -/
noncomputable def noLADHospital : Set (Option (Fin (n + 1))) → Set (Option (Fin (n + 1))) :=
  topThen none Set.univ

theorem noLADHospital_subset (Z : Set (Option (Fin (n + 1)))) : noLADHospital n Z ⊆ Z :=
  topThen_subset _ _ Z

theorem noLAD_stable :
    (oneHospital n (noLADHospital n) noLADHospital_subset).Stable {none} := by
  refine oneHospital_stable_none ?_ ?_
  · ext x; simp [noLADHospital, mem_topThen]
  · rintro Z ⟨z, hz⟩ hnZ
    refine ⟨z, hz, fun h => ?_⟩
    rw [noLADHospital, mem_topThen] at h
    rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact hnZ hz
    · exact h (Set.mem_insert _ _)

theorem noLAD_indRational :
    (oneHospital n (noLADHospital n) noLADHospital_subset).IndRational (small n) := by
  rw [oneHospital_indRational_iff]
  ext x
  simp only [noLADHospital, mem_topThen, Set.mem_univ, and_true]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (none_not_mem_small n)
    · exact h
  · intro h; exact Or.inr ⟨none_not_mem_small n, h⟩

/-! #### The law of aggregate demand without substitutes -/

variable (n) in
/-- From a menu with every small contract and the big one: the big one and all small
ones but `some 0`; from all small ones alone: all of them; from any other menu with
the big one: the big one alone; from any other nonempty menu: one contract. -/
noncomputable def noSubHospital (Z : Set (Option (Fin (n + 1)))) :
    Set (Option (Fin (n + 1))) := by
  classical
  exact if small n ⊆ Z then
      (if none ∈ Z then insert none (small n \ {some 0}) else small n)
    else if none ∈ Z then {none}
    else if h : Z.Nonempty then {h.some} else ∅

theorem noSubHospital_subset (Z : Set (Option (Fin (n + 1)))) : noSubHospital n Z ⊆ Z := by
  classical
  unfold noSubHospital
  split_ifs with h1 h2 h3 h4
  · exact Set.insert_subset h2 (Set.sdiff_subset.trans h1)
  · exact h1
  · exact Set.singleton_subset_iff.mpr h3
  · exact Set.singleton_subset_iff.mpr h4.some_mem
  · exact Set.empty_subset _

theorem ncard_noSubHospital_full (Z : Set (Option (Fin (n + 1)))) (h : small n ⊆ Z) :
    (noSubHospital n Z).ncard = n + 1 := by
  classical
  unfold noSubHospital
  simp only [h, ↓reduceIte]
  split_ifs with h2
  · rw [Set.ncard_insert_of_notMem (s := small n \ {some 0}) (a := none)
      (fun h => none_not_mem_small n h.1),
      Set.ncard_sdiff_singleton_of_mem (s := small n) (a := some 0) ⟨0, rfl⟩, ncard_small]
    omega
  · rw [ncard_small]

theorem ncard_noSubHospital_le (Z : Set (Option (Fin (n + 1)))) :
    (noSubHospital n Z).ncard ≤ n + 1 := by
  classical
  by_cases h : small n ⊆ Z
  · rw [ncard_noSubHospital_full Z h]
  · unfold noSubHospital
    simp only [h, ↓reduceIte]
    split_ifs <;> simp

theorem ncard_noSubHospital_partial (Z : Set (Option (Fin (n + 1)))) (h : ¬ small n ⊆ Z) :
    (noSubHospital n Z).ncard ≤ 1 := by
  classical
  unfold noSubHospital
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

theorem noSubHospital_nonempty (Z : Set (Option (Fin (n + 1)))) (hZ : Z.Nonempty) :
    (noSubHospital n Z).Nonempty := by
  classical
  unfold noSubHospital
  split_ifs <;> first
    | exact Set.insert_nonempty _ _
    | exact ⟨some 0, ⟨0, rfl⟩⟩
    | exact Set.singleton_nonempty _

theorem noSubHospital_aggregateDemand : AggregateDemand (noSubHospital n) := by
  intro Y Z _ hYZ
  by_cases hZ : small n ⊆ Z
  · rw [ncard_noSubHospital_full Z hZ]; exact ncard_noSubHospital_le Y
  · have hY : ¬ small n ⊆ Y := fun h => hZ (h.trans hYZ)
    rcases Set.eq_empty_or_nonempty Y with rfl | hYne
    · have : noSubHospital n ∅ = ∅ := Set.subset_empty_iff.mp (noSubHospital_subset ∅)
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    · refine (ncard_noSubHospital_partial Y hY).trans ?_
      obtain ⟨z, hz⟩ := noSubHospital_nonempty Z (hYne.mono hYZ)
      exact Nat.one_le_iff_ne_zero.mpr
        (Set.ncard_ne_zero_of_mem hz ((Set.toFinite Z).subset (noSubHospital_subset Z)))

theorem noSub_stable :
    (oneHospital n (noSubHospital n) noSubHospital_subset).Stable {none} := by
  classical
  refine oneHospital_stable_none ?_ ?_
  · unfold noSubHospital
    have : ¬ small n ⊆ {none} := fun h => by
      have := h ⟨0, rfl⟩; simp at this
    simp [this]
  · rintro Z ⟨z, hz⟩ hnZ
    by_cases hfull : small n ⊆ insert none Z
    · refine ⟨some 0, ?_, ?_⟩
      · rcases hfull ⟨0, rfl⟩ with h | h
        · exact absurd h (by simp)
        · exact h
      · unfold noSubHospital
        simp only [hfull, Set.mem_insert, ↓reduceIte]
        rintro (h | ⟨-, h⟩)
        · simp at h
        · exact h rfl
    · refine ⟨z, hz, ?_⟩
      unfold noSubHospital
      simp only [hfull, Set.mem_insert, ↓reduceIte]
      intro h
      rw [Set.mem_singleton_iff] at h
      exact hnZ (h ▸ hz)

theorem noSub_indRational :
    (oneHospital n (noSubHospital n) noSubHospital_subset).IndRational (small n) := by
  classical
  rw [oneHospital_indRational_iff]
  unfold noSubHospital
  simp only [subset_rfl, none_not_mem_small n, ↓reduceIte]

end OneHospital

end Proof

open Proof

/-! ### Statements -/

/-- **Size bound.** Under substitutes and the law of aggregate demand, if no single
contract blocks the finite outcome `A` and the finite outcome `Y` is individually
rational, then `|Y| + |A ∩ Y| ≤ 2 |A|`. Individual rationality of `A` is not
assumed. -/
theorem size_bound_of_unblocked {B : Type u} {S : Type v} {X : Type w}
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : A.Finite) (hY : Y.Finite) (hblock : ∀ z, ¬ M.Blocks A {z})
    (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard := by
  classical
  set RB : Set X := {y ∈ Y | y ∉ A ∧ y ∉ M.choiceB (M.buyer y) (insert y A)} with hRB
  set RS : Set X := {y ∈ Y | y ∉ A ∧ y ∈ M.choiceB (M.buyer y) (insert y A)} with hRS
  have hB : ((A ∩ Y) ∪ RB).ncard ≤ A.ncard :=
    ncard_inter_union_rejected_le M.buyer M.choiceB M.choiceB_subset hsub.1 hlad.1
      hA hY (fun b x hx => by rw [hYir.1 b]; exact hx) (fun y hy => hy.1)
      (fun y hy => hy.2.2)
  have hS : ((A ∩ Y) ∪ RS).ncard ≤ A.ncard := by
    refine ncard_inter_union_rejected_le M.seller M.choiceS M.choiceS_subset hsub.2
      hlad.2 hA hY (fun s x hx => by rw [hYir.2 s]; exact hx) (fun y hy => hy.1) ?_
    intro y hy hyS
    exact hblock y (blocks_singleton M hy.2.1 hy.2.2 hyS)
  have hRBfin : RB.Finite := hY.subset fun y hy => hy.1
  have hRSfin : RS.Finite := hY.subset fun y hy => hy.1
  have hAYfin : (A ∩ Y).Finite := hA.subset Set.inter_subset_left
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

/-- **Size bound for stable outcomes** in a finite market. -/
theorem stable_size_bound {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  size_bound_of_unblocked M hsub hlad (Set.toFinite A) (Set.toFinite Y)
    (fun z => hA.2 {z}) hYir

/-- **Factor two**: a stable outcome has at least half as many contracts as any
individually rational outcome. -/
theorem stable_ncard_le_two_mul {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    Y.ncard ≤ 2 * A.ncard :=
  le_trans (Nat.le_add_right _ _) (stable_size_bound M hsub hlad hA hYir)

/-- **Difference form**: `|Y \ A| ≤ 2 |A \ Y|`. -/
theorem stable_ncard_sdiff_le {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    (Y \ A).ncard ≤ 2 * (A \ Y).ncard := by
  have h := stable_size_bound M hsub hlad hA hYir
  have hY := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y A
  have hA' := Set.ncard_inter_add_ncard_sdiff_eq_ncard A Y
  rw [Set.inter_comm] at hY
  omega

/-- **Tightness**: equality holds in a finite one-to-one market. -/
theorem size_bound_tight :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.Substitutable ∧ M.LawOfAggregateDemand ∧ M.Stable A ∧ M.IndRational Y ∧
        A.Nonempty ∧ Y.ncard + (A ∩ Y).ncard = 2 * A.ncard := by
  exact ⟨Tight.Agent, Tight.Agent, Tight.K, inferInstance, Tight.market, {Tight.K.a},
    {Tight.K.b, Tight.K.c}, Tight.substitutable, Tight.lawOfAggregateDemand,
    Tight.stable_a, Tight.indRational_bc, Set.singleton_nonempty _, Tight.equality⟩

/-- **The law of aggregate demand cannot be dropped**: with substitutes alone the
ratio `|Y| / |A|` is unbounded, even for stable `A`. -/
theorem aggregateDemand_necessary (k : ℕ) :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.Substitutable ∧ M.Stable A ∧ M.IndRational Y ∧ A.Nonempty ∧
        k * A.ncard < Y.ncard := by
  refine ⟨Option (Fin (k + 1)), Unit, Option (Fin (k + 1)), inferInstance,
    oneHospital k (noLADHospital k) noLADHospital_subset, {none}, small k,
    oneHospital_substitutable (topThen_substitutes _ _), noLAD_stable, noLAD_indRational,
    Set.singleton_nonempty _, ?_⟩
  rw [ncard_small, Set.ncard_singleton]
  omega

/-- **Substitutes cannot be dropped**: with the law of aggregate demand alone the
ratio `|Y| / |A|` is unbounded, even for stable `A`. -/
theorem substitutes_necessary (k : ℕ) :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.LawOfAggregateDemand ∧ M.Stable A ∧ M.IndRational Y ∧ A.Nonempty ∧
        k * A.ncard < Y.ncard := by
  refine ⟨Option (Fin (k + 1)), Unit, Option (Fin (k + 1)), inferInstance,
    oneHospital k (noSubHospital k) noSubHospital_subset, {none}, small k,
    oneHospital_lawOfAggregateDemand noSubHospital_aggregateDemand, noSub_stable,
    noSub_indRational, Set.singleton_nonempty _, ?_⟩
  rw [ncard_small, Set.ncard_singleton]
  omega

end StableSize
