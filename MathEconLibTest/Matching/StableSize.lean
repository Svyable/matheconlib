/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Matching.Contracts.StableSize

/-!
# Sharpness of the stable-size bound

`MathEconLib.Matching.Contracts.StableSize` proves `|Y| + |A ∩ Y| ≤ 2 |A|` for a
stable outcome `A` and an individually rational outcome `Y`, under
substitutability and the law of aggregate demand. This file pins the public
statements and checks that the bound is sharp:

* `Tight` — a two-by-two one-to-one market attains equality.
* `NoLAD` — with substitutable choices that violate the law of aggregate
  demand, a stable outcome with one contract coexists with an individually
  rational outcome with `n + 1` contracts, for every `n`.
* `NoSubstitutes` — the same ratio with choices that satisfy the law of
  aggregate demand but violate substitutability; the one-contract outcome is
  stable in the full (set-blocking) sense.

In both failure examples the market is derived to violate the dropped condition
from the main theorem itself.
-/

namespace MathEconLibTest.Matching.StableSize

open MathEconLib.Choice MathEconLib.Matching

/-! ### API pins -/

section Pins

variable {B S X : Type*} (M : Market B S X)

example (hsub : M.Substitutable) (hload : M.SizeMonotone) {A Y : Set X}
    (hA : A.Finite) (hY : Y.Finite) (hblock : ∀ z, ¬ M.Blocks A {z})
    (hYir : M.IndRational Y) : Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  M.ncard_add_ncard_inter_le_of_unblocked hsub hload hA hY hblock hYir

example [Finite X] (hsub : M.Substitutable) (hload : M.SizeMonotone) {A Y : Set X}
    (hA : M.Stable A) (hYir : M.IndRational Y) : Y.ncard ≤ 2 * A.ncard :=
  Market.Stable.ncard_le_two_mul M hsub hload hA hYir

end Pins

/-! ### A two-tier choice function -/

/-- Take `p` alone whenever it is available; otherwise take the available part of
`rest`. -/
noncomputable def topThen {X : Type*} (p : X) (rest : Set X) : ChoiceFunction X where
  toFun Z := by classical exact if p ∈ Z then {p} else Z ∩ rest
  choose_subset Z := by
    classical
    by_cases hp : p ∈ Z
    · simp only [hp, ite_true]; exact Set.singleton_subset_iff.mpr hp
    · simp only [hp, ite_false]; exact Set.inter_subset_left

theorem topThen_apply {X : Type*} (p : X) (rest : Set X) (Z : Set X) :
    topThen p rest Z = (by classical exact if p ∈ Z then {p} else Z ∩ rest) := rfl

theorem mem_topThen {X : Type*} {p x : X} {rest Z : Set X} :
    x ∈ topThen p rest Z ↔ (p ∈ Z ∧ x = p) ∨ (p ∉ Z ∧ x ∈ Z ∧ x ∈ rest) := by
  classical
  rw [topThen_apply]
  by_cases hp : p ∈ Z <;> simp [hp]

theorem topThen_substitutable {X : Type*} (p : X) (rest : Set X) :
    (topThen p rest).Substitutable := by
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

theorem topThen_subsingleton {X : Type*} {p : X} {rest : Set X}
    (hrest : rest.Subsingleton) (Z : Set X) : (topThen p rest Z).Subsingleton := by
  intro a ha b hb
  rw [mem_topThen] at ha hb
  rcases ha with ⟨hpZ, rfl⟩ | ⟨hpZ, -, har⟩ <;>
    rcases hb with ⟨hpZ', rfl⟩ | ⟨hpZ', -, hbr⟩
  · rfl
  · exact absurd hpZ hpZ'
  · exact absurd hpZ' hpZ
  · exact hrest har hbr

theorem topThen_ncard_le_one {X : Type*} {p : X} {rest : Set X}
    (hrest : rest.Subsingleton) (Z : Set X) : (topThen p rest Z).ncard ≤ 1 :=
  (Set.ncard_le_one (topThen_subsingleton hrest Z).finite).mpr
    (fun _ ha _ hb => topThen_subsingleton hrest Z ha hb)

theorem topThen_sizeMonotone {X : Type*} {p : X} {rest : Set X}
    (hrest : rest.Subsingleton) : (topThen p rest).SizeMonotone := by
  intro Y Z hZ hYZ
  rcases Set.eq_empty_or_nonempty (topThen p rest Y) with h | ⟨a, ha⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  · refine (topThen_ncard_le_one hrest Y).trans ?_
    refine Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      ((Set.ncard_pos (hZ.subset ((topThen p rest).choose_subset Z))).mpr ?_))
    rw [mem_topThen] at ha
    by_cases hpZ : p ∈ Z
    · exact ⟨p, mem_topThen.mpr (Or.inl ⟨hpZ, rfl⟩)⟩
    · rcases ha with ⟨hpY, -⟩ | ⟨-, haY, har⟩
      · exact absurd (hYZ hpY) hpZ
      · exact ⟨a, mem_topThen.mpr (Or.inr ⟨hpZ, hYZ haY, har⟩)⟩

/-! ### Equality in a one-to-one market -/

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

/-- `m₁` prefers `w₂` (contract `a`) to `w₁` (contract `b`); `m₂` accepts `w₂`. -/
noncomputable def manChoice : Agent → ChoiceFunction K
  | one => topThen a {b}
  | two => topThen c ∅

/-- `w₂` prefers `m₁` (contract `a`) to `m₂` (contract `c`); `w₁` accepts `m₁`. -/
noncomputable def womanChoice : Agent → ChoiceFunction K
  | one => topThen b ∅
  | two => topThen a {c}

/-- The two-by-two marriage market as a market with contracts. -/
noncomputable def market : Market Agent Agent K where
  buyer := man
  seller := woman
  choiceB := manChoice
  choiceS := womanChoice
  buyer_eq_of_mem := by
    rintro (_ | _) Y x hx <;>
      simp only [manChoice, mem_topThen, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] at hx <;>
      rcases hx with ⟨-, rfl⟩ | ⟨-, -, h⟩ <;> (try subst h) <;> first | rfl | simp_all
  seller_eq_of_mem := by
    rintro (_ | _) Y x hx <;>
      simp only [womanChoice, mem_topThen, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] at hx <;>
      rcases hx with ⟨-, rfl⟩ | ⟨-, -, h⟩ <;> (try subst h) <;> first | rfl | simp_all

theorem substitutable : market.Substitutable :=
  ⟨by rintro (_ | _) <;> exact topThen_substitutable _ _,
    by rintro (_ | _) <;> exact topThen_substitutable _ _⟩

theorem sizeMonotone : market.SizeMonotone :=
  ⟨by rintro (_ | _) <;> exact topThen_sizeMonotone (by simp),
    by rintro (_ | _) <;> exact topThen_sizeMonotone (by simp)⟩

/-- Every choice from every menu, decided by cases on the menu. -/
theorem stable_a : market.Stable {a} := by
  refine (market.pairwiseStable_iff_stable_of_substitutable substitutable).mp ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> rintro (_ | _) <;> ext x <;> cases x <;>
      simp [market, manChoice, womanChoice, mem_topThen, man, woman, Market.buyerSide,
        Market.sellerSide]
  · intro z hz
    rw [Market.blocks_singleton_iff] at hz
    obtain ⟨hzA, hB, hS⟩ := hz
    cases z <;>
      simp_all [market, manChoice, womanChoice, mem_topThen, man, woman]

theorem indRational_bc : market.IndRational {b, c} := by
  refine ⟨?_, ?_⟩ <;> rintro (_ | _) <;> ext x <;> cases x <;>
    simp [market, manChoice, womanChoice, mem_topThen, man, woman, Market.buyerSide,
      Market.sellerSide]

/-- Equality: `|{b, c}| + |{a} ∩ {b, c}| = 2 = 2 |{a}|`. -/
theorem equality : ({b, c} : Set K).ncard + (({a} : Set K) ∩ {b, c}).ncard =
    2 * ({a} : Set K).ncard := by
  have h1 : ({b, c} : Set K).ncard = 2 := Set.ncard_pair (by decide)
  have h2 : (({a} : Set K) ∩ {b, c}) = ∅ := by ext x; cases x <;> simp
  rw [h1, h2, Set.ncard_empty, Set.ncard_singleton]

example : ({b, c} : Set K).ncard + (({a} : Set K) ∩ {b, c}).ncard ≤
    2 * ({a} : Set K).ncard :=
  Market.Stable.ncard_add_ncard_inter_le market substitutable sizeMonotone stable_a
    indRational_bc

end Tight

/-! ### Common carrier for the two failure examples

Contracts are `Option (Fin (n + 1))`: `none` is the contract `x` of the
"big" doctor and `some i` is the contract of doctor `i`. Each doctor owns one
contract and accepts it; one hospital (`Unit`) sells every contract. -/

section Failures

variable (n : ℕ)

/-- Each doctor takes its own contract when it is available. -/
noncomputable def doctorChoice (d : Option (Fin (n + 1))) : ChoiceFunction (Option (Fin (n + 1))) :=
  topThen d ∅

theorem doctorChoice_mem {d x : Option (Fin (n + 1))} {Z : Set (Option (Fin (n + 1)))} :
    x ∈ doctorChoice n d Z ↔ x ∈ Z ∧ x = d := by
  simp only [doctorChoice, mem_topThen, Set.mem_empty_iff_false]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨-, -, h⟩)
    · exact ⟨h, rfl⟩
    · exact h.elim
  · rintro ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩

/-- The small doctors' contracts. -/
def small : Set (Option (Fin (n + 1))) := Set.range some

theorem none_not_mem_small : none ∉ small n := by simp [small]

theorem ncard_small : (small n).ncard = n + 1 := by
  rw [small, Set.ncard_range_of_injective (Option.some_injective _), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem ncard_none : ({none} : Set (Option (Fin (n + 1)))).ncard = 1 := Set.ncard_singleton _

/-- A market with one hospital and the doctors above. -/
noncomputable def oneHospital (H : ChoiceFunction (Option (Fin (n + 1)))) :
    Market (Option (Fin (n + 1))) Unit (Option (Fin (n + 1))) where
  buyer := id
  seller := fun _ => ()
  choiceB := doctorChoice n
  choiceS := fun _ => H
  buyer_eq_of_mem := by
    intro _ Y x hx
    exact ((doctorChoice_mem n).mp hx).2
  seller_eq_of_mem := fun _ _ _ _ => rfl

theorem oneHospital_doctors_substitutable (H : ChoiceFunction (Option (Fin (n + 1)))) :
    ∀ b, ((oneHospital n H).choiceB b).Substitutable :=
  fun b => topThen_substitutable b ∅

theorem oneHospital_doctors_sizeMonotone (H : ChoiceFunction (Option (Fin (n + 1)))) :
    ∀ b, ((oneHospital n H).choiceB b).SizeMonotone :=
  fun _ => topThen_sizeMonotone Set.subsingleton_empty

/-- Doctors accept their own contracts, so individual rationality reduces to the
hospital. -/
theorem oneHospital_indRational_iff (H : ChoiceFunction (Option (Fin (n + 1))))
    (Y : Set (Option (Fin (n + 1)))) :
    (oneHospital n H).IndRational Y ↔ H Y = Y := by
  constructor
  · rintro ⟨-, hS⟩
    have h : H Y = (oneHospital n H).sellerSide () Y := hS ()
    rw [h]; ext x; simp [Market.sellerSide, oneHospital]
  · intro h
    refine ⟨fun b => ?_, fun s => ?_⟩
    · ext x
      simp [Market.buyerSide, oneHospital, doctorChoice_mem]
    · change H Y = _
      rw [h]; ext x; simp [Market.sellerSide, oneHospital]

/-- The big contract alone is stable when the hospital takes only it from any
menu containing it, except possibly the full menu, where it must still reject
one small contract. -/
theorem oneHospital_stable_none (H : ChoiceFunction (Option (Fin (n + 1))))
    (hnone : H {none} = {none})
    (hblock : ∀ Z : Set (Option (Fin (n + 1))), Z.Nonempty → none ∉ Z →
      ∃ z ∈ Z, z ∉ H (insert none Z)) :
    (oneHospital n H).Stable {none} := by
  refine ⟨(oneHospital_indRational_iff n H _).mpr hnone, ?_⟩
  rintro Z ⟨hZne, hdisj, -, hS⟩
  have hnZ : none ∉ Z := fun h => Set.disjoint_left.mp hdisj h rfl
  obtain ⟨z, hz, hzH⟩ := hblock Z hZne hnZ
  have h : z ∈ H ({none} ∪ Z) := hS () ⟨hz, rfl⟩
  rw [Set.singleton_union] at h
  exact hzH h

/-! #### Without the law of aggregate demand -/

/-- The hospital takes the big contract alone whenever it is offered, and
otherwise takes every small contract. Substitutable, but not size-monotone. -/
noncomputable def noLADHospital : ChoiceFunction (Option (Fin (n + 1))) :=
  topThen none Set.univ

theorem noLAD_substitutable : (oneHospital n (noLADHospital n)).Substitutable :=
  ⟨oneHospital_doctors_substitutable n _, fun _ => topThen_substitutable _ _⟩

theorem noLAD_stable : (oneHospital n (noLADHospital n)).Stable {none} := by
  refine oneHospital_stable_none n _ ?_ ?_
  · ext x; simp [noLADHospital, mem_topThen]
  · rintro Z ⟨z, hz⟩ hnZ
    refine ⟨z, hz, fun h => ?_⟩
    rw [noLADHospital, mem_topThen] at h
    rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact hnZ hz
    · exact h (Set.mem_insert _ _)

theorem noLAD_indRational : (oneHospital n (noLADHospital n)).IndRational (small n) := by
  rw [oneHospital_indRational_iff]
  ext x
  simp only [noLADHospital, mem_topThen, Set.mem_univ, and_true]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (none_not_mem_small n)
    · exact h
  · intro h; exact Or.inr ⟨none_not_mem_small n, h⟩

/-- Ratio `n + 1`: a one-contract stable outcome and an `(n + 1)`-contract
individually rational outcome. -/
theorem noLAD_ncard : (small n).ncard = (n + 1) * ({none} : Set (Option (Fin (n + 1)))).ncard := by
  rw [ncard_small, ncard_none, mul_one]

/-- So the law of aggregate demand fails as soon as `n ≥ 2`, and the size bound
cannot hold without it. -/
theorem noLAD_not_sizeMonotone (hn : 2 ≤ n) :
    ¬ (oneHospital n (noLADHospital n)).SizeMonotone := by
  intro hload
  have h := Market.Stable.ncard_le_two_mul _ (noLAD_substitutable n) hload
    (noLAD_stable n) (noLAD_indRational n)
  rw [ncard_small, ncard_none] at h
  omega

/-! #### Without substitutability -/

/-- The hospital's choice: from a menu with all small contracts and the big one,
the big one and all small contracts but `some 0`; from the small contracts alone,
all of them; from any other menu with the big contract, the big one alone; from
any other nonempty menu, one contract. -/
noncomputable def noSubHospitalFun (Z : Set (Option (Fin (n + 1)))) :
    Set (Option (Fin (n + 1))) := by
  classical
  exact if small n ⊆ Z then
      (if none ∈ Z then insert none (small n \ {some 0}) else small n)
    else if none ∈ Z then {none}
    else if h : Z.Nonempty then {h.some} else ∅

noncomputable def noSubHospital : ChoiceFunction (Option (Fin (n + 1))) where
  toFun := noSubHospitalFun n
  choose_subset Z := by
    classical
    unfold noSubHospitalFun
    split_ifs with h1 h2 h3 h4
    · exact Set.insert_subset h2 (Set.sdiff_subset.trans h1)
    · exact h1
    · exact Set.singleton_subset_iff.mpr h3
    · exact Set.singleton_subset_iff.mpr h4.some_mem
    · exact Set.empty_subset _

theorem ncard_noSubHospital_le (Z : Set (Option (Fin (n + 1)))) :
    (noSubHospital n Z).ncard ≤ n + 1 := by
  classical
  change (noSubHospitalFun n Z).ncard ≤ n + 1
  unfold noSubHospitalFun
  split_ifs with h1 h2 h3 h4
  · rw [Set.ncard_insert_of_notMem (s := small n \ {some 0}) (a := none)
      (fun h => none_not_mem_small n h.1),
      Set.ncard_sdiff_singleton_of_mem (s := small n) (a := some 0) ⟨0, rfl⟩, ncard_small]
    omega
  · rw [ncard_small]
  · rw [Set.ncard_singleton]; omega
  · rw [Set.ncard_singleton]; omega
  · rw [Set.ncard_empty]; omega

theorem ncard_noSubHospital_full (Z : Set (Option (Fin (n + 1)))) (h : small n ⊆ Z) :
    (noSubHospital n Z).ncard = n + 1 := by
  classical
  change (noSubHospitalFun n Z).ncard = n + 1
  unfold noSubHospitalFun
  simp only [h, ↓reduceIte]
  split_ifs with h2
  · rw [Set.ncard_insert_of_notMem (s := small n \ {some 0}) (a := none)
      (fun h => none_not_mem_small n h.1),
      Set.ncard_sdiff_singleton_of_mem (s := small n) (a := some 0) ⟨0, rfl⟩, ncard_small]
    omega
  · rw [ncard_small]

theorem ncard_noSubHospital_partial (Z : Set (Option (Fin (n + 1)))) (h : ¬ small n ⊆ Z) :
    (noSubHospital n Z).ncard ≤ 1 := by
  classical
  change (noSubHospitalFun n Z).ncard ≤ 1
  unfold noSubHospitalFun
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

theorem noSubHospital_nonempty (Z : Set (Option (Fin (n + 1)))) (hZ : Z.Nonempty) :
    (noSubHospital n Z).Nonempty := by
  classical
  change (noSubHospitalFun n Z).Nonempty
  unfold noSubHospitalFun
  split_ifs <;> first
    | exact Set.insert_nonempty _ _
    | exact ⟨some 0, ⟨0, rfl⟩⟩
    | exact Set.singleton_nonempty _

theorem noSubHospital_sizeMonotone : (noSubHospital n).SizeMonotone := by
  intro Y Z _ hYZ
  by_cases hZ : small n ⊆ Z
  · rw [ncard_noSubHospital_full n Z hZ]; exact ncard_noSubHospital_le n Y
  · have hY : ¬ small n ⊆ Y := fun h => hZ (h.trans hYZ)
    rcases Set.eq_empty_or_nonempty Y with rfl | hYne
    · have : noSubHospital n ∅ = ∅ :=
        Set.subset_empty_iff.mp ((noSubHospital n).choose_subset ∅)
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    · refine (ncard_noSubHospital_partial n Y hY).trans ?_
      obtain ⟨z, hz⟩ := noSubHospital_nonempty n Z (hYne.mono hYZ)
      exact Nat.one_le_iff_ne_zero.mpr
        (Set.ncard_ne_zero_of_mem hz ((Set.toFinite Z).subset
          ((noSubHospital n).choose_subset Z)))

theorem noSub_sizeMonotone : (oneHospital n (noSubHospital n)).SizeMonotone :=
  ⟨oneHospital_doctors_sizeMonotone n _, fun _ => noSubHospital_sizeMonotone n⟩

theorem noSub_stable : (oneHospital n (noSubHospital n)).Stable {none} := by
  classical
  refine oneHospital_stable_none n _ ?_ ?_
  · change noSubHospitalFun n {none} = {none}
    unfold noSubHospitalFun
    have : ¬ small n ⊆ {none} := fun h => by
      have := h ⟨0, rfl⟩; simp at this
    simp [this]
  · rintro Z ⟨z, hz⟩ hnZ
    by_cases hfull : small n ⊆ insert none Z
    · refine ⟨some 0, ?_, ?_⟩
      · rcases hfull ⟨0, rfl⟩ with h | h
        · exact absurd h (by simp)
        · exact h
      · change some 0 ∉ noSubHospitalFun n (insert none Z)
        unfold noSubHospitalFun
        simp only [hfull, (Set.mem_insert _ _), ↓reduceIte]
        rintro (h | ⟨-, h⟩)
        · simp at h
        · exact h rfl
    · refine ⟨z, hz, ?_⟩
      change z ∉ noSubHospitalFun n (insert none Z)
      unfold noSubHospitalFun
      simp only [hfull, (Set.mem_insert _ _), ↓reduceIte]
      intro h
      rw [Set.mem_singleton_iff] at h
      exact hnZ (h ▸ hz)

theorem noSub_indRational : (oneHospital n (noSubHospital n)).IndRational (small n) := by
  classical
  rw [oneHospital_indRational_iff]
  change noSubHospitalFun n (small n) = small n
  unfold noSubHospitalFun
  simp only [subset_rfl, (none_not_mem_small n), ↓reduceIte]

/-- So substitutability fails as soon as `n ≥ 2`, and the size bound cannot hold
without it, even for stable outcomes. -/
theorem noSub_not_substitutable (hn : 2 ≤ n) :
    ¬ (oneHospital n (noSubHospital n)).Substitutable := by
  intro hsub
  have h := Market.Stable.ncard_le_two_mul _ hsub (noSub_sizeMonotone n)
    (noSub_stable n) (noSub_indRational n)
  rw [ncard_small, ncard_none] at h
  omega

end Failures

end MathEconLibTest.Matching.StableSize
