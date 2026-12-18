/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Set.Card

/-!
# Challenge: stable outcomes are at least half as large

In a many-to-many matching market with contracts (Hatfield–Kominers 2017) where every
agent's choice function satisfies substitutes and the law of aggregate demand, an
outcome `A` that no single contract blocks satisfies `|Y| + |A ∩ Y| ≤ 2 |A|` for every
individually rational outcome `Y`. The bound is tight, and neither condition on choice
functions can be dropped. This extends Gutin, Neary and Yeo (2025, arXiv:2505.24637),
Theorems 1 and 3 of v1, from one-to-one matching to matching with contracts.

Definitions are self-contained and use only Mathlib.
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
  sorry

/-- **Size bound for stable outcomes** in a finite market. -/
theorem stable_size_bound {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard := by
  sorry

/-- **Factor two**: a stable outcome has at least half as many contracts as any
individually rational outcome. -/
theorem stable_ncard_le_two_mul {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    Y.ncard ≤ 2 * A.ncard := by
  sorry

/-- **Difference form**: `|Y \ A| ≤ 2 |A \ Y|`. -/
theorem stable_ncard_sdiff_le {B : Type u} {S : Type v} {X : Type w} [Finite X]
    (M : Market B S X) (hsub : M.Substitutable) (hlad : M.LawOfAggregateDemand)
    {A Y : Set X} (hA : M.Stable A) (hYir : M.IndRational Y) :
    (Y \ A).ncard ≤ 2 * (A \ Y).ncard := by
  sorry

/-- **Tightness**: equality holds in a finite one-to-one market. -/
theorem size_bound_tight :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.Substitutable ∧ M.LawOfAggregateDemand ∧ M.Stable A ∧ M.IndRational Y ∧
        A.Nonempty ∧ Y.ncard + (A ∩ Y).ncard = 2 * A.ncard := by
  sorry

/-- **The law of aggregate demand cannot be dropped**: with substitutes alone the
ratio `|Y| / |A|` is unbounded, even for stable `A`. -/
theorem aggregateDemand_necessary (k : ℕ) :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.Substitutable ∧ M.Stable A ∧ M.IndRational Y ∧ A.Nonempty ∧
        k * A.ncard < Y.ncard := by
  sorry

/-- **Substitutes cannot be dropped**: with the law of aggregate demand alone the
ratio `|Y| / |A|` is unbounded, even for stable `A`. -/
theorem substitutes_necessary (k : ℕ) :
    ∃ (B S X : Type) (_ : Finite X) (M : Market B S X) (A Y : Set X),
      M.LawOfAggregateDemand ∧ M.Stable A ∧ M.IndRational Y ∧ A.Nonempty ∧
        k * A.ncard < Y.ncard := by
  sorry

end StableSize
