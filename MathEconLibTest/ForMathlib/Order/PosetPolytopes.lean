/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.ForMathlib.Order.PosetPolytopes

/-!
# Objective transport and its falsifiers on the five-point poset of Hibi and Li

The poset `a, b < c < g, h` (with `a, b` incomparable and `g, h` incomparable)
controls when Stanley's order and chain polytopes are unimodularly equivalent
(Hibi and Li 2016). It is realized here inside the subsets of `Fin 4`:
`a = {0}`, `b = {1}`, `c = {0, 1}`, `g = {0, 1, 2}`, `h = {0, 1, 3}`.

The checked applications prove every hypothesis of the falsifiers for this
poset and apply them: a chamber-linear welfare map reports `2` where the exact
transported welfare is at most `1` (and attains `1` at the same profile), and
no affine map agrees with the transfer map on the order polytope.
-/

namespace MathEconLibTest.Order.PosetPolytopes

open MathEconLib.Order

/-- The five subsets that realize the poset. -/
def bowtieSets : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 3}}

/-- The five-point poset `a, b < c < g, h`, ordered by inclusion. -/
abbrev Bowtie : Type := {s : Finset (Fin 4) // s ∈ bowtieSets}

/-- The first minimal element. -/
def Bowtie.a : Bowtie := ⟨{0}, by decide⟩
/-- The second minimal element. -/
def Bowtie.b : Bowtie := ⟨{1}, by decide⟩
/-- The middle element. -/
def Bowtie.c : Bowtie := ⟨{0, 1}, by decide⟩
/-- The first maximal element. -/
def Bowtie.g : Bowtie := ⟨{0, 1, 2}, by decide⟩
/-- The second maximal element. -/
def Bowtie.h : Bowtie := ⟨{0, 1, 3}, by decide⟩

theorem Bowtie.b_not_le_a : ¬ Bowtie.b ≤ Bowtie.a := by decide

theorem Bowtie.a_not_le_b : ¬ Bowtie.a ≤ Bowtie.b := by decide

theorem Bowtie.g_not_le_h : ¬ Bowtie.g ≤ Bowtie.h := by decide

theorem Bowtie.h_not_le_g : ¬ Bowtie.h ≤ Bowtie.g := by decide

theorem Bowtie.a_lt_c : Bowtie.a < Bowtie.c :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.b_lt_c : Bowtie.b < Bowtie.c :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.c_lt_g : Bowtie.c < Bowtie.g :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.c_lt_h : Bowtie.c < Bowtie.h :=
  lt_of_le_of_ne (by decide) (by decide)

/-- `c` is the least common upper bound of `a` and `b`. -/
theorem Bowtie.join (q : Bowtie) (ha : Bowtie.a ≤ q) (hb : Bowtie.b ≤ q) :
    Bowtie.c ≤ q := by
  have hunion : ({0, 1} : Finset (Fin 4)) = {0} ∪ {1} := by decide
  change ({0, 1} : Finset (Fin 4)) ⊆ q.val
  rw [hunion]
  exact Finset.union_subset ha hb

/-- The chamber that takes `a` as the lower maximum at `c` and `c` at `g, h`. -/
def bowtieChamber (p : Bowtie) : Option Bowtie :=
  if p = Bowtie.c then some Bowtie.a
  else if p = Bowtie.g ∨ p = Bowtie.h then some Bowtie.c
  else none

theorem bowtieChamber_isChamber : IsChamber bowtieChamber := by
  intro p q hp
  unfold bowtieChamber at hp
  by_cases h1 : p = Bowtie.c
  · rw [ite_eq_left h1] at hp
    cases Option.some.inj hp
    rw [h1]
    exact Bowtie.a_lt_c
  · rw [ite_eq_right h1] at hp
    by_cases h2 : p = Bowtie.g ∨ p = Bowtie.h
    · rw [ite_eq_left h2] at hp
      cases Option.some.inj hp
      rcases h2 with rfl | rfl
      · exact Bowtie.c_lt_g
      · exact Bowtie.c_lt_h
    · rw [ite_eq_right h2] at hp
      cases hp

theorem bowtieChamber_c : bowtieChamber Bowtie.c = some Bowtie.a := by
  simp [bowtieChamber]

/-- Checked application of `chamber_overstates_welfare` on the poset of Hibi and
Li: the chamber welfare map reports `2`, exact transported welfare is at most
`1`, and it attains `1` at the same profile. -/
example :
    chamberTransfer bowtieChamber (upIndicator Bowtie.b) Bowtie.b +
        chamberTransfer bowtieChamber (upIndicator Bowtie.b) Bowtie.c = 2 ∧
      (∀ x ∈ orderPolytope Bowtie, orderToChain x Bowtie.b + orderToChain x Bowtie.c ≤ 1) ∧
      orderToChain (upIndicator Bowtie.b) Bowtie.b +
        orderToChain (upIndicator Bowtie.b) Bowtie.c = 1 := by
  obtain ⟨_, h2, _, h4⟩ := chamber_overstates_welfare Bowtie.b_not_le_a Bowtie.b_lt_c
    bowtieChamber_isChamber bowtieChamber_c
  exact ⟨h2, h4, orderToChain_upIndicator_welfare Bowtie.b_lt_c⟩

/-- Checked application of `not_exists_affine_eq_orderToChain`: on the poset of
Hibi and Li, Stanley's transfer map agrees with no affine map on the order
polytope. -/
example : ¬ ∃ L : (Bowtie → ℝ) →ᵃ[ℝ] (Bowtie → ℝ),
    ∀ x ∈ orderPolytope Bowtie, L x = orderToChain x :=
  not_exists_affine_eq_orderToChain Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c Bowtie.join

/-- Checked application of exact objective transport: on the poset of Hibi and
Li, the transported welfare `y b + y c` has the same value set as on the chain
polytope, so its order-polytope maximizers are exactly the preimages of the
chain-polytope maximizers. -/
example :
    (fun x : Bowtie → ℝ => orderToChain x Bowtie.b + orderToChain x Bowtie.c) ''
        orderPolytope Bowtie =
      (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) '' chainPolytope Bowtie :=
  image_comp_orderToChain (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c)

example (x : Bowtie → ℝ) :
    IsMaxOn (fun x : Bowtie → ℝ => orderToChain x Bowtie.b + orderToChain x Bowtie.c)
        (orderPolytope Bowtie) x ↔
      IsMaxOn (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) (chainPolytope Bowtie)
        (orderToChain x) :=
  isMaxOn_comp_orderToChain_iff (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) x

/-- Stanley's transfer theorem on the poset of Hibi and Li. -/
example : Set.BijOn orderToChain (orderPolytope Bowtie) (chainPolytope Bowtie) :=
  orderToChain_bijOn

/-- Concavity of transported welfare with nonnegative weights. -/
example : ConcaveOn ℝ Set.univ
    (weightedTransfer (fun p : Bowtie => if p = Bowtie.c then (1 : ℝ) else 0)) :=
  concaveOn_weightedTransfer _ (by
    intro p
    dsimp only
    split_ifs <;> norm_num)

end MathEconLibTest.Order.PosetPolytopes
