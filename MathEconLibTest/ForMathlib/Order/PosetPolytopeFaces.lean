/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.ForMathlib.Order.PosetPolytopeFaces
import MathEconLibTest.ForMathlib.Order.PosetPolytopes

/-!
# The cap-face falsifier on three elements

The poset `a, b < c` with `a, b` incomparable is realized by the subsets
`{0}`, `{1}`, `{0, 1}` of `Fin 2`. It contains no copy of the five-point poset
of Hibi and Li, so its order and chain polytopes are unimodularly equivalent.
Stanley's transfer map still sends the cap face `x c = 1` to a non-convex set:
both unit vectors `e a` and `e b` lie in the image and their midpoint does not.
On the five-point poset itself the criterion fails at the middle element.
-/

namespace MathEconLibTest.Order.PosetPolytopeFaces

open MathEconLib.Order MathEconLibTest.Order.PosetPolytopes

/-- The three subsets that realize the poset. -/
def veeSets : Finset (Finset (Fin 2)) :=
  {{0}, {1}, {0, 1}}

/-- The three-element poset `a, b < c`, ordered by inclusion. -/
abbrev Vee : Type := {s : Finset (Fin 2) // s ∈ veeSets}

/-- The first minimal element. -/
def Vee.a : Vee := ⟨{0}, by decide⟩
/-- The second minimal element. -/
def Vee.b : Vee := ⟨{1}, by decide⟩
/-- The top element. -/
def Vee.c : Vee := ⟨{0, 1}, by decide⟩

theorem Vee.a_not_le_b : ¬ Vee.a ≤ Vee.b := by decide

theorem Vee.b_not_le_a : ¬ Vee.b ≤ Vee.a := by decide

theorem Vee.a_lt_c : Vee.a < Vee.c :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Vee.b_lt_c : Vee.b < Vee.c :=
  lt_of_le_of_ne (by decide) (by decide)

/-- The cap face `x c = 1` is exposed, and its image is not convex. -/
example : IsExposed ℝ (orderPolytope Vee) (capFace Vee.c) ∧
    ¬ Convex ℝ (orderToChain '' capFace Vee.c) :=
  ⟨isExposed_capFace Vee.c,
    not_convex_image_capFace Vee.a_not_le_b Vee.b_not_le_a Vee.a_lt_c Vee.b_lt_c⟩

/-- Both unit vectors are images of points of the cap face. -/
example : unitVec Vee.a ∈ orderToChain '' capFace Vee.c ∧
    unitVec Vee.b ∈ orderToChain '' capFace Vee.c :=
  ⟨⟨upIndicator Vee.a, mem_capFace_iff.2 ⟨upIndicator_mem_orderPolytope _,
      upIndicator_apply_of_le Vee.a_lt_c.le⟩, orderToChain_upIndicator _⟩,
    ⟨upIndicator Vee.b, mem_capFace_iff.2 ⟨upIndicator_mem_orderPolytope _,
      upIndicator_apply_of_le Vee.b_lt_c.le⟩, orderToChain_upIndicator _⟩⟩

/-- So the transfer map does not carry every exposed face to a face. -/
example : ¬ ∀ F, IsExposed ℝ (orderPolytope Vee) F →
    IsExposed ℝ (chainPolytope Vee) (orderToChain '' F) := fun h =>
  not_convex_image_capFace Vee.a_not_le_b Vee.b_not_le_a Vee.a_lt_c Vee.b_lt_c
    ((h _ (isExposed_capFace Vee.c)).convex convex_chainPolytope)

/-- The same failure on the five-point poset, at its middle element. -/
example : ¬ Convex ℝ (orderToChain '' capFace Bowtie.c) :=
  not_convex_image_capFace Bowtie.a_not_le_b Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c

/-- Through the criterion, some principal ideal of the five-point poset is not
a chain. -/
example : ¬ ∀ p : Bowtie, IsChain (· ≤ ·) (Set.Iic p) := fun h =>
  not_convex_image_capFace Bowtie.a_not_le_b Bowtie.b_not_le_a Bowtie.a_lt_c Bowtie.b_lt_c
    ((isExposed_image_orderToChain_iff.2 h _ (isExposed_capFace Bowtie.c)).convex
      convex_chainPolytope)

end MathEconLibTest.Order.PosetPolytopeFaces
