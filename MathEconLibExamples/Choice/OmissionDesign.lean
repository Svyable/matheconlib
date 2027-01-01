/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueCover
import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Sum

/-!
# A second extra report for simultaneous losses

With k + 2 reports we can spend k - 1 reports on disjoint blocks, then
use three reports for the pairs of a triangle of disjoint groups. A shock
hitting every block has at most one affected node left for the triangle.
Rounding the group sizes separately allows odd omission budgets.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

private theorem image_size {I : Type*} [DecidableEq I] {n : ℕ} (f : Fin n → I)
    (hf : Function.Injective f) : (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private theorem separate_images {I X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq I]
    {f : X → I} {g : Y → I} (h : ∀ i j, f i ≠ g j) :
    Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  exact h i j hj.symm

private theorem triangle_avoid {I : Type*} [DecidableEq I] {A B C D R : Finset I}
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ra : Disjoint R A) (rb : Disjoint R B) (rc : Disjoint R C)
    (small : (D \ R).card ≤ 1) :
    Disjoint D (A ∪ B) ∨ Disjoint D (A ∪ C) ∨ Disjoint D (B ∪ C) := by
  have hit {U : Finset I} (hu : Disjoint R U) (hh : ¬Disjoint D U) :
      ∃ x ∈ D \ R, x ∈ U := by
    obtain ⟨x, hx, hxU⟩ := Finset.not_disjoint_iff.mp hh
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => Finset.disjoint_left.mp hu h hxU⟩, hxU⟩
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := hit (Finset.disjoint_union_right.mpr ⟨ra, rb⟩) h.1
  obtain ⟨y, hy, hy'⟩ := hit (Finset.disjoint_union_right.mpr ⟨ra, rc⟩) h.2.1
  obtain ⟨z, hz, hz'⟩ := hit (Finset.disjoint_union_right.mpr ⟨rb, rc⟩) h.2.2
  rw [← Finset.card_le_one.mp small x hx y hy] at hy'
  rw [← Finset.card_le_one.mp small x hx z hz] at hz'
  rcases Finset.mem_union.mp hx' with ha | hb
  · exact (Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨ab, ac⟩) ha) hz'
  · exact (Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨ab.symm, bc⟩) hb) hy'

variable {I L : Type*} [Fintype I] [Fintype L]

/-- With two more reports than possible losses, use disjoint blocks and
a final triangle. Each report omits at least d nodes. For every shock
of size at most k some report avoids all affected nodes. -/
theorem triangle_omission_design {k d : ℕ} (hk : 0 < k) (hL : Fintype.card L = k + 2)
    (size : (2 * k + 1) * d ≤ 2 * Fintype.card I) :
    ∃ O : L → Finset I, (∀ l, d ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ k → ∃ l, Disjoint D (O l) := by
  classical
  obtain _ | j := k
  · omega
  let labels : L ≃ Fin j ⊕ Fin 3 := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hL])
  obtain ⟨e⟩ : Nonempty (((Fin j × Fin d) ⊕
      Fin ((d + 1) / 2) ⊕ Fin ((d + 1) / 2) ⊕ Fin (d / 2)) ↪ I) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one, Nat.one_mul] at size
    omega
  let block (l : Fin j) (t : Fin d) := e (.inl (l, t))
  let a (t : Fin ((d + 1) / 2)) := e (.inr (.inl t))
  let b (t : Fin ((d + 1) / 2)) := e (.inr (.inr (.inl t)))
  let c (t : Fin (d / 2)) := e (.inr (.inr (.inr t)))
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let C := Finset.univ.image c
  have ab : Disjoint A B := separate_images fun _ _ h => nomatch e.injective h
  have ac : Disjoint A C := separate_images fun _ _ h => nomatch e.injective h
  have bc : Disjoint B C := separate_images fun _ _ h => nomatch e.injective h
  let O : Fin j ⊕ Fin 3 → Finset I := Sum.elim (fun l => Finset.univ.image (block l))
    (fun t => if t = 0 then A ∪ B else if t = 1 then A ∪ C else B ∪ C)
  refine ⟨O ∘ labels, fun l => ?_, fun D hD => ?_⟩
  · change d ≤ (O (labels l)).card
    cases labels l with
    | inl i =>
      exact (image_size (block i) fun _ _ h =>
        congrArg Prod.snd (Sum.inl.inj (e.injective h))).ge
    | inr t =>
      have ha : A.card = (d + 1) / 2 :=
        image_size a fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))
      have hb : B.card = (d + 1) / 2 :=
        image_size b fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (e.injective h)))
      have hc : C.card = d / 2 :=
        image_size c fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (e.injective h)))
      simp only [O, Sum.elim_inr]
      split
      · rw [Finset.card_union_of_disjoint ab]; omega
      split
      · rw [Finset.card_union_of_disjoint ac]; omega
      · rw [Finset.card_union_of_disjoint bc]; omega
  · by_contra! hbad
    have bad (l : Fin j ⊕ Fin 3) : ¬Disjoint D (O l) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hbad (labels.symm l)
    have pick (i : Fin j) : ∃ t, block i t ∈ D := by
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp (bad (.inl i))
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx'
      exact ⟨t, hx⟩
    choose t ht using pick
    let f (i : Fin j) := block i (t i)
    let R := Finset.univ.image f
    have hr : R.card = j := image_size f fun _ _ h =>
      congrArg Prod.fst (Sum.inl.inj (e.injective h))
    have sub : R ⊆ D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ht i
    have ra : Disjoint R A := separate_images fun _ _ h => nomatch e.injective h
    have rb : Disjoint R B := separate_images fun _ _ h => nomatch e.injective h
    have rc : Disjoint R C := separate_images fun _ _ h => nomatch e.injective h
    have small : (D \ R).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset sub, hr]
      omega
    rcases triangle_avoid ab ac bc ra rb rc small with h | h | h
    · exact bad (.inr 0) h
    · exact bad (.inr 1) h
    · exact bad (.inr 2) h

end MathEconLib.Examples.Choice.InterbankClearing
