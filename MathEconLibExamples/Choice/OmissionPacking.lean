/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueCover

/-!
# Packing omissions when there are two more reports than losses

A loss can defeat two reports at once, but no loss can defeat three.
Any two pairs defeated this way must share a report. These pairs have a
common center or lie in a triangle. Counting disjoint omissions outside
the center, or double-counting outside the triangle, gives the bound.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

section

variable {I L : Type*}

private theorem meets_triangle [DecidableEq L] {a b c : L}
    (hne : a ≠ b) (hne' : b ≠ c) (hne'' : a ≠ c)
    {W : Finset L} (h : W.card = 2) (hab : ∃ l ∈ W, l ∈ ({a, b} : Finset L))
    (hbc : ∃ l ∈ W, l ∈ ({b, c} : Finset L)) (hac : ∃ l ∈ W, l ∈ ({a, c} : Finset L)) :
    W ⊆ ({a, b, c} : Finset L) := by
  obtain ⟨u, v, _, hw⟩ := Finset.card_eq_two.mp h
  obtain ⟨x, hx, hx'⟩ := hab
  obtain ⟨y, hy, hy'⟩ := hbc
  obtain ⟨z, hz, hz'⟩ := hac
  intro l hl
  simp only [hw, Finset.mem_insert, Finset.mem_singleton] at hx hx' hy hy' hz hz' hl ⊢
  grind

private theorem pairs_in_triangle [Nonempty L] (S : I → Finset L)
    (meet : ∀ i j, (S i).card = 2 → (S j).card = 2 → ∃ l ∈ S i, l ∈ S j)
    (noCenter : ∀ a, ∃ i, (S i).card = 2 ∧ a ∉ S i) :
    ∃ T : Finset L, T.card ≤ 3 ∧ ∀ i, (S i).card = 2 → S i ⊆ T := by
  classical
  obtain ⟨w⟩ := ‹Nonempty L›
  obtain ⟨x, hx, _⟩ := noCenter w
  obtain ⟨a, b, hab, ex⟩ := Finset.card_eq_two.mp hx
  obtain ⟨y, hy, hay⟩ := noCenter a
  obtain ⟨z, hz, hbz⟩ := noCenter b
  obtain ⟨c, hcy, hcz⟩ := meet y z hy hz
  have hby : b ∈ S y := by
    obtain ⟨j, hj, h⟩ := meet x y hx hy
    simp only [ex, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (hay h).elim
    · exact h
  have haz : a ∈ S z := by
    obtain ⟨j, hj, h⟩ := meet x z hx hz
    simp only [ex, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h
    · exact (hbz h).elim
  have hac : a ≠ c := fun e => hay (e.symm ▸ hcy)
  have hbc : b ≠ c := fun e => hbz (e.symm ▸ hcz)
  have ey : S y = {b, c} := (Finset.eq_of_subset_of_card_le (s := {b, c}) (t := S y)
    (Finset.insert_subset_iff.mpr ⟨hby, Finset.singleton_subset_iff.mpr hcy⟩)
    (by rw [hy, Finset.card_pair hbc])).symm
  have ez : S z = {a, c} := (Finset.eq_of_subset_of_card_le (s := {a, c}) (t := S z)
    (Finset.insert_subset_iff.mpr ⟨haz, Finset.singleton_subset_iff.mpr hcz⟩)
    (by rw [hz, Finset.card_pair hac])).symm
  refine ⟨{a, b, c}, ?_, fun i hi => meets_triangle hab hbc hac hi ?_ ?_ ?_⟩
  · exact (Finset.card_insert_le a {b, c}).trans (by rw [Finset.card_pair hbc])
  · rw [← ex]
    exact meet i x hi hx
  · rw [← ey]
    exact meet i y hi hy
  · rw [← ez]
    exact meet i z hi hz

private theorem double_count_sets [Fintype L] [DecidableEq L] [Nonempty L] (S : I → Finset L)
    {k : ℕ} (hL : Fintype.card L = k + 2)
    (small : ∀ i, (S i).card ≤ 2)
    (meet : ∀ i j, (S i).card = 2 → (S j).card = 2 → ∃ l ∈ S i, l ∈ S j) :
    ∃ A B : Finset L, 2 * k + 1 ≤ A.card + B.card ∧
      ∀ i, (S i ∩ A).card + (S i ∩ B).card ≤ 2 := by
  have bound (i : I) (A : Finset L) : (S i ∩ A).card ≤ (S i).card :=
    Finset.card_le_card Finset.inter_subset_left
  by_cases hc : ∃ a, ∀ i, (S i).card = 2 → a ∈ S i
  · obtain ⟨a, ha⟩ := hc
    let T : Finset L := {a}ᶜ
    refine ⟨T, T, ?_, fun i => ?_⟩
    · simp only [T, Finset.card_compl, Finset.card_singleton]
      omega
    have hi := small i
    have hb := bound i T
    by_cases he : (S i).card = 2
    · have hsub : S i ∩ T ⊆ (S i).erase a := by
        intro l hl
        simpa [T, and_comm] using hl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (ha i he)] at hle
      omega
    · omega
  · push Not at hc
    obtain ⟨T, hT, hs⟩ := pairs_in_triangle S meet hc
    refine ⟨Finset.univ, Tᶜ, ?_, fun i => ?_⟩
    · rw [Finset.card_univ, Finset.card_compl]
      omega
    rw [Finset.inter_univ]
    have hi := small i
    have hb := bound i Tᶜ
    by_cases he : (S i).card = 2
    · have hnil : S i ∩ Tᶜ = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        have h := Finset.mem_inter.mp hl
        exact Finset.mem_compl.mp h.2 (hs i he h.1)
      rw [hnil, Finset.card_empty]
      omega
    · omega

variable [Fintype I]

private theorem incidence_lower_bound [DecidableEq L] (O : L → Finset I)
    (S : I → Finset L) (hs : ∀ i l, l ∈ S i ↔ i ∈ O l)
    {d : ℕ} (ho : ∀ l, d ≤ (O l).card) (A : Finset L) :
    A.card * d ≤ ∑ i, (S i ∩ A).card := by
  classical
  calc
    _ = ∑ _l ∈ A, d := by simp
    _ ≤ ∑ l ∈ A, (O l).card := Finset.sum_le_sum fun l _ => ho l
    _ = ∑ l ∈ A, ∑ i : I, if i ∈ O l then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter]
      congr 1
      ext l
      simp [hs, and_comm]

end

variable {I L : Type*} [Fintype I] [Fintype L]

/-- When there are two more reports than possible simultaneous losses,
omitting at least d nodes under every report needs at least (k + 1/2)d
nodes. This includes the cases k = 0 and zero savings. -/
theorem second_omission_bound (O : L → Finset I) {k d : ℕ} (hL : Fintype.card L = k + 2)
    (ho : ∀ l, d ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ k → ∃ l, Disjoint D (O l)) :
    (2 * k + 1) * d ≤ 2 * Fintype.card I := by
  classical
  by_cases hd : d = 0
  · simp [hd]
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  choose pick hp using fun l => Finset.card_pos.mp ((Nat.pos_of_ne_zero hd).trans_le (ho l))
  -- Extend a partial shock by one omitted node from each surviving report.
  have defeated (D : Finset I) (T : Finset L) (h : ∀ l ∈ T, ∃ i ∈ D, i ∈ O l) :
      T.card ≤ D.card + 1 := by
    by_contra! hbad
    let E := D ∪ Tᶜ.image pick
    have hE : E.card ≤ k := by
      have h1 := Finset.card_union_le D (Tᶜ.image pick)
      have h2 : (Tᶜ.image pick).card ≤ Tᶜ.card := Finset.card_image_le
      rw [Finset.card_compl] at h2
      have h3 := Finset.card_le_univ T
      unfold E
      omega
    obtain ⟨l, hl⟩ := cover E hE
    by_cases ht : l ∈ T
    · obtain ⟨i, hi, hi'⟩ := h l ht
      exact Finset.disjoint_left.mp hl (Finset.mem_union_left _ hi) hi'
    · exact Finset.disjoint_left.mp hl
        (Finset.mem_union_right _ (Finset.mem_image_of_mem pick (Finset.mem_compl.mpr ht))) (hp l)
  let S (i : I) := Finset.univ.filter fun l => i ∈ O l
  have hs (i : I) (l : L) : l ∈ S i ↔ i ∈ O l := by simp [S]
  have small (i : I) : (S i).card ≤ 2 := by
    have h := defeated {i} (S i) fun l hl => ⟨i, by simp, (hs i l).mp hl⟩
    simpa using h
  have meet (i j : I) (hi : (S i).card = 2) (hj : (S j).card = 2) :
      ∃ l ∈ S i, l ∈ S j := by
    apply Finset.not_disjoint_iff.mp
    intro hdisj
    have h : (S i ∪ S j).card ≤ ({i, j} : Finset I).card + 1 := by
      apply defeated
      intro l hl
      rcases Finset.mem_union.mp hl with hl | hl
      · exact ⟨i, by simp, (hs i l).mp hl⟩
      · exact ⟨j, by simp, (hs j l).mp hl⟩
    rw [Finset.card_union_of_disjoint hdisj, hi, hj] at h
    have h' := Finset.card_insert_le i {j}
    rw [Finset.card_singleton] at h'
    omega
  obtain ⟨A, B, hsize, huse⟩ := double_count_sets S hL small meet
  calc
    _ ≤ (A.card + B.card) * d := Nat.mul_le_mul_right _ hsize
    _ = A.card * d + B.card * d := Nat.add_mul _ _ _
    _ ≤ (∑ i, (S i ∩ A).card) + ∑ i, (S i ∩ B).card :=
      Nat.add_le_add (incidence_lower_bound O S hs ho A) (incidence_lower_bound O S hs ho B)
    _ ≤ ∑ _i : I, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => huse i
    _ = _ := by simp [Nat.mul_comm]

end MathEconLib.Examples.Choice.InterbankClearing
