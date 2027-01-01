/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueCover

/-!
# Funding supports for pairs of simultaneous losses

Record the reports funding each node. If two reports cannot fund all
nodes, no node can be funded under only two reports, since its support
must meet every other support. Thus each node consumes at least three
report slots. Counting slots also bounds larger alphabets.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I : Type*} [Fintype I] {m K : ℕ}

/-- Any cover of all shocks of size at most two covers a largest such
shock. The funding supports of every pair of nodes meet, and each report
appears in the support of at most K nodes. -/
theorem pair_supports (O : Fin m → Finset I)
    (ho : ∀ l, Fintype.card I - K ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l)) :
    min 2 (Fintype.card I) ≤ K ∧ ∃ X : I → Finset (Fin m),
      (∀ l, (Finset.univ.filter fun i => l ∈ X i).card ≤ K) ∧
      ∀ i j, ∃ a ∈ X i, a ∈ X j := by
  classical
  have cap (l : Fin m) : (O l)ᶜ.card ≤ K := by
    rw [Finset.card_compl]
    have := ho l
    omega
  constructor
  · have hn : min 2 (Fintype.card I) ≤ (Finset.univ : Finset I).card :=
      (min_le_right _ _).trans_eq Finset.card_univ.symm
    obtain ⟨D, _, hD⟩ := Finset.exists_subset_card_eq hn
    obtain ⟨l, hl⟩ := cover D (hD.trans_le (min_le_left _ _))
    have sub : D ⊆ (O l)ᶜ := fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hl hi)
    exact hD.symm.trans_le ((Finset.card_le_card sub).trans (cap l))
  · let X := fun i => Finset.univ.filter fun l => i ∈ (O l)ᶜ
    have mem (i : I) (l : Fin m) : l ∈ X i ↔ i ∈ (O l)ᶜ := by simp [X]
    refine ⟨X, fun l => ?_, fun i j => ?_⟩
    · simpa only [mem, Finset.filter_mem_eq_inter, Finset.univ_inter] using! cap l
    · obtain ⟨l, h⟩ := cover {i, j} Finset.card_le_two
      exact ⟨l, (mem i l).mpr (Finset.mem_compl.mpr (Finset.disjoint_left.mp h (by simp))),
        (mem j l).mpr (Finset.mem_compl.mpr (Finset.disjoint_left.mp h (by simp)))⟩

/-- A set of reports provides at most K funded slots per report, counted
with multiplicity over all nodes. -/
theorem report_hits_le (X : I → Finset (Fin m))
    (load : ∀ l, (Finset.univ.filter fun i => l ∈ X i).card ≤ K)
    (T : Finset (Fin m)) :
    (∑ i, (X i ∩ T).card) ≤ T.card * K := by
  calc
    _ = ∑ i, ∑ l ∈ T, if l ∈ X i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    _ = ∑ l ∈ T, ∑ i, if l ∈ X i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _l ∈ T, K := by
      apply Finset.sum_le_sum
      intro l _
      rw [← Finset.card_filter]
      exact load l
    _ = _ := by simp

/-- When the network has more than twice the budget in nodes, each support
contains at least three reports. Their combined capacity must accommodate
those three appearances per node. -/
theorem report_triples (X : I → Finset (Fin m))
    (load : ∀ l, (Finset.univ.filter fun i => l ∈ X i).card ≤ K)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j) (hn : 2 * K < Fintype.card I) :
    (∀ i, 3 ≤ (X i).card) ∧ 3 * Fintype.card I ≤ m * K := by
  have three (i : I) : 3 ≤ (X i).card := by
    by_contra! h
    have bound : Fintype.card I ≤ 2 * K := by
      calc
        _ = ∑ _j : I, 1 := Fintype.card_eq_sum_ones
        _ ≤ ∑ j, (X j ∩ X i).card := by
          apply Finset.sum_le_sum
          intro j _
          obtain ⟨a, ha, ha'⟩ := share j i
          exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, ha'⟩⟩
        _ ≤ (X i).card * K := report_hits_le X load _
        _ ≤ _ := Nat.mul_le_mul_right K (by omega)
    exact hn.not_ge bound
  refine ⟨three, ?_⟩
  calc
    _ = ∑ _i : I, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (X i).card := Finset.sum_le_sum fun i _ => three i
    _ ≤ m * K := by simpa using report_hits_le X load Finset.univ

/-- Assign the actual nodes injectively to slots in a possibly larger design.
Each slot lists the messages that fund it. If each pair of slots shares a
message, including a slot paired with itself, every shock of size at most
two is covered. Discarding unused slots can only reduce each message's load. -/
theorem report_cover_of_slots (I : Type*) [Fintype I] {S : Type*} [Fintype S] {m K : ℕ}
    (hm : 0 < m) (P : S → Finset (Fin m)) (size : Fintype.card I ≤ Fintype.card S)
    (common : ∀ i j, ∃ l, l ∈ P i ∧ l ∈ P j)
    (load : ∀ l, (Finset.univ.filter fun i => l ∈ P i).card ≤ K) :
    ∃ O : Fin m → Finset I, (∀ l, Fintype.card I - K ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let F (l : Fin m) := Finset.univ.filter fun i => l ∈ P (f i)
  refine ⟨fun l => (F l)ᶜ, fun l => ?_, fun D hD => ?_⟩
  · rw [Finset.card_compl]
    apply Nat.sub_le_sub_left
    refine le_trans ?_ (load l)
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · exact f.injective.injOn
  · have pair (i j : I) : ∃ l, i ∈ F l ∧ j ∈ F l := by
      obtain ⟨l, hi, hj⟩ := common (f i) (f j)
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have h : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
    rcases h with h | h | h
    · rw [Finset.card_eq_zero.mp h]
      exact ⟨⟨0, hm⟩, by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      obtain ⟨l, hi, _⟩ := pair i i
      exact ⟨l, by simp [hi]⟩
    · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp h
      obtain ⟨l, hi, hj⟩ := pair i j
      exact ⟨l, by simp [hi, hj]⟩

end MathEconLib.Examples.Choice.InterbankClearing
