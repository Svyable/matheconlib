/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairSupports
import Mathlib.Data.Finset.Powerset

/-!
# The rounding obstruction with seven reports

At budget 3q + 1 the incidence bound leaves room for 7q + 2 nodes.
At that size all but at most one support must be triples, with at most q
copies of each triple. Two distinct triples sharing a pair force a more
frequent pair, formed by their two remaining points. Applying this to a
most frequent pair bounds the number of triples containing any pair by q.
Counting their pairs rules out the extra node.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I : Type*} [Fintype I] {X : I → Finset (Fin 7)} {q : ℕ}

private def frequency (X : I → Finset (Fin 7)) (P : Finset (Fin 7)) : ℕ :=
  ∑ i, if P ⊆ X i then 1 else 0

private def triplesAt (X : I → Finset (Fin 7)) (P : Finset (Fin 7)) : ℕ :=
  ∑ i, if (X i).card = 3 ∧ P ⊆ X i then 1 else 0

private def exceptions (X : I → Finset (Fin 7)) : ℕ :=
  ∑ i, if (X i).card = 3 then 0 else 1

private theorem few_exceptions
    (large : 7 * q + 2 ≤ Fintype.card I) (lb : ∀ i, 3 ≤ (X i).card)
    (total : (∑ i, (X i).card) ≤ 7 * (3 * q + 1)) : exceptions X ≤ 1 := by
  have h : 3 * Fintype.card I + exceptions X ≤ ∑ i, (X i).card := by
    rw [Nat.mul_comm, show Fintype.card I * 3 = ∑ _i : I, 3 by simp, exceptions,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have := lb i
    split <;> omega
  omega

private theorem force_pair
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    (hits : ∀ T : Finset (Fin 7), (∑ i, (X i ∩ T).card) ≤ T.card * (3 * q + 1))
    (large : 7 * q + 2 ≤ Fintype.card I) {P : Finset (Fin 7)} (hp : P.card = 2)
    (many : q < triplesAt X P) :
    ∃ Q : Finset (Fin 7), Q.card = 2 ∧ q + frequency X P ≤ frequency X Q := by
  have existsT : ∃ i, (X i).card = 3 ∧ P ⊆ X i := by
    by_contra h
    have zero (i : I) : ¬ ((X i).card = 3 ∧ P ⊆ X i) := fun hi => h ⟨i, hi⟩
    simp [triplesAt, zero] at many
  obtain ⟨i, hi, hpi⟩ := existsT
  have different : ∃ j, (X j).card = 3 ∧ P ⊆ X j ∧ X j ≠ X i := by
    by_contra h
    have bound : Fintype.card I + 2 * triplesAt X P ≤ ∑ j, (X j ∩ X i).card := by
      unfold triplesAt
      have hcard : Fintype.card I = ∑ _j : I, 1 := by simp
      rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      split
      · next hj =>
        have he : X j = X i := by
          by_contra neq
          exact h ⟨j, hj.1, hj.2, neq⟩
        rw [he, Finset.inter_self, hi]
        decide
      · obtain ⟨a, ha, ha'⟩ := share j i
        exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, ha'⟩⟩
    have cap := hits (X i)
    rw [hi] at cap
    omega
  obtain ⟨j, hj, hpj, hne⟩ := different
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (X i \ P).card = 1 by
    rw [Finset.card_sdiff_of_subset hpi, hp, hi])
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (X j \ P).card = 1 by
    rw [Finset.card_sdiff_of_subset hpj, hp, hj])
  have hab : a ≠ b := by
    rintro rfl
    apply hne
    calc
      X j = (X j \ P) ∪ P := (Finset.sdiff_union_of_subset hpj).symm
      _ = (X i \ P) ∪ P := by rw [ha, hb]
      _ = X i := Finset.sdiff_union_of_subset hpi
  refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
  have count : Fintype.card I + frequency X P ≤
      (∑ k, (X k ∩ P).card) + frequency X {a, b} := by
    unfold frequency
    rw [show Fintype.card I = ∑ _k : I, 1 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    split
    · next hk =>
      rw [Finset.inter_eq_right.mpr hk, hp]
      omega
    · by_cases h : 0 < (X k ∩ P).card
      · omega
      have last (t : I) (z : Fin 7) (hd : X t \ P = {z}) : z ∈ X k := by
        obtain ⟨l, hl, hl'⟩ := share t k
        have hn : l ∉ P := fun hm =>
          h (Finset.card_pos.mpr ⟨l, Finset.mem_inter.mpr ⟨hl', hm⟩⟩)
        have hm := Finset.mem_sdiff.mpr ⟨hl, hn⟩
        rw [hd, Finset.mem_singleton] at hm
        exact hm ▸ hl'
      have sub : ({a, b} : Finset (Fin 7)) ⊆ X k :=
        Finset.insert_subset (last i a ha) (Finset.singleton_subset_iff.mpr (last j b hb))
      rw [ite_eq_left sub]
      omega
  have cap := hits P
  rw [hp] at cap
  omega

private theorem triples_limited (hq : 0 < q)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    (hits : ∀ T : Finset (Fin 7), (∑ i, (X i ∩ T).card) ≤ T.card * (3 * q + 1))
    (large : 7 * q + 2 ≤ Fintype.card I) (few : exceptions X ≤ 1)
    {P : Finset (Fin 7)} (hp : P.card = 2) : triplesAt X P ≤ q := by
  by_contra! many
  let pairs := (Finset.univ : Finset (Fin 7)).powersetCard 2
  have mem (T : Finset (Fin 7)) (ht : T.card = 2) : T ∈ pairs :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
  obtain ⟨M, hm, maxM⟩ := Finset.exists_max_image pairs (frequency X) ⟨P, mem P hp⟩
  obtain ⟨Q, hq', rise⟩ := force_pair share hits large hp many
  have above : triplesAt X P ≤ frequency X P := by
    unfold triplesAt frequency
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> grind
  have below : frequency X M ≤ triplesAt X M + exceptions X := by
    unfold frequency triplesAt exceptions
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> grind
  have := maxM Q (mem _ hq')
  obtain ⟨T, ht, more⟩ := force_pair share hits large (Finset.mem_powersetCard.mp hm).2
    (show q < triplesAt X M by omega)
  have := maxM T (mem _ ht)
  omega

private theorem count_pairs
    (bound : ∀ P : Finset (Fin 7), P.card = 2 → triplesAt X P ≤ q) :
    Fintype.card I ≤ 7 * q + exceptions X := by
  let pairs := (Finset.univ : Finset (Fin 7)).powersetCard 2
  have count : pairs.card = 21 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have per_node (i : I) :
      (∑ P ∈ pairs, if (X i).card = 3 ∧ P ⊆ X i then 1 else 0) +
        3 * (if (X i).card = 3 then 0 else 1) = 3 := by
    by_cases h : (X i).card = 3
    · have he : (pairs.filter fun P => P ⊆ X i) = (X i).powersetCard 2 := by
        ext P
        simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, and_comm]
      simp only [h, true_and, ↓reduceIte, mul_zero, add_zero, ← Finset.card_filter, he,
        Finset.card_powersetCard]
      decide
    · simp [h]
  have upper : (∑ P ∈ pairs, triplesAt X P) ≤ 21 * q := by
    calc
      _ ≤ ∑ _P ∈ pairs, q :=
        Finset.sum_le_sum fun P hp => bound P (Finset.mem_powersetCard.mp hp).2
      _ = _ := by simp [count]
  have total : (∑ P ∈ pairs, triplesAt X P) + 3 * exceptions X = Fintype.card I * 3 := by
    unfold triplesAt exceptions
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [per_node, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- Seven reports with funding cap K cover at most seven nodes per
three units, plus the square of the remaining number of units. -/
theorem seven_report_bound (O : Fin 7 → Finset I) {K : ℕ}
    (ho : ∀ l, Fintype.card I - K ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l)) :
    Fintype.card I ≤ 7 * (K / 3) + (K % 3) * (K % 3) := by
  obtain ⟨pair, X, load, share⟩ := pair_supports O ho cover
  have rem : K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2 := by omega
  by_contra! bad
  have hn : 2 * K < Fintype.card I := by
    rcases rem with h | h | h <;> rw [h] at bad <;> omega
  obtain ⟨lb, cap⟩ := report_triples X load share hn
  have one : K % 3 = 1 := by
    rcases rem with h | h | h <;> rw [h] at bad <;> omega
  rw [one] at bad
  let q := K / 3
  have hq : 0 < q := by omega
  have large : 7 * q + 2 ≤ Fintype.card I := by omega
  have hits := report_hits_le X load
  rw [show K = 3 * q + 1 by omega] at hits
  have few := few_exceptions large lb (by simpa using hits Finset.univ)
  have := count_pairs (X := X) (q := q) fun _ hp => triples_limited hq share hits large few hp
  omega

end MathEconLib.Examples.Choice.InterbankClearing
