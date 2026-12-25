/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Sven Hardy Benson
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Prefix-balanced picking sequences

A picking sequence assigns each position to an agent. In a sequence satisfying `IsPrefixBalanced`,
the numbers of turns of any two agents differ by at most one on every prefix. After discarding the
first turn of agent `j`, each remaining turn of `j` can be paired with a distinct turn of agent `i`
at or before it. This pairing permits comparisons of the goods chosen by greedy agents.

## References

Georgios Amanatidis, Haris Aziz, Georgios Birmpas, Aris Filos-Ratsikas, Bo Li, Hervé Moulin,
Alexandros A. Voudouris, and Xiaowei Wu (2023), *Fair division of indivisible goods: Recent
progress and open questions*, Section 3.1. [arXiv:2208.08782](https://arxiv.org/abs/2208.08782).

## Tags

picking sequence, prefix balance, fair division
-/

@[expose] public section

namespace MathEconLib.FairDivision

/-- A picking sequence is prefix-balanced if, through each position `t`, any agent `j` has at
most one more turn than any agent `i`. -/
def IsPrefixBalanced {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I) : Prop :=
  ∀ (t : Fin m) (i j : I), (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = j)).card ≤
    (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = i)).card + 1

/-- If more than `k` elements of `s` are at most `t`, then the element at zero-based index `k`
in increasing order is at most `t`. -/
private theorem orderEmbOfFin_le_of_lt_card_filter {α : Type*} [LinearOrder α]
    (s : Finset α) (k : Fin s.card) (t : α) (hk : (k : ℕ) < (s.filter (· ≤ t)).card) :
    s.orderEmbOfFin rfl k ≤ t := by
  let e := s.orderEmbOfFin rfl
  change e k ≤ t
  by_contra hkt
  have hsub : s.filter (· ≤ t) ⊆ (Finset.Iio k).map e.toEmbedding := by
    intro a ha
    obtain ⟨ha, hat⟩ := Finset.mem_filter.1 ha
    have harange : a ∈ Set.range e := by simpa [e] using ha
    obtain ⟨l, rfl⟩ := harange
    exact Finset.mem_map_of_mem _
      (Finset.mem_Iio.2 (e.lt_iff_lt.1 (hat.trans_lt (lt_of_not_ge hkt))))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Fin.card_Iio] at hc
  exact (not_lt_of_ge hc) hk

/-- If `j` has a turn in a prefix-balanced sequence, all but one of its turns can be paired
injectively with turns of `i` that come no later. -/
theorem IsPrefixBalanced.exists_injOn_turn_le {m : ℕ} {I : Type*} [DecidableEq I]
    {turn : Fin m → I} (h : IsPrefixBalanced turn) (i j : I) (hne : ∃ t, turn t = j) :
    ∃ t₀ : Fin m, turn t₀ = j ∧ ∃ f : Fin m → Fin m,
      (∀ t, turn t = j → t ≠ t₀ → turn (f t) = i ∧ f t ≤ t) ∧
      Set.InjOn f {t | turn t = j ∧ t ≠ t₀} := by
  let picks (a : I) := Finset.univ.filter fun t ↦ turn t = a
  let turnsThrough (a : I) (t : Fin m) := (picks a).filter (· ≤ t)
  have mem_picks (a : I) (t : Fin m) : t ∈ picks a ↔ turn t = a := by simp [picks]
  have mem_turnsThrough (a : I) (s t : Fin m) : s ∈ turnsThrough a t ↔ s ≤ t ∧ turn s = a := by
    simp [turnsThrough, picks, and_comm]
  have hj : (picks j).Nonempty := by simpa only [Finset.Nonempty, mem_picks] using hne
  let t₀ := (picks j).min' hj
  have ht₀ : turn t₀ = j := (mem_picks j t₀).1 (Finset.min'_mem _ _)
  refine ⟨t₀, ht₀, ?_⟩
  have hone_lt_card {t : Fin m} (ht : turn t = j ∧ t ≠ t₀) : 1 < (turnsThrough j t).card := by
    have ht₀t : t₀ ≤ t := Finset.min'_le _ _ ((mem_picks j t).2 ht.1)
    exact Finset.one_lt_card_iff.2
      ⟨t, t₀, (mem_turnsThrough j t t).2 ⟨le_rfl, ht.1⟩,
        (mem_turnsThrough j t₀ t).2 ⟨ht₀t, ht₀⟩, ht.2⟩
  -- The second turn of `j` is matched to the first turn of `i`, and so on.
  let rank (t : Fin m) := (turnsThrough j t).card - 2
  have hrank {t : Fin m} (ht : turn t = j ∧ t ≠ t₀) : rank t < (turnsThrough i t).card := by
    have hbal : (turnsThrough j t).card ≤ (turnsThrough i t).card + 1 := by
      simpa only [turnsThrough, picks, Finset.filter_filter, and_comm] using h t i j
    have htcard := hone_lt_card ht
    dsimp only [rank]
    omega
  have hmono : StrictMonoOn rank {t | turn t = j ∧ t ≠ t₀} := by
    intro s hs t ht hst
    have hsub : turnsThrough j s ⊆ turnsThrough j t := by
      intro u hu
      obtain ⟨hus, huj⟩ := (mem_turnsThrough j u s).1 hu
      exact (mem_turnsThrough j u t).2 ⟨hus.trans hst.le, huj⟩
    have hssub : turnsThrough j s ⊂ turnsThrough j t := (Finset.ssubset_iff_of_subset hsub).2
      ⟨t, (mem_turnsThrough j t t).2 ⟨le_rfl, ht.1⟩,
        fun h ↦ hst.not_ge ((mem_turnsThrough j t s).1 h).1⟩
    have hcard := Finset.card_lt_card hssub
    have hscard := hone_lt_card hs
    dsimp only [rank]
    omega
  let k (t : Fin m) (ht : turn t = j ∧ t ≠ t₀) : Fin (picks i).card :=
    ⟨rank t, (hrank ht).trans_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  let e := (picks i).orderEmbOfFin rfl
  refine ⟨fun t ↦ if ht : turn t = j ∧ t ≠ t₀ then e (k t ht) else t, ?_, ?_⟩
  · intro t ht hne
    have ht' := And.intro ht hne
    simp only [dite_eq_left ht']
    exact ⟨(mem_picks i _).1 (Finset.orderEmbOfFin_mem _ _ _),
      orderEmbOfFin_le_of_lt_card_filter _ _ _ (hrank ht')⟩
  · intro s hs t ht hst
    change turn s = j ∧ s ≠ t₀ at hs
    change turn t = j ∧ t ≠ t₀ at ht
    have heq : e (k s hs) = e (k t ht) := by
      simpa only [dite_eq_left hs, dite_eq_left ht] using hst
    exact hmono.injOn hs ht (congrArg Fin.val (e.injective heq))


/-- The number of turns assigned to an agent in the first `t` positions.
In particular the empty prefix has count zero. -/
def prefixTurnCount {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I)
    (a : I) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ (s : ℕ) < t ∧ turn s = a).card

/-- The largest excess of `j`'s turn count over `i`'s through any prefix, including the empty
prefix. The subtraction is truncated at zero. -/
def prefixDeficit {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I)
    (i j : I) : ℕ :=
  ((Finset.range (m+1)).image fun t ↦ prefixTurnCount turn j t - prefixTurnCount turn i t).max'
    (by exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩⟩)

/-- A budget bounds the maximal deficit precisely when it bounds every prefix. -/
theorem prefixDeficit_le_iff {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I)
    (i j : I) (k : ℕ) :
    prefixDeficit turn i j ≤ k ↔
      ∀ t ≤ m, prefixTurnCount turn j t ≤ prefixTurnCount turn i t + k := by
  unfold prefixDeficit
  constructor
  · intro h t ht
    have hm : prefixTurnCount turn j t - prefixTurnCount turn i t ∈
        (Finset.range (m+1)).image
          (fun t ↦ prefixTurnCount turn j t - prefixTurnCount turn i t) :=
      Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
    have hle := (Finset.le_max' _ _ hm).trans h
    omega
  · intro h
    set S := (Finset.range (m+1)).image
      (fun t ↦ prefixTurnCount turn j t - prefixTurnCount turn i t) with hS
    have hne : S.Nonempty := by
      rw [hS]
      exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩⟩
    have hmem : S.max' hne ∈ S := Finset.max'_mem _ _
    change S.max' hne ∈ (Finset.range (m+1)).image
      (fun t ↦ prefixTurnCount turn j t - prefixTurnCount turn i t) at hmem
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hmem
    change S.max' hne ≤ k
    have h' := h t (by have := Finset.mem_range.mp ht; omega)
    omega

/-- A prefix attaining the maximum exists even for the empty schedule. -/
theorem exists_prefixDeficit_eq {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I)
    (i j : I) :
    ∃ t ≤ m, prefixTurnCount turn j t - prefixTurnCount turn i t = prefixDeficit turn i j := by
  have hmem : prefixDeficit turn i j ∈ (Finset.range (m+1)).image
      (fun t ↦ prefixTurnCount turn j t - prefixTurnCount turn i t) := by
    unfold prefixDeficit
    exact Finset.max'_mem _ _
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hmem
  exact ⟨t, by have := Finset.mem_range.mp ht; omega, he⟩

/-- For any nonnegative removal budget, the prefix count test supplies a chronological
injection after dropping the earliest turns of the envied agent. This is the all-budget
version of Bo Cowgill's one-removal rank pairing above. -/
theorem exists_drop_injOn_turn_le {m : ℕ} {I : Type*} [DecidableEq I]
    {turn : Fin m → I} {i j : I} {k : ℕ} (h : prefixDeficit turn i j ≤ k) :
    ∃ R ⊆ (Finset.univ.filter fun t ↦ turn t = j), R.card ≤ k ∧
      ∃ f : Fin m → Fin m,
        (∀ t ∈ (Finset.univ.filter fun t ↦ turn t = j) \ R, turn (f t) = i ∧ f t ≤ t) ∧
        Set.InjOn f ↑((Finset.univ.filter fun t ↦ turn t = j) \ R) := by
  let picks (a : I) := Finset.univ.filter fun t ↦ turn t = a
  let through (a : I) (t : Fin m) := (picks a).filter (· ≤ t)
  have memPicks (a : I) (t : Fin m) : t ∈ picks a ↔ turn t = a := by simp [picks]
  have memThrough (a : I) (s t : Fin m) : s ∈ through a t ↔ s ≤ t ∧ turn s = a := by
    simp [through, picks, and_comm]
  have countThrough (a : I) (t : Fin m) :
      (through a t).card = prefixTurnCount turn a ((t : ℕ)+1) := by
    unfold prefixTurnCount
    congr 1
    ext s
    rw [memThrough, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact and_congr (by change (s : ℕ) ≤ (t : ℕ) ↔ _; omega) Iff.rfl
  let rank (t : Fin m) := (through j t).card
  have posRank {t : Fin m} (ht : turn t = j) : 0 < rank t :=
    Finset.card_pos.mpr ⟨t, (memThrough j t t).mpr ⟨le_rfl, ht⟩⟩
  have rankMono : StrictMonoOn rank {t | turn t = j} := by
    intro s hs t ht hst
    have hsub : through j s ⊆ through j t := by
      intro u hu
      obtain ⟨hus, huj⟩ := (memThrough j u s).mp hu
      exact (memThrough j u t).mpr ⟨hus.trans hst.le, huj⟩
    have hssub : through j s ⊂ through j t := (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨t, (memThrough j t t).mpr ⟨le_rfl, ht⟩,
       fun ht' ↦ hst.not_ge ((memThrough j t s).mp ht').1⟩
    exact Finset.card_lt_card hssub
  let R := (picks j).filter fun t ↦ rank t ≤ k
  have hR : R ⊆ picks j := Finset.filter_subset _ _
  have hRcard : R.card ≤ k := by
    have hh : R.card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ rank t - 1)
        (fun t ht ↦ ?_) (fun a ha b hb he ↦ ?_)
      · have ht' := Finset.mem_filter.mp ht
        have hp := posRank ((memPicks j t).mp ht'.1)
        apply Finset.mem_range.mpr
        change rank t - 1 < k
        omega
      · have ha' := (memPicks j a).mp (Finset.mem_filter.mp ha).1
        have hb' := (memPicks j b).mp (Finset.mem_filter.mp hb).1
        have hpa := posRank ha'
        have hpb := posRank hb'
        change rank a - 1 = rank b - 1 at he
        exact rankMono.injOn ha' hb' (by omega)
    simpa using hh
  have memKeep (t : Fin m) : t ∈ picks j \ R ↔ turn t = j ∧ k < rank t := by
    constructor
    · intro ht
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp ht
      refine ⟨(memPicks j t).mp hp, ?_⟩
      exact lt_of_not_ge (fun hle ↦ hn (Finset.mem_filter.mpr ⟨hp, hle⟩))
    · rintro ⟨ht, hlt⟩
      exact Finset.mem_sdiff.mpr ⟨(memPicks j t).mpr ht,
        fun hR' ↦ hlt.not_ge (Finset.mem_filter.mp hR').2⟩
  have hrank {t : Fin m} (ht : t ∈ picks j \ R) :
      rank t - (k+1) < (through i t).card := by
    have hb := (prefixDeficit_le_iff turn i j k).mp h ((t:ℕ)+1) (by omega)
    rw [← countThrough j, ← countThrough i] at hb
    have hkeep := (memKeep t).mp ht
    dsimp [rank] at *
    omega
  let idx (t : Fin m) (ht : t ∈ picks j \ R) : Fin (picks i).card :=
    ⟨rank t - (k+1), (hrank ht).trans_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  let e := (picks i).orderEmbOfFin rfl
  let f : Fin m → Fin m := fun t ↦ if ht : t ∈ picks j \ R then e (idx t ht) else t
  refine ⟨R, hR, hRcard, f, ?_, ?_⟩
  · intro t ht
    change t ∈ picks j \ R at ht
    simp only [f, dite_eq_left ht]
    exact ⟨(memPicks i _).mp (Finset.orderEmbOfFin_mem _ _ _),
      orderEmbOfFin_le_of_lt_card_filter _ _ _ (hrank ht)⟩
  · intro s hs t ht he
    change s ∈ picks j \ R at hs
    change t ∈ picks j \ R at ht
    have he' : e (idx s hs) = e (idx t ht) := by
      simpa only [f, dite_eq_left hs, dite_eq_left ht] using he
    have he'' := congrArg Fin.val (e.injective he')
    have hs' := (memKeep s).mp hs
    have ht' := (memKeep t).mp ht
    exact rankMono.injOn hs'.1 ht'.1 (by dsimp [idx] at he''; omega)

end MathEconLib.FairDivision
