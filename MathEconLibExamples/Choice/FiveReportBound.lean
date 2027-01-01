/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.PairSupports

/-!
# A lower bound for rescue with five possible reports

Give each node the set of reports under which it is fully funded. Every
two nodes must share a report. We prove that with only five reports some
report must fund at least five ninths of all nodes. The argument counts
incidences with integer weights. If one weighting is too cheap at a node,
that node forces a new pair of reports which every other node must hit.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I : Type*} [Fintype I]

private def charge (s : Finset (Fin 5)) (a : Fin 5) : ℕ :=
  if a ∈ s then 1 else 0

private theorem total_charge (X : I → Finset (Fin 5)) {K : ℕ}
    (cap : ∀ a, (∑ i, charge (X i) a) ≤ K) :
    (∑ i, (X i).card) ≤ 5 * K := by
  have load (l : Fin 5) : (Finset.univ.filter fun i => l ∈ X i).card ≤ K := by
    rw [Finset.card_filter]
    exact cap l
  simpa using report_hits_le X load Finset.univ

private theorem cheap_node (w : I → ℕ) (p : ℕ)
    (h : (∑ i, w i) < Fintype.card I * p) : ∃ i, w i < p := by
  by_contra! hf
  exact (not_le_of_gt h) (calc
    _ = ∑ _i : I, p := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hf i)

omit [Fintype I] in
private theorem shared_pair {X : I → Finset (Fin 5)}
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    {a b : Fin 5} {i : I} (h : X i = {a, b}) (j : I) : a ∈ X j ∨ b ∈ X j := by
  obtain ⟨l, hl, hl'⟩ := share i j
  simp only [h, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact Or.inl hl'
  · exact Or.inr hl'

private theorem cheap_pair {X : I → Finset (Fin 5)} {K : ℕ}
    (cap : ∀ a, (∑ i, charge (X i) a) ≤ K)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    (small : 9 * K < 5 * Fintype.card I) :
    (∀ i, 2 ≤ (X i).card) ∧ ∃ i, (X i).card = 2 := by
  have lb (i : I) : 2 ≤ (X i).card := by
    by_contra! h
    obtain ⟨a, ha, _⟩ := share i i
    have mem (j : I) : a ∈ X j := by
      obtain ⟨b, hb, hb'⟩ := share i j
      have he := Finset.card_le_one.mp (show (X i).card ≤ 1 by omega) a ha b hb
      exact he.symm ▸ hb'
    have hc := cap a
    simp [charge, mem] at hc
    omega
  obtain ⟨i, hi⟩ := cheap_node (fun i => (X i).card) 3 (by
    have := total_charge X cap
    omega)
  exact ⟨lb, i, le_antisymm (by omega) (lb i)⟩

private theorem two_pairs {X : I → Finset (Fin 5)} {K : ℕ}
    (cap : ∀ a, (∑ i, charge (X i) a) ≤ K)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    (small : 9 * K < 5 * Fintype.card I) (lb : ∀ i, 2 ≤ (X i).card)
    {i : I} (h : (X i).card = 2) :
    ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j, a ∈ X j ∨ b ∈ X j) ∧ (∀ j, a ∈ X j ∨ c ∈ X j) := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
  have hit := shared_pair share he
  obtain ⟨j, hj⟩ := cheap_node (fun j => (X j).card + charge (X j) a + charge (X j) b) 4 (by
    simp only [Finset.sum_add_distrib]
    have := total_charge X cap
    have := cap a
    have := cap b
    omega)
  have hhit := hit j
  have hcard := lb j
  unfold charge at hj
  have htwo : (X j).card = 2 := by split_ifs at hj <;> grind
  obtain ⟨u, v, huv, hsub⟩ := Finset.card_eq_two.mp htwo
  have meet := shared_pair share hsub
  have hn : ¬(a ∈ X j ∧ b ∈ X j) := by
    rintro ⟨ha, hb⟩
    rw [ite_eq_left ha, ite_eq_left hb] at hj
    omega
  simp only [hsub, Finset.mem_insert, Finset.mem_singleton] at hhit hn
  rcases hhit with (rfl | rfl) | (rfl | rfl)
  · exact ⟨_, _, _, hab, huv, by grind, hit, meet⟩
  · exact ⟨_, _, _, hab, huv.symm, by grind, hit, fun j => (meet j).symm⟩
  · exact ⟨_, _, _, hab.symm, huv, by grind, fun j => (hit j).symm, meet⟩
  · exact ⟨_, _, _, hab.symm, huv.symm, by grind, fun j => (hit j).symm, fun j => (meet j).symm⟩

private theorem third_pair {X : I → Finset (Fin 5)} {K : ℕ}
    (cap : ∀ a, (∑ i, charge (X i) a) ≤ K)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j)
    (small : 9 * K < 5 * Fintype.card I) (lb : ∀ i, 2 ≤ (X i).card)
    {a b c : Fin 5} (hbc : b ≠ c)
    (hitB : ∀ i, a ∈ X i ∨ b ∈ X i) (hitC : ∀ i, a ∈ X i ∨ c ∈ X i) :
    ∃ d, d ≠ b ∧ d ≠ c ∧ ∀ i, a ∈ X i ∨ d ∈ X i := by
  have hA := cap a
  have hB := cap b
  have hC := cap c
  -- The total weight of these five messages is nine.
  obtain ⟨i, hi⟩ := cheap_node (fun i =>
      (X i).card + 2 * charge (X i) a + charge (X i) b + charge (X i) c) 5 (by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := total_charge X cap
    omega)
  have hiB := hitB i
  have hiC := hitC i
  have hl := lb i
  unfold charge at hi
  have ht : (X i).card = 2 := by grind
  by_cases ha : a ∈ X i
  · obtain ⟨u, v, _, hv⟩ := Finset.card_eq_two.mp ht
    have hit := shared_pair share hv
    have hn : b ∉ X i ∧ c ∉ X i := by grind
    simp only [hv, Finset.mem_insert, Finset.mem_singleton] at ha hn
    rcases ha with rfl | rfl
    · exact ⟨v, by grind, by grind, hit⟩
    · exact ⟨u, by grind, by grind, fun j => (hit j).symm⟩
  · have htri : X i = {b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (hiB.resolve_left ha) (Finset.singleton_subset_iff.mpr
          (hiC.resolve_left ha))
      · simp [ht, hbc]
    obtain ⟨j, hj⟩ := cheap_node (fun j => charge (X j) a + charge (X j) b + charge (X j) c)
      2 (by simp only [Finset.sum_add_distrib]; omega)
    have := hitB j
    have := hitC j
    have := shared_pair share htri j
    unfold charge at hj
    grind

private theorem funding_count (X : I → Finset (Fin 5)) {K : ℕ}
    (cap : ∀ a, (∑ i, charge (X i) a) ≤ K)
    (share : ∀ i j, ∃ a ∈ X i, a ∈ X j) :
    5 * Fintype.card I ≤ 9 * K := by
  by_contra! small
  obtain ⟨lb, i, hi⟩ := cheap_pair cap share small
  obtain ⟨a, b, c, _, _, hbc, hitB, hitC⟩ := two_pairs cap share small lb hi
  obtain ⟨d, hdb, hdc, hitD⟩ := third_pair cap share small lb hbc hitB hitC
  have := cap a
  have := cap b
  have := cap c
  have := cap d
  obtain ⟨x, hx⟩ := cheap_node (fun j =>
      2 * charge (X j) a + charge (X j) b + charge (X j) c + charge (X j) d) 3 (by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega)
  have hxB := hitB x
  have hxC := hitC x
  have hxD := hitD x
  unfold charge at hx
  have outside : b ∉ X x ∧ c ∉ X x ∧ d ∉ X x := by grind
  obtain ⟨y, hy⟩ := cheap_node (fun j => (X j).card + 2 * charge (X j) a) 4 (by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := total_charge X cap
    omega)
  have := lb y
  unfold charge at hy
  have ha : a ∉ X y := by grind
  have hb := (hitB y).resolve_left ha
  have hc := (hitC y).resolve_left ha
  have hd := (hitD y).resolve_left ha
  -- The common report e is a fourth distinct member of X y.
  obtain ⟨e, he, he'⟩ := share x y
  have sub : ({e, d, b, c} : Finset (Fin 5)) ⊆ X y := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨he', hd, hb, hc⟩
  have hn : e ∉ ({d, b, c} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  have hc4 : ({e, d, b, c} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem hn]
    simp [hdb, hdc, hbc]
  have := Finset.card_le_card sub
  omega

/-- Every five-report cover of all pairs funds at least five ninths of
the network under some report. Repeated reports and empty groups are allowed. -/
theorem five_report_bound (O : Fin 5 → Finset I) {K : ℕ}
    (ho : ∀ l, Fintype.card I - K ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ 2 → ∃ l, Disjoint D (O l)) :
    5 * Fintype.card I ≤ 9 * K := by
  obtain ⟨_, X, load, share⟩ := pair_supports O ho cover
  apply funding_count X _ share
  intro l
  unfold charge
  rw [← Finset.card_filter]
  exact load l

end MathEconLib.Examples.Choice.InterbankClearing
