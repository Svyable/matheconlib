/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.FairDivision.EFX
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Compressing additive valuations

Partition the residues of several multiples of the weight vector into boxes.
Two multiples in the same box give a nearly proportional integer decrement.
The error across a comparison is smaller than one scaled unit, even when the
bundles overlap. Iterating preserves all integer rankings, including ties.
-/

@[expose] public section

namespace MathEconLib.FairDivision

variable {G : Type*} [Fintype G]

private theorem bucket_error {x y N : ℤ} (hN : 0 < N) (h : x / N = y / N) :
    -N < x - y ∧ x - y < N := by
  have hx := Int.ediv_mul_le x hN.ne'
  have hy := Int.ediv_mul_le y hN.ne'
  have hx' := Int.lt_ediv_add_one_mul_self x hN
  have hy' := Int.lt_ediv_add_one_mul_self y hN
  rw [h] at hx hx'
  rw [add_mul, one_mul] at hx' hy'
  omega

private theorem approximate (w : G → ℤ) (d : ℕ) (hd : 0 < d)
    (N : ℤ) (hN : N = 2 * (d ^ Fintype.card G : ℕ)) :
    ∃ (q : ℤ) (z : G → ℤ), 0 < q ∧ 2 * q ≤ N ∧ ∀ g,
      -N < d * N * z g - d * (N - q) * w g ∧
      d * N * z g - d * (N - q) * w g < N := by
  classical
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hp : 0 < d ^ Fintype.card G := pow_pos hd _
  have hpos : 0 < N := by omega
  let K := Fin (d ^ Fintype.card G + 1)
  let x (k : K) (g : G) := (d : ℤ) * ((k.val * w g) % N)
  have bounds (k : K) (g : G) : 0 ≤ x k g / N ∧ x k g / N < d := by
    constructor
    · exact Int.ediv_nonneg (mul_nonneg hd'.le (Int.emod_nonneg _ hpos.ne')) hpos.le
    · exact (Int.ediv_lt_iff_lt_mul hpos).mpr
        (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ hpos) hd')
  let box (k : K) (g : G) : Fin d :=
    ⟨(x k g / N).toNat, (Int.toNat_lt (bounds k g).1).mpr (bounds k g).2⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    simp [K])
  wlog h : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hab)
  refine ⟨(a.val : ℤ) - b.val, fun g ↦ w g - (a.val * w g / N - b.val * w g / N),
    ?_, ?_, ?_⟩
  · exact sub_pos.mpr (Int.ofNat_lt.mpr h)
  · have ha : a.val < d ^ Fintype.card G + 1 := a.isLt
    omega
  intro g
  have hb : x a g / N = x b g / N := by
    have ht : (x a g / N).toNat = (x b g / N).toNat := congrArg Fin.val (congrFun he g)
    have := (bounds a g).1
    have := (bounds b g).1
    omega
  have iden : (d : ℤ) * N * (w g - (a.val * w g / N - b.val * w g / N)) -
      d * (N - ((a.val : ℤ) - b.val)) * w g = x a g - x b g := by
    unfold x
    rw [Int.emod_def, Int.emod_def]
    ring
  rw [iden]
  exact bucket_error hpos hb

private theorem comparison_error {w z : G → ℤ} {C L N : ℤ} (hN : 0 < N)
    (he : ∀ g, -N < C * z g - L * w g ∧ C * z g - L * w g < N)
    (s t : Finset G) :
    C * ((∑ g ∈ s, z g) - ∑ g ∈ t, z g) -
      L * ((∑ g ∈ s, w g) - ∑ g ∈ t, w g) ≤ Fintype.card G * N := by
  classical
  let e (g : G) := C * z g - L * w g
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun g ↦ (if g ∈ s then e g else 0) - (if g ∈ t then e g else 0)) N (by
      intro g _
      have hg := he g
      unfold e
      split_ifs <;> omega)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter, Finset.card_univ, nsmul_eq_mul] at h
  unfold e at h
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith only [h]

private theorem compare_iff {w z : G → ℤ} {C L N : ℤ} (hN : 0 < N)
    (hL : (Fintype.card G : ℤ) * N < L) (hC : L ≤ C)
    (he : ∀ g, -N < C * z g - L * w g ∧ C * z g - L * w g < N)
    (s t : Finset G) :
    (∑ g ∈ s, w g) < ∑ g ∈ t, w g ↔ (∑ g ∈ s, z g) < ∑ g ∈ t, z g := by
  have hl : 0 < L := lt_of_le_of_lt (mul_nonneg (Int.natCast_nonneg _) hN.le) hL
  constructor
  · intro h
    by_contra! hn
    have hw := mul_le_mul_of_nonneg_left (show (∑ g ∈ s, w g) - ∑ g ∈ t, w g ≤ -1 by
      omega) hl.le
    have hz := mul_nonneg (hl.le.trans hC) (sub_nonneg.mpr hn)
    linarith only [hw, hz, comparison_error hN he s t, hL]
  · intro h
    by_contra! hn
    have hz := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (∑ g ∈ t, z g) - ∑ g ∈ s, z g by
      omega) (hl.le.trans hC)
    have hw := mul_nonneg hl.le (sub_nonneg.mpr hn)
    linarith only [hw, hz, comparison_error hN he t s, hL, hC]

/-- A strict upper bound for the compressed weight of each of `m` goods. -/
def weightLimit (m : ℕ) : ℕ := 2 * (2 * m + 1) ^ (m - 1)

private theorem shrink (w : G → ℤ) (M : ℕ) (hw : ∀ g, w g ≤ M)
    (hm : weightLimit (Fintype.card G) ≤ M) :
    ∃ z : G → ℤ, (∀ g, z g < M) ∧ ∀ s t : Finset G,
      (∑ g ∈ s, w g) < ∑ g ∈ t, w g ↔ (∑ g ∈ s, z g) < ∑ g ∈ t, z g := by
  let m := Fintype.card G
  let d := 2 * m + 1
  let N : ℤ := 2 * (d ^ m : ℕ)
  have hd : 0 < d := Nat.succ_pos _
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hN : 0 < N := mul_pos (by decide) (Int.natCast_pos.mpr (pow_pos hd m))
  have hM : N ≤ (d : ℤ) * M := by
    change weightLimit m ≤ M at hm
    unfold weightLimit at hm
    change 2 * d ^ (m - 1) ≤ M at hm
    have hpow : d ^ m ≤ d ^ (m - 1 + 1) :=
      Nat.pow_le_pow_right hd (by omega)
    rw [pow_succ] at hpow
    have hn : 2 * d ^ m ≤ d * M := by
      calc
        _ ≤ 2 * (d ^ (m - 1) * d) := Nat.mul_le_mul_left _ hpow
        _ = d * (2 * d ^ (m - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    unfold N
    exact_mod_cast hn
  obtain ⟨q, z, hq, hq', he⟩ := approximate w d hd N rfl
  have hL : (Fintype.card G : ℤ) * N < d * (N - q) := by
    have hdv : (d : ℤ) = 2 * (Fintype.card G : ℤ) + 1 := by simp [d, m]
    rw [hdv]
    linarith only [hN, hq', mul_le_mul_of_nonneg_left hq' (Int.natCast_nonneg (Fintype.card G))]
  have hC := mul_le_mul_of_nonneg_left (sub_le_self N hq.le) hd'.le
  refine ⟨z, ?_, compare_iff hN hL hC he⟩
  intro g
  apply lt_of_mul_lt_mul_left _ (mul_pos hd' hN).le
  have hl := mul_nonneg hd'.le (show 0 ≤ N - q by omega)
  have h1 := mul_le_mul_of_nonneg_left (hw g) hl
  have h2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ q by omega)
    (mul_nonneg hd'.le (Int.natCast_nonneg M))
  linarith only [h1, h2, hM, (he g).2]

/-- Every nonnegative integer valuation has a small integer representation of its
entire bundle ranking. This preserves indifference and zero-valued goods as well. -/
theorem compress (w : G → ℕ) :
    ∃ z : G → ℕ, (∀ g, z g < weightLimit (Fintype.card G)) ∧ ∀ s t : Finset G,
      (∑ g ∈ s, w g) < ∑ g ∈ t, w g ↔ (∑ g ∈ s, z g) < ∑ g ∈ t, z g := by
  classical
  let P (M : ℕ) := ∃ u : G → ℕ, (∀ g, u g ≤ M) ∧ ∀ s t : Finset G,
    (∑ g ∈ s, w g) < ∑ g ∈ t, w g ↔ (∑ g ∈ s, u g) < ∑ g ∈ t, u g
  have hex : ∃ M, P M :=
    ⟨Finset.univ.sup w, w, fun g ↦ Finset.le_sup (Finset.mem_univ g), fun _ _ ↦ Iff.rfl⟩
  obtain ⟨u, hu, he⟩ := Nat.find_spec hex
  refine ⟨u, fun g ↦ lt_of_le_of_lt (hu g) ?_, he⟩
  by_contra! hm
  obtain ⟨z, hz, hr⟩ := shrink (fun g ↦ (u g : ℤ)) (Nat.find hex)
    (fun i ↦ Int.ofNat_le.mpr (hu i)) hm
  have hn (i : G) : 0 ≤ z i := by
    have h := (hr {i} ∅).not.mp
    simpa using h
  have hpos : 0 < Nat.find hex := by
    have := hz g
    have := hn g
    omega
  have hsmall : P (Nat.find hex - 1) := by
    refine ⟨fun i ↦ (z i).toNat, fun i ↦ ?_, fun s t ↦ (he s t).trans ?_⟩
    · have := hz i
      change (z i).toNat ≤ Nat.find hex - 1
      omega
    · rw [← Int.ofNat_lt, ← Int.ofNat_lt (n := ∑ i ∈ s, (z i).toNat)]
      simp only [Nat.cast_sum, Int.toNat_of_nonneg (hn _)]
      exact hr s t
  exact (Nat.not_lt_of_le (Nat.find_min' hex hsmall)) (Nat.sub_lt hpos Nat.one_pos)

/-- Real valuations admit bounded strictly positive integer refinements.
Unlike integer compression alone, this step can break ties. -/
theorem bounded_refinement (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∃ z : G → ℕ, (∀ g, 0 < z g ∧ z g < weightLimit (Fintype.card G)) ∧
      ∀ s t, value v s < value v t →
        value (fun g ↦ (z g : ℝ)) s < value (fun g ↦ (z g : ℝ)) t := by
  obtain ⟨r, hr⟩ := (eventually_strict (fun _ : Unit ↦ v) (fun _ ↦ hv)).exists
  obtain ⟨z, hz, he⟩ := compress (tickets r v)
  refine ⟨z, fun g ↦ ⟨?_, hz g⟩, ?_⟩
  · simpa using (he ∅ {g}).mp (by simp [tickets])
  · intro s t h
    have hs := hr () s t h
    unfold value at hs ⊢
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hs ⊢
    exact_mod_cast (he s t).mp (by exact_mod_cast hs)

variable {I : Type*} [DecidableEq I] [DecidableEq G]

/-- A finite alphabet of positive values suffices, with no restriction on the
number of agents. For finite populations both profiles and allocations are finite. -/
theorem completeEFX_iff_bounded :
    CompleteEFX I G ↔
      ∀ w : I → G → ℕ, (∀ i g, 0 < w i g ∧ w i g < weightLimit (Fintype.card G)) →
        ∃ a, IsEFX (fun i g ↦ (w i g : ℝ)) a := by
  constructor
  · intro h w _
    exact h _ fun _ _ ↦ Nat.cast_nonneg _
  · intro h v hv
    choose w hw hr using fun i ↦ bounded_refinement (v i) (hv i)
    obtain ⟨a, ha⟩ := h w hw
    exact ⟨a, ha.of_refinement hr⟩

variable [Fintype I]

/-- Exhaustive decision procedure for small markets. The search space grows
exponentially even in the size of the valuation table. -/
def checkCompleteEFX (I G : Type*) [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] :
    Bool :=
  decide (∀ w : I → G → Fin (weightLimit (Fintype.card G) - 1),
    ∃ a : G → I, ∀ i j : I, ∀ g : G, g ∈ bundle a j →
      (∑ x ∈ (bundle a j).erase g, ((w i x).val + 1)) ≤
        ∑ x ∈ bundle a i, ((w i x).val + 1))

/-- Soundness and completeness of the finite check for arbitrary real input weights. -/
theorem checkCompleteEFX_eq_true :
    checkCompleteEFX I G = true ↔ CompleteEFX I G := by
  unfold checkCompleteEFX
  rw [decide_eq_true_eq, completeEFX_iff_bounded]
  constructor
  · intro h w hw
    let u (i : I) (g : G) : Fin (weightLimit (Fintype.card G) - 1) :=
      ⟨w i g - 1, by have := hw i g; omega⟩
    obtain ⟨a, ha⟩ := h u
    refine ⟨a, ?_⟩
    intro i j g hg
    have hu (x : G) : (u i x).val + 1 = w i x := Nat.sub_add_cancel (hw i x).1
    have he := ha i j g hg
    simp only [hu] at he
    simp only [value, ← Nat.cast_sum, Nat.cast_le]
    exact he
  · intro h u
    obtain ⟨a, ha⟩ := h (fun i g ↦ (u i g).val + 1) (by
      intro i g
      have := (u i g).isLt
      omega)
    refine ⟨a, ?_⟩
    intro i j g hg
    have he := ha i j g hg
    simp only [value, ← Nat.cast_sum, Nat.cast_le] at he
    exact he

end MathEconLib.FairDivision
