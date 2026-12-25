/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.FairDivision.Compression
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Exact finite representation of additive preferences

Scale far enough to separate unequal bundles, then look for two multiples
whose fractional parts are close in every coordinate. Subtracting the floors
introduces less than one unit of error in a comparison. Since the result is
integral, ties cannot break. Integer compression then supplies an explicit bound.
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Filter
open Preferences

variable {G : Type*}

private theorem separate [Finite G] (v : G → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ s t, value v s < value v t →
      1 < R * (value v t - value v s) := by
  let _ := Fintype.ofFinite G
  have h : ∀ᶠ R : ℝ in atTop, ∀ s t, value v s < value v t →
      1 < R * (value v t - value v s) := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro t
    by_cases he : value v s < value v t
    · filter_upwards [eventually_gt_atTop (1 / (value v t - value v s))] with R hr
      exact fun _ ↦ (div_lt_iff₀ (sub_pos.mpr he)).mp hr
    · exact Eventually.of_forall fun _ hs ↦ (he hs).elim
  exact ((eventually_gt_atTop (0 : ℝ)).and h).exists

private theorem close_multiples [Finite G] (v : G → ℝ) (hv : ∀ g, 0 ≤ v g)
    (R : ℝ) (hR : 0 < R) (d : ℕ) (hd : 0 < d) :
    ∃ (r : ℝ) (w : G → ℕ), R ≤ r ∧ ∀ g,
      -1 < d * (w g : ℝ) - d * r * v g ∧ d * (w g : ℝ) - d * r * v g < 1 := by
  classical
  let _ := Fintype.ofFinite G
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let K := Fin (d ^ Fintype.card G + 1)
  let x (k : K) (g : G) : ℝ := k.val * R * v g
  let y (k : K) (g : G) := (d : ℝ) * Int.fract (x k g)
  have hy (k : K) (g : G) : 0 ≤ y k g := mul_nonneg hd'.le (Int.fract_nonneg _)
  let box (k : K) (g : G) : Fin d := ⟨⌊y k g⌋₊, (Nat.floor_lt (hy k g)).mpr (by
    unfold y
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (x k g)) hd')⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp [K])
  wlog h : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hab)
  refine ⟨((a.val : ℝ) - b.val) * R, fun g ↦ (⌊x a g⌋ - ⌊x b g⌋).toNat, ?_, ?_⟩
  · have ha : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast (show b.val + 1 ≤ a.val from h)
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ a.val - (b.val : ℝ) by
      linarith) hR.le
  intro g
  have hn : 0 ≤ ⌊x a g⌋ - ⌊x b g⌋ :=
    sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) hR.le) (hv g)))
  have hf : ⌊y a g⌋₊ = ⌊y b g⌋₊ := congrArg Fin.val (congrFun he g)
  have h1 := Nat.floor_le (hy a g)
  have h2 := Nat.lt_floor_add_one (y a g)
  rw [hf] at h1 h2
  have eq : (d : ℝ) * ((⌊x a g⌋ - ⌊x b g⌋).toNat : ℝ) -
      d * (((a.val : ℝ) - b.val) * R) * v g = y b g - y a g := by
    rw [← Int.cast_natCast (n := (⌊x a g⌋ - ⌊x b g⌋).toNat), Int.toNat_of_nonneg hn, Int.cast_sub]
    unfold y Int.fract x
    ring
  rw [eq]
  constructor <;> linarith only [h1, h2, Nat.floor_le (hy b g), Nat.lt_floor_add_one (y b g)]

variable [Fintype G]

private theorem total_error {v : G → ℝ} {w : G → ℕ} {d r : ℝ}
    (he : ∀ g, -1 < d * (w g : ℝ) - d * r * v g ∧ d * (w g : ℝ) - d * r * v g < 1)
    (s : Finset G) :
    -(Fintype.card G : ℝ) ≤ d * (↑(∑ g ∈ s, w g) : ℝ) - d * r * value v s ∧
    d * (↑(∑ g ∈ s, w g) : ℝ) - d * r * value v s ≤ Fintype.card G := by
  have hs : (s.card : ℝ) ≤ Fintype.card G := by exact_mod_cast s.card_le_univ
  simp only [value, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · apply le_trans (neg_le_neg hs)
    simpa using Finset.sum_le_sum (s := s) (fun g _ ↦ (he g).1.le)
  · apply le_trans _ hs
    simpa using Finset.sum_le_sum (s := s) (fun g _ ↦ (he g).2.le)

/-- Replace nonnegative real weights by small natural weights with exactly the
same strict comparisons. Swapping the bundles also preserves all weak rankings. -/
theorem exact_ranking (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∃ z : G → ℕ, (∀ g, z g < weightLimit (Fintype.card G)) ∧ ∀ s t,
      value v s < value v t ↔ (∑ g ∈ s, z g) < ∑ g ∈ t, z g := by
  obtain ⟨R, hR, hsep⟩ := separate v
  let d := 2 * Fintype.card G + 1
  obtain ⟨r, w, hr, he⟩ := close_multiples v hv R hR d (Nat.succ_pos _)
  obtain ⟨z, hz, hcomp⟩ := compress w
  refine ⟨z, hz, fun s t ↦ Iff.trans ?_ (hcomp s t)⟩
  have hd : (d : ℝ) = 2 * (Fintype.card G : ℝ) + 1 := by simp [d]
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hs := total_error he s
  have ht := total_error he t
  constructor
  · intro h
    have gap := (hsep s t h).trans_le (mul_le_mul_of_nonneg_right hr (sub_pos.mpr h).le)
    by_contra! hn
    have hle := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) hp.le
    linarith only [hs.2, ht.1, hd, hle, mul_lt_mul_of_pos_left gap hp]
  · intro h
    by_contra! hn
    have gap : (↑(∑ g ∈ s, w g) : ℝ) + 1 ≤ ↑(∑ g ∈ t, w g) := by
      exact_mod_cast Nat.succ_le_iff.mpr h
    have hle := mul_le_mul_of_nonneg_left hn (mul_nonneg hp.le (hR.le.trans hr))
    linarith only [hs.1, ht.2, hd, hle, mul_le_mul_of_nonneg_left gap hp.le]

/-- One bounded integer profile preserves the set of complete EFX allocations
exactly, including deletion of goods that an agent values at zero. -/
theorem exact_efx_profile {I : Type*} [DecidableEq I] [DecidableEq G]
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ w : I → G → ℕ, (∀ i g, w i g < weightLimit (Fintype.card G)) ∧
      ∀ a, IsEFX v a ↔ IsEFX (fun i g ↦ (w i g : ℝ)) a := by
  choose w hw hr using fun i ↦ exact_ranking (v i) (hv i)
  have hc (i : I) (s t : Finset G) :
      value (v i) s < value (v i) t ↔
        value (fun g ↦ (w i g : ℝ)) s < value (fun g ↦ (w i g : ℝ)) t := by
    simp only [value, ← Nat.cast_sum, Nat.cast_lt]
    exact hr i s t
  exact ⟨w, hw, fun _ ↦ ⟨fun h ↦ h.of_refinement fun i s t ↦ (hc i s t).mpr,
    fun h ↦ h.of_refinement fun i s t ↦ (hc i s t).mp⟩⟩

/-- One integer valuation reproduces demand on every menu of bundles, including
all tied choices. The budget or feasibility constraint can vary across menus. -/
theorem exact_demand (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∃ z : G → ℕ, (∀ g, z g < weightLimit (Fintype.card G)) ∧
      ∀ S : Set (Finset G), Choice.maximizers (Preference.ofUtility (value v)) S =
        Choice.maximizers (Preference.ofUtility (fun s : Finset G ↦ ∑ g ∈ s, z g)) S := by
  obtain ⟨z, hz, he⟩ := exact_ranking v hv
  refine ⟨z, hz, fun S ↦ ?_⟩
  ext s
  change (s ∈ S ∧ ∀ t ∈ S, value v t ≤ value v s) ↔
    (s ∈ S ∧ ∀ t ∈ S, (∑ g ∈ t, z g) ≤ ∑ g ∈ s, z g)
  simp only [← not_lt, he]

end MathEconLib.FairDivision
