/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.DisasterSubsidy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Coalition cuts and the three-country treaty

An arbitrary bloc must finance its claims out of its own contributions,
external aid and incoming link capacity. In the three-country example the
two-country and grand cuts together determine the exact subsidy.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterTriangle

open InternationalReserve DisasterContributions DisasterNetwork DisasterSubsidy

/-- Internal transfers cancel on every cut, even with multihop relaying. -/
theorem cut {I Ω : Type*} [Fintype I] [DecidableEq I] {C : Finset I → ℝ}
    {cap : I → ℝ} {lim : Ω → I → I → ℝ} {d : I → Ω → ℝ} {g : ℝ}
    (hg : g ∈ grants C cap lim d) (S : Finset I) (w : Ω) :
    ∑ i ∈ S, d i w ≤ min (C S) (∑ i ∈ S, cap i) + g +
      ∑ i ∈ S, ∑ j ∈ Sᶜ, lim w j i := by
  obtain ⟨_, x, f, z, hx, hk, hf, hz, hb, hd⟩ := hg
  have pay := le_min (hx.2 S) (Finset.sum_le_sum fun i (_ : i ∈ S) => hk i)
  have aid := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => hz w i)).trans (hb w)
  have h (i : I) : d i w + ∑ j ∈ S, f w i j ≤ x i + z w i +
      ∑ j ∈ S, f w j i + ∑ j ∈ Sᶜ, lim w j i := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => (hf w i j).1)
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Sᶜ) => (hf w j i).2
    have h3 := S.sum_add_sum_compl (fun j => f w j i)
    linarith only [h1, h2, h3, hd w i]
  have all := Finset.sum_le_sum fun i (_ : i ∈ S) => h i
  simp only [Finset.sum_add_distrib] at all
  rw [Finset.sum_comm (s := S) (t := S) (f := f w)] at all
  linarith only [all, pay, aid]

variable (K : Finset (Fin 3) → ℝ)
  (hk : ∀ S, IsLeast (costs (fun _ _ => 1) test S) (K S))
  (k t : ℝ)

/-- Equal fiscal caps and equal directed link capacities. -/
def required : Set ℝ :=
  subsidies K (fun _ => k) (fun _ _ _ => t) (fun _ _ => 1) test

include hk

theorem lower_bound {g : ℝ} (hg : g ∈ required K k t) :
    2 - 2 * min k (1 / 2) - min (min k (1 / 2)) (2 * t) ≤ g := by
  obtain ⟨he, hb, _⟩ := triangle K hk
  have base := pooled_floor K (fun _ => k) (fun _ _ _ => t) (fun _ _ => 1)
    test (hk _) hb hg
  obtain ⟨A, ha, hn⟩ := hg
  obtain ⟨x, _, hx, hw⟩ := aggregate _ _ _ _ hn
  have total := (hk Finset.univ).2 ⟨A, fun i _ => ha i, hw⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  choose u hu using fun i => needed i (A i) (ha i)
  obtain ⟨a, b, hab, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt u (by decide)
  have h := hu b
  rw [← eq] at h
  have pair : K {a, b} ≤ 1 := by
    refine (hk _).2 ⟨fun i => {decide (i = a)}, fun i _ => singleton i _, fun w => ?_⟩
    cases w <;> norm_num [bill, hab, Ne.symm hab]
  have hc := cut hn {a, b} (u a)
  rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hc
  norm_num [bill, hu a, h, hab, Finset.card_compl] at hc
  have H := min_le_left (K {a, b}) (2 * k)
  have H' := min_le_right (K {a, b}) (2 * k)
  rcases le_total k (1 / 2) with hk' | hk'
  · rw [min_eq_left hk']
    rcases le_total k (2 * t) with ht | ht
    · rw [min_eq_left ht]
      linarith
    · rw [min_eq_right ht]
      linarith
  · rw [min_eq_right hk']
    rcases le_total (1 / 2) (2 * t) with ht | ht
    · rw [min_eq_left ht]
      linarith
    · rw [min_eq_right ht]
      linarith

/-- The exact formula holds for all nonnegative caps. The isolated member
sends half the useful export to each member hit by the joint shock. -/
theorem frontier (h₀ : 0 ≤ k) (ht : 0 ≤ t) :
    IsLeast (required K k t) (2 - 2 * min k (1 / 2) - min (min k (1 / 2)) (2 * t)) := by
  let m := min k (1 / 2)
  let s := min m (2 * t) / 2
  have m0 : 0 ≤ m := le_min h₀ (by norm_num)
  have mk : m ≤ k := min_le_left _ _
  have mh : m ≤ 1 / 2 := min_le_right _ _
  have s0 : 0 ≤ s := div_nonneg (le_min m0 (by linarith)) (by norm_num)
  have sm : 2 * s ≤ m := by unfold s; linarith [min_le_left m (2 * t)]
  have st : s ≤ t := by unfold s; linarith [min_le_right m (2 * t)]
  have se : 2 * s = min m (2 * t) := by unfold s; linarith
  have hx : acceptable K (fun _ => m) := by
    refine ⟨fun _ => m0, fun S => ?_⟩
    obtain ⟨A, ha, hb⟩ := (hk S).1
    have h := add_le_add (hb true) (hb false)
    rw [← Finset.sum_add_distrib] at h
    have h' : ∑ _i ∈ S, (m + m) ≤ K S + K S := by
      refine le_trans (Finset.sum_le_sum ?_) h
      intro i hi
      obtain ⟨w, hw⟩ := needed i _ (ha i hi)
      cases w <;> simp [bill, hw] <;> split <;> linarith
    rw [Finset.sum_add_distrib] at h'
    linarith
  let V := fun i : Fin 3 => ({decide (i = 0)} : Set Bool)
  let f := fun (w : Bool) (i j : Fin 3) => if w = false ∧ i = 0 ∧ j ≠ 0 then s else 0
  let z := fun (w : Bool) (i : Fin 3) =>
    if decide (i = 0) = w then (if w then 1 - m else 1 - m - s) else 0
  refine ⟨?_, fun _ hg => lower_bound K hk k t hg⟩
  change 2 - 2 * m - min m (2 * t) ∈ required K k t
  rw [← se]
  refine ⟨V, fun i => singleton i _, by linarith, _, f, z, hx, fun _ => mk, ?_, ?_, ?_, ?_⟩
  · intro w i j
    unfold f
    split
    · exact ⟨s0, st⟩
    · exact ⟨le_rfl, ht⟩
  · intro w i
    unfold z
    split
    · split <;> linarith
    · exact le_rfl
  · intro w
    cases w <;> norm_num [z, Fin.sum_univ_succ]
    · linarith
  · intro w i
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl <;> cases w <;>
      norm_num [z, f, V, bill, Fin.sum_univ_succ] <;> linarith

omit hk in
/-- A single exit game witnesses the entire subsidy curve. -/
theorem all_caps :
    ∃ C : Finset (Fin 3) → ℝ, (∀ S, IsLeast (costs (fun _ _ => 1) test S) (C S)) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        IsLeast (required C a b) (2 - 2 * min a (1 / 2) - min (min a (1 / 2)) (2 * b)) := by
  obtain ⟨C, hC, _⟩ := shortfall
  exact ⟨C, hC, frontier C hC⟩

end MathEconLib.Examples.DisasterTriangle
