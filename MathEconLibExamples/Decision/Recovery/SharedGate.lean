/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

/-!
# Shared thresholds

A finite weak-gate specialization inspired by Zhuravlev and Mukhamedgaliev
   (1976), §§2–4. The following results concern the specified modern model.
-/

@[expose] public section

open MathEconLib.Probability Finset
namespace SharedGate
variable {I J A : Type} [Nonempty I]

def gate (x : I → J → ℝ) (t : J → ℝ) (i : I) : Prop := ∀ j, t j ≤ x i j

/-- A rejected row needs a coordinate strictly below every accepted row. -/
theorem attainable [Finite I] (x : I → J → ℝ) (p : I → Prop) :
    (∃ t, gate x t = p) ↔ ∀ i, ¬ p i → ∃ j, ∀ k, p k → x i j < x k j := by
  classical
  letI := Fintype.ofFinite I
  constructor
  · rintro ⟨t, rfl⟩ i hi
    unfold gate at hi
    push Not at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, fun k hk => lt_of_lt_of_le hj (hk j)⟩
  · intro h
    have sep (j : J) : ∃ t : ℝ, (∀ k, p k → t ≤ x k j) ∧
        ∀ i, (∀ k, p k → x i j < x k j) → x i j < t := by
      let s := univ.filter p
      by_cases hs : s.Nonempty
      · obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun k => x k j) hs
        exact ⟨x i j, fun k hk => hm k (mem_filter.mpr ⟨mem_univ _, hk⟩),
          fun _ hk => hk i (mem_filter.mp hi).2⟩
      · obtain ⟨i, _, hm⟩ := univ.exists_max_image (fun k => x k j) univ_nonempty
        exact ⟨x i j + 1, fun k hk => (hs ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩).elim,
          fun k _ => lt_of_le_of_lt (hm k (mem_univ _)) (lt_add_one _)⟩
    choose t ht using sep
    refine ⟨t, funext fun i => propext ⟨fun hi => ?_, fun hp j => (ht j).1 i hp⟩⟩
    by_contra hn
    obtain ⟨j, hj⟩ := h i hn
    exact ((ht j).2 i hj).not_ge (hi j)

variable [Fintype I]

noncomputable def level (y : I → ℝ) : Option I → ℝ
  | some i => y i
  | none => (univ.image y).max' (univ_nonempty.image y) + 1

theorem compress (y : I → ℝ) (t : ℝ) :
    ∃ a, ∀ i, level y a ≤ y i ↔ t ≤ y i := by
  classical
  let s := univ.filter fun i => t ≤ y i
  by_cases hs : s.Nonempty
  · obtain ⟨k, hk, hm⟩ := s.exists_min_image y hs
    exact ⟨some k, fun i => ⟨fun hi => le_trans (mem_filter.mp hk).2 hi,
      fun hi => hm i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩⟩
  · refine ⟨none, fun i => ⟨fun hi => ?_, fun hn =>
      (hs ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩).elim⟩⟩
    exact ((lt_of_le_of_lt
      (le_max' _ _ (mem_image_of_mem y (mem_univ i))) (lt_add_one _)).not_ge hi).elim

noncomputable def grid (x : I → J → ℝ) (a : J → Option I) (j : J) :=
  level (fun i => x i j) (a j)

theorem exactGrid (x : I → J → ℝ) (t : J → ℝ) :
    ∃ a, gate x (grid x a) = gate x t := by
  choose a ha using fun j => compress (fun i => x i j) (t j)
  exact ⟨a, funext fun i => propext (forall_congr' fun j => ha j i)⟩

variable [Finite J] [Finite A] [Nonempty A]

/-- A decoder may be retrained jointly. The objective may couple rows arbitrarily. -/
theorem joint (x : I → J → ℝ) (v : (I → Prop) → A → ℝ) :
    ∃ a b, ∀ t c, v (gate x t) c ≤ v (gate x (grid x a)) b := by
  classical
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite A
  obtain ⟨⟨a,b⟩, _, hm⟩ := univ.exists_max_image
    (fun z : (J → Option I) × A => v (gate x (grid x z.1)) z.2) univ_nonempty
  refine ⟨a,b, fun t c => ?_⟩
  obtain ⟨d, hd⟩ := exactGrid x t
  rw [← hd]
  exact hm (d,c) (mem_univ _)

noncomputable def welfare (μ : FinDist I) (u : I → A → ℝ)
    (p : I → Prop) (d : Bool → A) : ℝ := by
  classical
  exact μ.expect fun i => u i (d (decide (p i)))

theorem screening (μ : FinDist I) (x : I → J → ℝ) (u : I → A → ℝ) :
    ∃ a d, ∀ t e, welfare μ u (gate x t) e ≤ welfare μ u (gate x (grid x a)) d :=
  joint x (welfare μ u)

end SharedGate
