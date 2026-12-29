/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# How many nonnegative profiles are needed to realize a policy?

Inspired by Yu. I. Zhuravlev and A. F. Mukhamedgaliev (1976), §3, p. 1556.
Their test compares a class to all its rivals together. Here a report gives a
nonnegative combination of fixed class profiles. The combination is freely
selectable for each report. This extends the single common-match product case.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.Profiles

variable {X C K : Type} [Fintype C] [Fintype K]

/-- The total is strictly less than twice the winning score. -/
def Wins (v : C → ℝ) (a : C) : Prop := (∑ c, v c) < v a + v a

theorem wins_iff_rivals [DecidableEq C] (v : C → ℝ) (a : C) :
    Wins v a ↔ (∑ c ∈ univ.erase a, v c) < v a := by
  unfold Wins
  rw [← sum_erase_add univ v (mem_univ a), add_lt_add_iff_right]

theorem winner_unique {v : C → ℝ} (hv : ∀ c, 0 ≤ v c)
    {a b : C} (ha : Wins v a) (hb : Wins v b) : a = b := by
  classical
  by_contra h
  have small {i j : C} (hij : i ≠ j) (hw : Wins v j) : v i < v j :=
    lt_of_le_of_lt (single_le_sum (f := v) (fun c _ => hv c)
      (mem_erase.mpr ⟨hij, mem_univ _⟩)) ((wins_iff_rivals v j).mp hw)
  exact (small h hb).not_ge (small (Ne.symm h) ha).le

noncomputable def score (v : K → C → ℝ) (w : K → ℝ) (c : C) : ℝ :=
  ∑ k, w k * v k c

/-- Strict majority of a mixture needs a witness in a component. -/
theorem witness {v : K → C → ℝ} {w : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {a : C} (ha : Wins (score v w) a) : ∃ k, Wins (v k) a := by
  by_contra! hn
  unfold Wins at ha
  apply ha.not_ge
  unfold score
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← mul_add, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt (hn k)) (hw k)

/-- Only genuine decisions count. The fallback is free. -/
noncomputable def labels (f : X → Option C) : Finset C := by
  classical
  exact univ.filter fun c => ∃ x, f x = some c

theorem mem_labels (f : X → Option C) (c : C) :
    c ∈ labels f ↔ ∃ x, f x = some c := by
  classical
  simp [labels]

/-- The test must recover the policy in both directions. -/
def Implements (K : Type) [Fintype K] (f : X → Option C) : Prop :=
  ∃ (v : K → C → ℝ) (w : X → K → ℝ),
    (∀ k c, 0 ≤ v k c) ∧ (∀ x k, 0 ≤ w x k) ∧
      ∀ x c, Wins (score v (w x)) c ↔ f x = some c

theorem necessary (f : X → Option C) (h : Implements K f) :
    (labels f).card ≤ Fintype.card K := by
  obtain ⟨v,w,hv,hw,he⟩ := h
  have pick (a : ↥(labels f)) : ∃ k, Wins (v k) a.val := by
    obtain ⟨x,hx⟩ := (mem_labels f _).mp a.property
    exact witness (hw x) ((he x _).mpr hx)
  choose emit hEmit using pick
  have hi : Function.Injective emit := by
    intro a b hab
    apply Subtype.ext
    have hw' := hEmit a
    rw [hab] at hw'
    exact winner_unique (hv (emit b)) hw' (hEmit b)
  simpa using Fintype.card_le_of_injective emit hi

/-- One slot per output suffices. The construction uses just zeros and ones. -/
theorem sufficient (f : X → Option C) (h : (labels f).card ≤ Fintype.card K) :
    Implements K f := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(labels f) ≤ Fintype.card K by simpa using h)
  let v : K → C → ℝ := fun k c =>
    if ∃ a : ↥(labels f), e a = k ∧ a.val = c then 1 else 0
  let w : X → K → ℝ := fun x k =>
    if ∃ a : ↥(labels f), e a = k ∧ f x = some a.val then 1 else 0
  refine ⟨v, w, fun k c => ?_, fun x k => ?_, ?_⟩
  · unfold v
    split <;> simp
  · unfold w
    split <;> simp
  intro x c
  cases hfx : f x with
  | none =>
    have hz : ∀ k, w x k = 0 := by simp [w, hfx]
    simp [Wins, score, hz]
  | some d =>
    let a : ↥(labels f) := ⟨d, (mem_labels f d).mpr ⟨x,hfx⟩⟩
    have hw (k : K) : w x k = if e a = k then 1 else 0 := by
      unfold w
      congr 1
      apply propext
      constructor
      · rintro ⟨b,hb,hx⟩
        have eq : a = b := Subtype.ext (Option.some.inj (hfx.symm.trans hx))
        rw [eq]
        exact hb
      · exact fun he => ⟨a,he,hfx⟩
    have hv (b : C) : v (e a) b = if d = b then 1 else 0 := by
      by_cases he : b = d
      · subst b
        simp [v, a, (mem_labels f d).mpr ⟨x,hfx⟩]
      · simp [v, a, he, Ne.symm he]
    have hs (b : C) : score v (w x) b = if d = b then 1 else 0 := by
      simp [score, hw, hv]
    rw [Wins]
    simp only [hs, sum_ite_eq, mem_univ, ite_true, Option.some.injEq]
    by_cases hdc : d = c
    · simp [hdc]
    · simp [hdc]

/-- Exact capacity, including empty input, zero profiles and abstention. -/
theorem implements_iff (f : X → Option C) :
    Implements K f ↔ (labels f).card ≤ Fintype.card K :=
  ⟨necessary f, sufficient f⟩

end Recovery.Profiles
