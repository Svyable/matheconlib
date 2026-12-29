/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.DisasterContributions
import Mathlib.Tactic.Linarith

/-!
# Financing a treaty through a capacitated network

National contributions are committed in advance. After observing the state,
countries can relay cash along directed links and draw on an external reserve.
Unused resources are allowed. Exit benchmarks are supplied independently.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterNetwork

open DisasterContributions MathEconLib.Optimization.FiniteLP

variable {I Ω : Type*} [Fintype I] (C : Finset I → ℝ) (cap : I → ℝ)
  (lim : Ω → I → I → ℝ) (d : I → Ω → ℝ)

/-- Every coalition can buy its outside option for at least its charge.
The same national contributions must work in every state. -/
def grants : Set ℝ := {g | 0 ≤ g ∧
  ∃ (x : I → ℝ) (f : Ω → I → I → ℝ) (z : Ω → I → ℝ),
    acceptable C x ∧ (∀ i, x i ≤ cap i) ∧
    (∀ w i j, 0 ≤ f w i j ∧ f w i j ≤ lim w i j) ∧
    (∀ w i, 0 ≤ z w i) ∧ (∀ w, ∑ i, z w i ≤ g) ∧
    ∀ w i, d i w + ∑ j, f w i j ≤ x i + z w i + ∑ j, f w j i}

/-- Contribution, shipment, external draw and reserve coordinates. -/
abbrev Var (I Ω : Type*) := I ⊕ (Ω × I × I) ⊕ (Ω × I) ⊕ Unit

/-- Coalition, treasury, link, draw budget and local balance rows. -/
abbrev Row (I Ω : Type*) := Finset I ⊕ I ⊕ (Ω × I × I) ⊕ Ω ⊕ (Ω × I)

variable [DecidableEq I] [DecidableEq Ω]

/-- Each row acts on the packed decision vector. -/
def matrix : Matrix (Row I Ω) (Var I Ω) ℝ :=
  let e : Var I Ω → Var I Ω → ℝ := fun k : Var I Ω => Pi.single k (1 : ℝ)
  let pay := fun i => e (.inl i)
  let ship := fun w i j => e (.inr (.inl (w, i, j)))
  let draw := fun w i => e (.inr (.inr (.inl (w, i))))
  Matrix.of <| Sum.elim (fun S => ∑ i ∈ S, pay i) <| Sum.elim pay <|
    Sum.elim (fun a => ship a.1 a.2.1 a.2.2) <| Sum.elim
      (fun w => (∑ i, draw w i) - e (.inr (.inr (.inr ()))))
      (fun a => (∑ j, ship a.1 a.2 j) - pay a.2 - draw a.1 a.2 -
        ∑ j, ship a.1 j a.2)

/-- Right sides include negative demands. -/
def rhs : Row I Ω → ℝ :=
  Sum.elim C <| Sum.elim cap <| Sum.elim (fun a => lim a.1 a.2.1 a.2.2) <|
    Sum.elim (fun _ => 0) (fun a => -d a.2 a.1)

/-- Maximize the negative of committed aid. -/
def objective : Var I Ω → ℝ := -Pi.single (.inr (.inr (.inr ()))) 1

variable [Fintype Ω]

theorem encode (g : ℝ) : g ∈ grants C cap lim d ↔
    ∃ v, Feasible matrix (rhs C cap lim d) v ∧ dotProduct objective v = -g := by
  have obj (v : Var I Ω → ℝ) :
      dotProduct objective v = -v (.inr (.inr (.inr ()))) := by
    simp [objective, neg_dotProduct, single_dotProduct]
  constructor
  · rintro ⟨hg, x, f, z, hx, hcap, hf, hz, hb, hd⟩
    let v : Var I Ω → ℝ := Sum.elim x <| Sum.elim (fun a => f a.1 a.2.1 a.2.2) <|
      Sum.elim (fun a => z a.1 a.2) (fun _ => g)
    refine ⟨v, ⟨?_, ?_⟩, obj v⟩
    · rintro (i | ⟨w, i, j⟩ | ⟨w, i⟩ | u)
      · exact hx.1 i
      · exact (hf w i j).1
      · exact hz w i
      · exact hg
    · rintro (S | i | ⟨w, i, j⟩ | w | ⟨w, i⟩) <;>
        simp only [Matrix.mulVec, matrix, Matrix.of_apply, rhs, Sum.elim_inl,
          Sum.elim_inr, sub_dotProduct, sum_dotProduct, single_dotProduct, one_mul, v]
      · exact hx.2 S
      · exact hcap i
      · exact (hf w i j).2
      · exact sub_nonpos.mpr (hb w)
      · linarith only [hd w i]
  · rintro ⟨v, ⟨hn, h⟩, he⟩
    rw [obj, neg_inj] at he
    subst g
    simp only [Matrix.mulVec, matrix, Matrix.of_apply, rhs, Sum.forall, Prod.forall,
      Sum.elim_inl, Sum.elim_inr, sub_dotProduct, sum_dotProduct, single_dotProduct,
      one_mul] at h
    obtain ⟨hs, hc, hf, hb, hd⟩ := h
    refine ⟨hn _, fun i => v (.inl i), fun w i j => v (.inr (.inl (w, i, j))),
      fun w i => v (.inr (.inr (.inl (w, i)))), ⟨fun i => hn _, hs⟩, hc,
      fun w i j => ⟨hn _, hf w i j⟩, fun w i => hn _, fun w => sub_nonpos.mp (hb w), ?_⟩
    intro w i
    linarith only [hd w i]

/-- Prices for the five row families. Their value credits the disaster
bills and deducts the priced coalition, fiscal and link capacities. -/
def values : Set ℝ :=
  {a | ∃ p, Covers matrix objective p ∧ a = -dotProduct (rhs C cap lim d) p}

theorem lower {a g : ℝ} (ha : a ∈ values C cap lim d) (hg : g ∈ grants C cap lim d) :
    a ≤ g := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨v, hv, he⟩ := (encode C cap lim d g).mp hg
  linarith only [weak hv hp, he]

/-- The least outside reserve equals an attained dual price certificate. -/
theorem exact_grant (h : (grants C cap lim d).Nonempty) :
    ∃ g, IsLeast (grants C cap lim d) g ∧ IsGreatest (values C cap lim d) g := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨v, hv, _⟩ := (encode C cap lim d a).mp ha
  have ub (y : Var I Ω → ℝ) (hy : Feasible matrix (rhs C cap lim d) y) :
      dotProduct objective y ≤ 0 := by
    simp only [objective, neg_dotProduct, single_dotProduct, one_mul, neg_nonpos]
    exact hy.1 _
  obtain ⟨y, p, hy, hp, he⟩ := strong hv ⟨0, ub⟩
  let g := -dotProduct (rhs C cap lim d) p
  have dual : g ∈ values C cap lim d := ⟨p, hp, rfl⟩
  have primal := (encode C cap lim d g).mpr ⟨y, hy, by simpa [g] using he⟩
  exact ⟨g, ⟨primal, fun _ h => lower C cap lim d dual h⟩,
    dual, fun _ h => lower C cap lim d h primal⟩

omit [DecidableEq I] [DecidableEq Ω] [Fintype Ω] in
/-- Direct external relief always works with nonnegative data, including
when every border is closed and all treasuries are empty. -/
theorem fallback [Finite Ω] (hc : ∀ S, 0 ≤ C S) (hk : ∀ i, 0 ≤ cap i)
    (hl : ∀ w i j, 0 ≤ lim w i j) (hd : ∀ i w, 0 ≤ d i w) :
    (grants C cap lim d).Nonempty := by
  let := Fintype.ofFinite Ω
  refine ⟨∑ w, ∑ i, d i w, Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun i _ => hd i w, fun _ => 0, fun _ _ _ => 0,
    fun w i => d i w, ⟨fun _ => le_rfl, fun S => by simpa using hc S⟩,
    hk, fun w i j => ⟨le_rfl, hl w i j⟩, fun w i => hd i w, fun w => ?_, ?_⟩
  · exact Finset.single_le_sum (f := fun u => ∑ i, d i u)
      (fun u _ => Finset.sum_nonneg fun i _ => hd i u) (Finset.mem_univ w)
  · simp

omit [DecidableEq I] [DecidableEq Ω] [Fintype Ω] in
/-- Increasing fiscal or shipping capacity cannot invalidate an existing plan. -/
theorem relax {k : I → ℝ} {l : Ω → I → I → ℝ}
    (hk : ∀ i, cap i ≤ k i) (hl : ∀ w i j, lim w i j ≤ l w i j) :
    grants C cap lim d ⊆ grants C k l d := by
  rintro g ⟨hg, x, f, z, hx, hcap, hf, hz, hb, hd⟩
  exact ⟨hg, x, f, z, hx, fun i => (hcap i).trans (hk i),
    fun w i j => ⟨(hf w i j).1, (hf w i j).2.trans (hl w i j)⟩, hz, hb, hd⟩

omit [DecidableEq I] [DecidableEq Ω] [Fintype Ω] in
/-- Transfers redistribute cash without creating any. -/
theorem aggregate {g : ℝ} (hg : g ∈ grants C cap lim d) :
    ∃ x, acceptable C x ∧ (∀ i, x i ≤ cap i) ∧
      ∀ w, ∑ i, d i w ≤ (∑ i, x i) + g := by
  obtain ⟨_, x, f, z, hx, hk, _, _, hb, hd⟩ := hg
  refine ⟨x, hx, hk, fun w => ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd w i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := f w)] at h
  exact (le_of_add_le_add_right h).trans (add_le_add le_rfl (hb w))

end MathEconLib.Examples.DisasterNetwork
