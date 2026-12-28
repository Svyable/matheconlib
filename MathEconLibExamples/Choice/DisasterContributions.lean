/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.InternationalReserve
public import MathEconLib.Optimization.FiniteLP
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Financing disaster treaties with free redesign on exit

A coalition can buy its own cheapest compliant schedule. The dual of
maximal voluntary funding is a fractional cover of countries by coalitions.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterContributions

open InternationalReserve MathEconLib.Optimization.FiniteLP

variable {I : Type*} [DecidableEq I] [Fintype I] (C : Finset I → ℝ)

/-- Coalition membership rows. -/
def incidence : Matrix (Finset I) I ℝ :=
  Matrix.of fun S i => if i ∈ S then 1 else 0

/-- No country pays a negative amount and no coalition overpays. -/
def acceptable (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ S, ∑ i ∈ S, x i ≤ C S

theorem rows (x : I → ℝ) : Feasible incidence C x ↔ acceptable C x := by
  simp [Feasible, acceptable, incidence, Matrix.mulVec, dotProduct, ite_mul]

/-- Nonnegative weights covering each country at least once. -/
def cover (p : Finset I → ℝ) : Prop := Covers incidence (fun _ => 1) p

/-- Outside transfers completing the budget. The grand row forces nonnegativity. -/
def gaps : Set ℝ := {g | ∃ x, acceptable C x ∧ (∑ i, x i) + g = C Finset.univ}

theorem bound {x : I → ℝ} {p : Finset I → ℝ} (hx : acceptable C x) (hp : cover p) :
    ∑ i, x i ≤ dotProduct C p := by
  simpa [dotProduct] using weak ((rows C x).mpr hx) hp

/-- Matching payments and fractional cover certify the least external capital. -/
theorem finance (hc : ∀ S, 0 ≤ C S) :
    ∃ x p, acceptable C x ∧ cover p ∧ (∑ i, x i) = dotProduct C p ∧
      IsLeast (gaps C) (C Finset.univ - dotProduct C p) := by
  have hz : Feasible incidence C (fun _ => 0) :=
    (rows C _).mpr ⟨fun _ => le_rfl, fun S => by simpa using hc S⟩
  obtain ⟨x, p, hx, hp, he⟩ := strong (c := fun _ => 1) hz
    ⟨C Finset.univ, fun y hy => by simpa [dotProduct] using ((rows C y).mp hy).2 Finset.univ⟩
  have h := (rows C x).mp hx
  have eq : ∑ i, x i = dotProduct C p := by simpa [dotProduct] using he
  refine ⟨x, p, h, hp, eq, ⟨x, h, by rw [eq, add_sub_cancel]⟩, ?_⟩
  rintro g ⟨y, hy, hg⟩
  linarith [bound C hy hp]

theorem stable_iff (hc : ∀ S, 0 ≤ C S) :
    (∃ x, stable C x) ↔ ∀ p, cover p → C Finset.univ ≤ dotProduct C p := by
  constructor
  · rintro ⟨x, hx, he, hs⟩ p hp
    rw [← he]
    exact bound C ⟨hx, hs⟩ hp
  · intro h
    obtain ⟨x, p, hx, hp, he, _⟩ := finance C hc
    exact ⟨x, hx.1, le_antisymm (hx.2 _) ((h p hp).trans_eq he.symm), hx.2⟩

/-- Optimize every outside option independently, then solve the funding problem. -/
theorem redesign {Ω : Type*} [Finite Ω] [Nonempty Ω] (c : I → Ω → ℝ)
    (ok : I → Set Ω → Prop) (hc : ∀ i w, 0 ≤ c i w) (hall : ∀ i, ok i Set.univ) :
    ∃ K : Finset I → ℝ, (∀ S, IsLeast (costs c ok S) (K S)) ∧
      ((∃ x, stable K x) ↔ ∀ p, cover p → K Finset.univ ≤ dotProduct K p) ∧
      ∃ p, cover p ∧ IsLeast (gaps K) (K Finset.univ - dotProduct K p) := by
  let := Fintype.ofFinite Ω
  choose A _ hm using fun S => minimum c ok S hall
  let K := fun S => peak c (A S) S
  have hk : ∀ S, 0 ≤ K S := by
    intro S
    obtain ⟨w⟩ := ‹Nonempty Ω›
    refine le_trans (Finset.sum_nonneg ?_) ((peak_least c (A S) S).1 w)
    intro i _
    unfold bill
    split
    · exact hc i w
    · exact le_rfl
  obtain ⟨_, p, _, hp, _, hg⟩ := finance K hk
  exact ⟨K, hm, stable_iff K hk, p, hp, hg⟩

open StockChance DisasterCoverage MathEconLib.Probability

/-- Three unit claims. Either of two equally likely states suffices at
TV radius 1/8 and target 3/8. No incumbent claim is affordable. -/
def test := standard (fun (_ : Fin 3) (_ : Bool) => 1) TwoStocks.adverse
  (fun _ => Set.univ) (1 / 8) (fun _ => 3 / 8) (fun _ => 0)

theorem singleton (i : Fin 3) (w : Bool) : test i {w} := by
  refine ⟨by norm_num, (exact_test _ _ _ (by norm_num) (by norm_num) (by norm_num)).mpr
    (Or.inr ?_)⟩
  simp only [mass, chance, FinDist.expect, Fintype.sum_bool, TwoStocks.adverse,
    TwoStocks.law_mass, smul_eq_mul]
  cases w <;> norm_num [score]

theorem needed (i : Fin 3) (A : Set Bool) (h : test i A) : A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
  have hs := (exact_test TwoStocks.adverse Set.univ ∅ (δ := 1 / 8) (r := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num)).mp h.2
  rcases hs with hs | hs
  · exact hs (Set.mem_univ true)
  · simp only [mass, chance, FinDist.expect, Fintype.sum_bool, TwoStocks.adverse,
      TwoStocks.law_mass, smul_eq_mul] at hs
    norm_num [score] at hs

/-- Exact breakdown of self-financing under redesign. -/
theorem triangle (K : Finset (Fin 3) → ℝ)
    (hk : ∀ S, IsLeast (costs (fun _ _ => 1) test S) (K S)) :
    K Finset.univ = 2 ∧ IsLeast (gaps K) (1 / 2) ∧ ¬ ∃ x, stable K x := by
  let V := fun (a i : Fin 3) => ({decide (i = a)} : Set Bool)
  have pair (a b : Fin 3) (hab : a ≠ b) : K {a, b} ≤ 1 := by
    refine (hk _).2 ⟨V a, fun i _ => singleton i _, fun w => ?_⟩
    cases w <;> norm_num [V, bill, hab, Ne.symm hab]
  have top : K Finset.univ ≤ 2 := by
    refine (hk _).2 ⟨V 0, fun i _ => singleton i _, fun w => ?_⟩
    cases w <;> norm_num [V, bill, Fin.sum_univ_succ]
  have bot : 2 ≤ K Finset.univ := by
    obtain ⟨A, ha, hb⟩ := (hk Finset.univ).1
    choose f hf using fun i => needed i (A i) (ha i (Finset.mem_univ i))
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
    have h := hf b
    rw [← he] at h
    refine le_trans ?_ (hb (f a))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {a, b}) ?_)
    · rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton]
      norm_num [bill, hf a, h]
    · intro i _ _
      unfold bill
      split <;> norm_num
  have eq := le_antisymm top bot
  have cap (x : Fin 3 → ℝ) (hx : acceptable K x) : ∑ i, x i ≤ 3 / 2 := by
    have h (a b : Fin 3) (hab : a ≠ b) : x a + x b ≤ 1 := by
      simpa [hab] using (hx.2 _).trans (pair a b hab)
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change x 0 + (x 1 + x 2) ≤ 3 / 2
    linarith [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]
  have half : acceptable K (fun _ => 1 / 2) := by
    refine ⟨fun _ => by norm_num, fun S => ?_⟩
    obtain ⟨A, ha, hb⟩ := (hk S).1
    have h := add_le_add (hb true) (hb false)
    rw [← Finset.sum_add_distrib] at h
    have h1 : ∑ _i ∈ S, (1 : ℝ) ≤ K S + K S := by
      refine le_trans (Finset.sum_le_sum ?_) h
      intro i hi
      obtain ⟨w, hw⟩ := needed i _ (ha i hi)
      cases w <;> simp [bill, hw] <;> split <;> norm_num
    simp only [Finset.sum_const, nsmul_eq_mul] at h1 ⊢
    linarith
  refine ⟨eq, ⟨⟨_, half, by rw [eq]; norm_num⟩, ?_⟩, ?_⟩
  · rintro g ⟨x, hx, he⟩
    linarith [cap x hx]
  · rintro ⟨x, hx, he, hs⟩
    linarith [cap x ⟨hx, hs⟩]

/-- With redesign, a half unit of outside funding is necessary and sufficient. -/
theorem shortfall :
    ∃ K : Finset (Fin 3) → ℝ, (∀ S, IsLeast (costs (fun _ _ => 1) test S) (K S)) ∧
      K Finset.univ = 2 ∧ IsLeast (gaps K) (1 / 2) ∧ ¬ ∃ x, stable K x := by
  have hall : ∀ i, test i Set.univ :=
    universal _ _ _ _ _ _ (by intro i; norm_num)
  obtain ⟨K, hk, _⟩ := redesign (fun _ _ => 1) test (by intros; norm_num) hall
  exact ⟨K, hk, triangle K hk⟩

end MathEconLib.Examples.DisasterContributions
