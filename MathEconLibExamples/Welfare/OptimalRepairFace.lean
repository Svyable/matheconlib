/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.AdjacentRepair
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith

/-!
# Reverse tight reachability for the minimum-cost payment face

The least feasible schedule is already certified by the path-potential
interface. Here the direction of inquiry reverses: which coordinates cannot
move in *any* cost-minimizing schedule? Zero-weight groups can be pinned by
tight outgoing comparisons to paid groups. A lack of a tight path permits
a positive common increase on the reachable closure.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples.InformationRepair

variable {I G : Type*} (label : I → G) (earn net : I → ℝ) (line rate : ℝ)

/-- An active earnings comparison carries any payment increase forward. -/
@[expose] def TightComparison (p : G → ℝ) (u v : G) : Prop :=
  ∃ i j, label i = u ∧ label j = v ∧ earn i ≤ earn j ∧
    net i + p u + rate * (earn j - earn i) = net j + p v

/-- Finite directed paths of active comparisons, including length zero. -/
inductive TightReach (p : G → ℝ) : G → G → Prop
  | refl (g : G) : TightReach p g g
  | tail {a b c : G} : TightReach p a b → TightComparison label earn net rate p b c →
      TightReach p a c

private theorem increase_along_tight {p q : G → ℝ} (hq : Feasible label earn net line rate q)
    {u v : G} (he : TightComparison label earn net rate p u v) :
    q u - p u ≤ q v - p v := by
  obtain ⟨i,j,hi,hj,hij,heq⟩ := he
  have h := hq.2.2 i j hij
  rw [hi,hj] at h
  linarith only [h,heq]

theorem increase_along_tightReach {p q : G → ℝ} (hq : Feasible label earn net line rate q)
    {u v : G} (hr : TightReach label earn net rate p u v) :
    q u - p u ≤ q v - p v := by
  induction hr with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (increase_along_tight label earn net line rate hq he)

variable [Fintype G]

/-- On the feasible cone above its least element, expected cost equality
is exactly equality of every positively weighted coordinate. -/
theorem expected_cost_eq_iff_paid_eq (μ : FinDist G) {p q : G → ℝ}
    (hle : p ≤ q) :
    μ.expect q = μ.expect p ↔ ∀ g, 0 < μ.pmf g → q g = p g := by
  have hs : μ.expect (fun g ↦ q g - p g) = μ.expect q - μ.expect p :=
    expect_sub μ q p
  rw [expect_eq_sum] at hs
  simp only [smul_eq_mul] at hs
  constructor
  · intro h g hg
    have hz : ∑ a, μ.pmf a * (q a - p a) = 0 := by rw [hs,h,sub_self]
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ mul_nonneg (μ.nonneg a) (sub_nonneg.mpr (hle a)))).mp hz g
      (Finset.mem_univ g)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg.ne')
  · intro h
    have hz : ∑ a, μ.pmf a * (q a - p a) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rcases (μ.nonneg a).eq_or_lt with he | hp
      · rw [← he,zero_mul]
      · rw [h a hp, sub_self, mul_zero]
    rw [hs] at hz
    exact sub_eq_zero.mp hz

/-- For a fixed baseline, all cost-equivalent feasible schedules agree
on every group with a tight path to a positive-probability group. -/
theorem payment_eq_of_tight_path_to_paid (μ : FinDist G) {p q : G → ℝ}
    (hle : p ≤ q) (hq : Feasible label earn net line rate q)
    (hcost : μ.expect q = μ.expect p) {u v : G}
    (hr : TightReach label earn net rate p u v) (hv : 0 < μ.pmf v) :
    q u = p u := by
  have hp := (expected_cost_eq_iff_paid_eq μ hle).mp hcost v hv
  have h := increase_along_tightReach label earn net line rate hq hr
  have hn := hle u
  linarith only [hp,h,hn]

/-- No tight path to a paid group permits a strictly positive increase on
the entire reachable closure at no expected cost. The finite set of inactive
outgoing comparisons is what limits the size of that increase. -/
theorem exists_cost_free_increase [Finite I] (μ : FinDist G) {p : G → ℝ}
    (hp : Feasible label earn net line rate p) (u : G)
    (hn : ¬ ∃ v, TightReach label earn net rate p u v ∧ 0 < μ.pmf v) :
    ∃ q : G → ℝ, Feasible label earn net line rate q ∧ p ≤ q ∧
      μ.expect q = μ.expect p ∧ p u < q u := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let R : G → Prop := TightReach label earn net rate p u
  let slack (ij : I × I) : ℝ :=
    if earn ij.1 ≤ earn ij.2 ∧ R (label ij.1) ∧ ¬ R (label ij.2) then
      net ij.2 + p (label ij.2) -
        (net ij.1 + p (label ij.1) + rate * (earn ij.2 - earn ij.1))
    else 1
  have hslack (ij : I × I) : 0 < slack ij := by
    by_cases he : earn ij.1 ≤ earn ij.2 ∧ R (label ij.1) ∧ ¬ R (label ij.2)
    · simp only [slack, ite_eq_left he]
      apply sub_pos.mpr
      apply lt_of_le_of_ne (hp.2.2 _ _ he.1)
      intro heq
      exact he.2.2 (TightReach.tail he.2.1 ⟨ij.1,ij.2,rfl,rfl,he.1,heq⟩)
    · simp [slack,he]
  let slack' : Option (I × I) → ℝ := fun a ↦ a.elim 1 slack
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ slack'
    ⟨none, Finset.mem_univ _⟩
  let ε := slack' z
  have hε : 0 < ε := by
    cases z with
    | none => exact zero_lt_one
    | some a => exact hslack a
  have hmin (i j : I) (h : earn i ≤ earn j ∧ R (label i) ∧ ¬ R (label j)) :
      ε ≤ net j + p (label j) -
        (net i + p (label i) + rate * (earn j - earn i)) := by
    simpa [ε,slack',slack,h] using hz (some (i,j)) (Finset.mem_univ _)
  let q : G → ℝ := fun g ↦ if R g then p g + ε else p g
  have hle : p ≤ q := by
    intro g
    by_cases hr : R g
    · simp only [q,ite_eq_left hr]
      linarith only [hε]
    · simp [q,hr]
  have hq : Feasible label earn net line rate q := by
    refine ⟨fun g ↦ (hp.1 g).trans (hle g), ?_, ?_⟩
    · intro i
      have hh := hp.2.1 i
      have hl := hle (label i)
      linarith only [hh,hl]
    · intro i j hij
      have hh := hp.2.2 i j hij
      by_cases hi : R (label i) <;> by_cases hj : R (label j)
      · simp only [q,ite_eq_left hi,ite_eq_left hj]
        linarith only [hh]
      · simp only [q,ite_eq_left hi,ite_eq_right hj]
        linarith only [hmin i j ⟨hij,hi,hj⟩]
      · simp only [q,ite_eq_right hi,ite_eq_left hj]
        linarith only [hh,hε]
      · simpa [q,hi,hj] using hh
  refine ⟨q,hq,hle,(expected_cost_eq_iff_paid_eq μ hle).mpr ?_,?_⟩
  · intro g hg
    have hnr : ¬ R g := fun h ↦ hn ⟨g,h,hg⟩
    simp [q,hnr]
  · have hr : R u := TightReach.refl u
    simp only [q,ite_eq_left hr]
    linarith only [hε]

/-- Exact optimal-face coordinate test. In the least feasible schedule,
a coordinate is pinned across every minimum-cost schedule iff a directed
tight path leads from it to a positively weighted group. -/
theorem fixed_in_all_minimizers_iff_tight_path [Finite I] (μ : FinDist G)
    {p : G → ℝ} (hp : Feasible label earn net line rate p)
    (hleast : ∀ q, Feasible label earn net line rate q → p ≤ q) (u : G) :
    (∀ q, Feasible label earn net line rate q → μ.expect q = μ.expect p → q u = p u) ↔
      ∃ v, TightReach label earn net rate p u v ∧ 0 < μ.pmf v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,hq,_,hc,hu⟩ := exists_cost_free_increase label earn net line rate μ hp u hn
    exact hu.ne (h q hq hc).symm
  · rintro ⟨v,hr,hv⟩ q hq hc
    exact payment_eq_of_tight_path_to_paid label earn net line rate μ (hleast q hq) hq hc hr hv

/-- The same coordinate test for the original household-weighted cost,
using the existing pushforward law on administrative groups. -/
theorem household_fixed_iff_tight_path [Fintype I] [DecidableEq G] (d : FinDist I)
    {p : G → ℝ} (hp : Feasible label earn net line rate p)
    (hleast : ∀ q, Feasible label earn net line rate q → p ≤ q) (u : G) :
    (∀ q, Feasible label earn net line rate q →
      d.expect (fun i ↦ q (label i)) = d.expect (fun i ↦ p (label i)) → q u = p u) ↔
      ∃ v, TightReach label earn net rate p u v ∧ 0 < (d.map label).pmf v := by
  simpa only [expect_map, Function.comp_def] using
    fixed_in_all_minimizers_iff_tight_path label earn net line rate (d.map label) hp hleast u

end MathEconLib.Probability.FinDist.Examples.InformationRepair
