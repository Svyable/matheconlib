/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose

/-!
# A best pair suffices for demand with a drifting intercept

A price experiment observes a signed response with heterogeneous error bounds.
The baseline may move by at most D i j between observations i and j. For example,
D can be a speed limit times elapsed time. We allow any symmetric triangle bound.
The response and price coefficient are unrestricted real numbers. No causal
interpretation or probabilistic assumptions are imposed.
-/

@[expose] public section

namespace MathEconLibExamples.DriftingDemand

variable {ι : Type*}

/-- Pairwise bounds on changes in the unobserved intercept. -/
structure Drift (ι : Type*) where
  cost : ι → ι → ℝ
  diag : ∀ i, cost i i = 0
  symm : ∀ i j, cost i j = cost j i
  triangle : ∀ i j k, cost i k ≤ cost i j + cost j k

variable (D : Drift ι) (p e : ι → ℝ)

/-- A price coefficient and a compatible panel of signed responses. -/
def Fits (s : ℝ) (y : ι → ℝ) : Prop :=
  ∃ b : ι → ℝ, (∀ i j, b i - b j ≤ D.cost i j) ∧
    ∀ i, |y i - (s * p i + b i)| ≤ e i

/-- Errors guaranteed by some estimator on every compatible panel. -/
def budgets : Set ℝ :=
  {r | ∃ f : (ι → ℝ) → ℝ, ∀ s y, Fits D p e s y → |f y - s| ≤ r}

/-- The secant estimate needs only two readings. -/
theorem pair_bound {i j : ι} (h : p i < p j) :
    (e i + e j + D.cost i j) / (p j - p i) ∈ budgets D p e := by
  refine ⟨fun y => (y j - y i) / (p j - p i), ?_⟩
  rintro s y ⟨b, hb, hy⟩
  have hji := hb j i
  rw [D.symm j i] at hji
  have hi := abs_le.mp (hy i)
  have hj := abs_le.mp (hy j)
  have hp := sub_pos.mpr h
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith [hb i j]

variable [Finite ι] [Nonempty ι]

/-- A simultaneous least-favourable baseline. The lower envelope of the
upper bounds is feasible precisely when the pair inequalities allow it. -/
theorem zero_fits {t : ℝ}
    (ht : ∀ i j, t * (p j - p i) ≤ e i + e j + D.cost i j) :
    Fits D p e t (fun _ => 0) := by
  classical
  let _ := Fintype.ofFinite ι
  let u (i j : ι) := e j - t * p j + D.cost i j
  have hex (i : ι) : ∃ j, ∀ k, u i j ≤ u i k := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (u i) Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩
  choose a ha using hex
  refine ⟨fun i => u i (a i), ?_, ?_⟩
  · intro i j
    have h := ha i (a j)
    unfold u at h ⊢
    linarith only [h, D.triangle i j (a j)]
  · intro i
    have h := ha i i
    unfold u at h ⊢
    rw [D.diag] at h
    exact abs_le.mpr ⟨by linarith, by linarith [ht i (a i)]⟩

/-- Every pairwise admissible gap gives a lower bound for every estimator. -/
theorem lower_bound {t r : ℝ}
    (ht : ∀ i j, t * (p j - p i) ≤ e i + e j + D.cost i j)
    (hr : r ∈ budgets D p e) : t ≤ r := by
  obtain ⟨f, hf⟩ := hr
  have hn : Fits D p e (-t) (fun _ => 0) := by
    apply zero_fits
    intro i j
    have h := ht j i
    rw [D.symm j i] at h
    linarith
  linarith only [(abs_le.mp (hf _ _ (zero_fits D p e ht))).1,
    (abs_le.mp (hf _ _ hn)).2]

/-- Some pair achieves the minimax error even against estimators that use
the entire panel. This includes zero errors and zero drift. -/
theorem best_pair (he : ∀ i, 0 ≤ e i) (hp : ∃ i j, p i < p j) :
    ∃ i j, p i < p j ∧
      IsLeast (budgets D p e) ((e i + e j + D.cost i j) / (p j - p i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let S := Finset.univ.filter (fun z : ι × ι => p z.1 < p z.2)
  let q (z : ι × ι) := (e z.1 + e z.2 + D.cost z.1 z.2) / (p z.2 - p z.1)
  obtain ⟨a, b, hab⟩ := hp
  have hS : S.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image S q hS
  have h := (Finset.mem_filter.mp hz).2
  have hn (i j : ι) : 0 ≤ e i + e j + D.cost i j := by
    have ht := D.triangle i j i
    rw [D.diag, D.symm j i] at ht
    linarith [he i, he j]
  have hq : 0 ≤ q z := div_nonneg (hn _ _) (sub_pos.mpr h).le
  refine ⟨z.1, z.2, h, pair_bound D p e h, ?_⟩
  intro r hr
  apply lower_bound D p e _ hr
  intro i j
  by_cases hij : p i < p j
  · exact (le_div_iff₀ (sub_pos.mpr hij)).mp
      (hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr (le_of_not_gt hij))).trans (hn i j)

end MathEconLibExamples.DriftingDemand
