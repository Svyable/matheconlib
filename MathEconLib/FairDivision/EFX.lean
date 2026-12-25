/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Complete envy-freeness up to any good

For the additive EFX existence question of Caragiannis et al. (2016), it suffices
to handle strictly positive integer values. A single rounding works for *all*
allocations. It may break ties, so fairness transfers only from rounded to original.
A finite preference argument gives a uniform, noncomputable bound for fixed goods.

Use the subtype of available goods as `G`. An owner function assigns every good
exactly once. Removal includes goods worth zero to the observer (strong EFX).
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Filter

variable {I G : Type*}

/-- Total value of a bundle to an observer with additive weights. -/
noncomputable def value (v : G → ℝ) (s : Finset G) : ℝ := ∑ g ∈ s, v g

/-- Round strictly upward, including at integer inputs. -/
noncomputable def tickets (r : ℝ) (v : G → ℝ) (g : G) : ℕ := ⌊r * v g⌋₊ + 1

/-- Rounding costs at most one ticket per good. -/
theorem tickets_bounds {r : ℝ} (hr : 0 ≤ r) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g)
    (s : Finset G) :
    r * value v s ≤ value (fun g ↦ (tickets r v g : ℝ)) s ∧
    value (fun g ↦ (tickets r v g : ℝ)) s ≤ r * value v s + s.card := by
  unfold value
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro g _
    simpa [tickets] using (Nat.lt_floor_add_one (r * v g)).le
  · calc
      _ ≤ ∑ g ∈ s, (r * v g + 1) := by
        apply Finset.sum_le_sum
        intro g _
        simpa [tickets] using Nat.floor_le (mul_nonneg hr (hv g))
      _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- A strict preference survives once the scaled gap covers the smaller
bundle's rounding budget strictly. -/
theorem tickets_lt {r : ℝ} (hr : 0 ≤ r) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g)
    {s t : Finset G} (h : (s.card : ℝ) < r * (value v t - value v s)) :
    value (fun g ↦ (tickets r v g : ℝ)) s < value (fun g ↦ (tickets r v g : ℝ)) t := by
  apply lt_of_le_of_lt (tickets_bounds hr hv s).2
  apply lt_of_lt_of_le _ (tickets_bounds hr hv t).1
  linarith

/-- One common scale preserves every strict comparison of every agent. -/
theorem eventually_strict [Finite I] [Finite G] (v : I → G → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∀ᶠ r : ℝ in atTop, ∀ (i : I) (s t : Finset G), value (v i) s < value (v i) t →
      value (fun g ↦ (tickets r (v i) g : ℝ)) s <
      value (fun g ↦ (tickets r (v i) g : ℝ)) t := by
  let _ := Fintype.ofFinite G
  apply eventually_all.mpr
  -- Compare one observer at a time.
  intro i
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro t
  by_cases h : value (v i) s < value (v i) t
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_gt_atTop ((s.card : ℝ) / (value (v i) t - value (v i) s))] with r hr hg
    exact fun _ ↦ tickets_lt hr (hv i) ((div_lt_iff₀ (sub_pos.mpr h)).mp hg)
  · exact Eventually.of_forall fun _ he ↦ (h he).elim

variable [Fintype G] [DecidableEq G] [DecidableEq I]

/-- Goods assigned to agent `i` by a complete allocation. -/
def bundle (a : G → I) (i : I) : Finset G := Finset.univ.filter fun g ↦ a g = i

/-- Envy disappears after deleting any single good from the compared bundle. -/
def IsEFX (v : I → G → ℝ) (a : G → I) : Prop :=
  ∀ i j, ∀ g ∈ bundle a j, value (v i) ((bundle a j).erase g) ≤ value (v i) (bundle a i)

/-- A refinement of strict preferences may create new envy, but cannot hide old envy. -/
theorem IsEFX.of_refinement {v w : I → G → ℝ} {a : G → I}
    (hw : IsEFX w a)
    (h : ∀ i s t, value (v i) s < value (v i) t → value (w i) s < value (w i) t) :
    IsEFX v a := by
  intro i j g hg
  exact le_of_not_gt fun he ↦ (hw i j g hg).not_gt (h i _ _ he)

/-- A single positive integer instance certifies the original problem for every
allocation. In particular a counterexample transfers with the same agents and goods. -/
theorem exists_ticket_profile [Finite I] (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ w : I → G → ℕ, (∀ i g, 0 < w i g) ∧
      ∀ a, IsEFX (fun i g ↦ (w i g : ℝ)) a → IsEFX v a := by
  obtain ⟨r, hr⟩ := (eventually_strict v hv).exists
  exact ⟨fun i ↦ tickets r (v i), fun _ _ ↦ Nat.succ_pos _, fun _ ha ↦ ha.of_refinement hr⟩

/-- The additive EFX conjecture at fixed agent and good types. -/
def CompleteEFX (I G : Type*) [DecidableEq I] [Fintype G] [DecidableEq G] : Prop :=
  ∀ v : I → G → ℝ, (∀ i g, 0 ≤ v i g) → ∃ a, IsEFX v a

/-- Exact reduction of complete additive EFX existence to positive integer inputs.
This leaves the magnitude of those integers unbounded. -/
theorem completeEFX_iff_positive_nat [Finite I] :
    CompleteEFX I G ↔
      ∀ w : I → G → ℕ, (∀ i g, 0 < w i g) → ∃ a, IsEFX (fun i g ↦ (w i g : ℝ)) a := by
  constructor
  · intro h w _
    exact h _ fun _ _ ↦ Nat.cast_nonneg _
  · intro h v hv
    obtain ⟨w, hw, transfer⟩ := exists_ticket_profile v hv
    obtain ⟨a, ha⟩ := h w hw
    exact ⟨a, transfer a ha⟩

/-- For fixed goods there is a finite menu of integer weights sufficient to refine
every additive preference. The bound is independent of the number of agents. -/
theorem exists_uniform_bound (G : Type*) [Finite G] :
    ∃ B : ℕ, ∀ v : G → ℝ, (∀ g, 0 ≤ v g) →
      ∃ w : G → ℕ, (∀ g, 0 < w g ∧ w g ≤ B) ∧
        ∀ s t, value v s < value v t →
          value (fun g ↦ (w g : ℝ)) s < value (fun g ↦ (w g : ℝ)) t := by
  classical
  let _ := Fintype.ofFinite G
  let rank (v : G → ℝ) : Set (Finset G × Finset G) :=
    {p | value v p.1 < value v p.2}
  have hall : ∀ᶠ B : ℕ in atTop, ∀ R : Set (Finset G × Finset G),
      (∃ v, (∀ g, 0 ≤ v g) ∧ rank v = R) →
        ∃ w : G → ℕ, (∀ g, 0 < w g ∧ w g ≤ B) ∧ R ⊆ rank (fun g ↦ (w g : ℝ)) := by
    apply eventually_all.mpr
    intro R
    by_cases h : ∃ v, (∀ g, 0 ≤ v g) ∧ rank v = R
    · obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨r, hr⟩ := (eventually_strict (fun _ : Unit ↦ v) (fun _ ↦ hv)).exists
      have hb : ∀ᶠ B : ℕ in atTop, ∀ g, tickets r v g ≤ B :=
        eventually_all.mpr fun g ↦ eventually_ge_atTop _
      filter_upwards [hb] with B hB
      exact fun _ ↦ ⟨tickets r v, fun g ↦ ⟨Nat.succ_pos _, hB g⟩,
        fun p hp ↦ hr () p.1 p.2 hp⟩
    · exact Eventually.of_forall fun _ he ↦ (h he).elim
  obtain ⟨B, hB⟩ := hall.exists
  refine ⟨B, fun v hv ↦ ?_⟩
  obtain ⟨w, hw, h⟩ := hB (rank v) ⟨v, hv, rfl⟩
  exact ⟨w, hw, fun s t hst ↦ @h (s, t) hst⟩

/-- A finite test for each market size. The same cutoff works for all agent types. -/
theorem completeEFX_finite_test (G : Type*) [Fintype G] [DecidableEq G] :
    ∃ B : ℕ, ∀ (A : Type*) [DecidableEq A], CompleteEFX A G ↔
      ∀ w : A → G → ℕ, (∀ i g, 0 < w i g ∧ w i g ≤ B) →
        ∃ a, IsEFX (fun i g ↦ (w i g : ℝ)) a := by
  obtain ⟨B, hB⟩ := exists_uniform_bound G
  refine ⟨B, ?_⟩
  intro A inst
  constructor
  · intro h w _
    exact h _ fun _ _ ↦ Nat.cast_nonneg _
  · intro h v hv
    choose w hw hr using fun i ↦ hB (v i) (hv i)
    obtain ⟨a, ha⟩ := h w hw
    exact ⟨a, ha.of_refinement hr⟩

end MathEconLib.FairDivision
