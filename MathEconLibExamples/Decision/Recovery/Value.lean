/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.Profiles
public import Mathlib.Data.Fintype.Powerset

/-!
# Welfare under a bound on shared profiles

Each action menu includes the fallback. Arbitrary payoffs, including a cost
of inspecting a case, are permitted. For sole-beneficiary awards, a menu
captures precisely the weighted mass of its target classes.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.Profiles

variable {X C K : Type} [Fintype X] [Fintype C] [Fintype K]

/-- A capacity-feasible policy attaining global expected utility. -/
theorem bestPolicy (K : Type) [Fintype K] (μ : FinDist X) (u : X → Option C → ℝ) :
    ∃ f : X → Option C, Implements K f ∧
      ∀ g : X → Option C, Implements K g →
        μ.expect (fun x => u x (g x)) ≤ μ.expect (fun x => u x (f x)) := by
  classical
  let pool := univ.filter (fun f : X → Option C => (labels f).card ≤ Fintype.card K)
  have h : pool.Nonempty := by
    refine ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [labels]
  obtain ⟨f,hf,hm⟩ := pool.exists_max_image
    (fun f => μ.expect (fun x => u x (f x))) h
  exact ⟨f, sufficient f (mem_filter.mp hf).2,
    fun g hg => hm g (mem_filter.mpr ⟨mem_univ _, necessary g hg⟩)⟩

variable [DecidableEq C]

/-- Reward for directing a scarce intervention to the correct recipient. -/
noncomputable def award (target : X → C) (benefit : X → ℝ) (f : X → Option C) (x : X) :=
  if f x = some (target x) then benefit x else 0

/-- Aggregate welfare available from retaining a set of recipients. -/
noncomputable def captured (μ : FinDist X) (target : X → C) (benefit : X → ℝ)
    (s : Finset C) : ℝ :=
  μ.expect fun x => if target x ∈ s then benefit x else 0

omit [Fintype C] in
/-- A menu captures the sum of its individual recipient values. -/
theorem captured_sum (μ : FinDist X) (target : X → C) (benefit : X → ℝ) (s : Finset C) :
    captured μ target benefit s =
      ∑ c ∈ s, μ.expect (fun x => if target x = c then benefit x else 0) := by
  simp only [captured, FinDist.expect_eq_sum, smul_eq_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  simp

theorem award_bound (μ : FinDist X) (target : X → C) (benefit : X → ℝ)
    (hb : ∀ x, 0 ≤ benefit x) (f : X → Option C) :
    μ.expect (award target benefit f) ≤ captured μ target benefit (labels f) := by
  apply μ.expect_mono
  intro x
  by_cases h : f x = some (target x)
  · simp [award, h, (mem_labels f _).mpr ⟨x,h⟩]
  · unfold award
    rw [ite_eq_right h]
    split
    · exact hb x
    · exact le_rfl

/-- No relaxation gap for the finite menu problem. -/
theorem attain_menu (μ : FinDist X) (target : X → C) (benefit : X → ℝ)
    (s : Finset C) (hs : s.card ≤ Fintype.card K) :
    ∃ f, Implements K f ∧ μ.expect (award target benefit f) = captured μ target benefit s := by
  let f := fun x => if target x ∈ s then some (target x) else none
  have h : labels f ⊆ s := by
    intro c hc
    obtain ⟨x,hx⟩ := (mem_labels f c).mp hc
    unfold f at hx
    split at hx
    · rename_i h
      rw [← Option.some.inj hx]
      exact h
    · contradiction
  refine ⟨f, sufficient f ((card_le_card h).trans hs), ?_⟩
  unfold captured
  apply congrArg μ.expect
  funext x
  by_cases hx : target x ∈ s <;> simp [award, f, hx]

/-- An optimal support and an implementing decision rule at exactly its value. -/
theorem bestAward (K : Type) [Fintype K] (μ : FinDist X) (target : X → C)
    (benefit : X → ℝ) (hb : ∀ x, 0 ≤ benefit x) :
    ∃ (s : Finset C) (f : X → Option C), s.card ≤ Fintype.card K ∧ Implements K f ∧
      μ.expect (award target benefit f) = captured μ target benefit s ∧
      (∀ t : Finset C, t.card ≤ Fintype.card K →
        captured μ target benefit t ≤ captured μ target benefit s) ∧
      ∀ g : X → Option C, Implements K g →
        μ.expect (award target benefit g) ≤ captured μ target benefit s := by
  let menus := (univ : Finset C).powerset.filter fun t => t.card ≤ Fintype.card K
  have h : menus.Nonempty := ⟨∅, by simp [menus]⟩
  obtain ⟨s,hs,hm⟩ := menus.exists_max_image (captured μ target benefit) h
  have hsz := (mem_filter.mp hs).2
  obtain ⟨f,hf,he⟩ := attain_menu μ target benefit s hsz
  have best (t : Finset C) (ht : t.card ≤ Fintype.card K) :=
    hm t (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht⟩)
  exact ⟨s,f,hsz,hf,he,best,fun g hg =>
    (award_bound μ target benefit hb g).trans (best _ (necessary g hg))⟩

/-- Equal-probability rotating awards with unit stakes. -/
theorem rotating [Nonempty C] (s : Finset C) :
    captured FinDist.uniform id (fun _ : C => 1) s =
      (s.card : ℝ) / Fintype.card C := by
  rw [captured_sum]
  simp [FinDist.expect_eq_sum, FinDist.uniform_pmf, mul_ite, div_eq_mul_inv]

theorem sharpRotating [Nonempty C] (K : Type) [Fintype K] :
    ∃ f : C → Option C, Implements K f ∧
      FinDist.uniform.expect (award id (fun _ => 1) f) =
        (min (Fintype.card K) (Fintype.card C) : ℕ) / (Fintype.card C : ℝ) ∧
      ∀ g : C → Option C, Implements K g →
        FinDist.uniform.expect (award id (fun _ => 1) g) ≤
          FinDist.uniform.expect (award id (fun _ => 1) f) := by
  have sm : min (Fintype.card K) (Fintype.card C) ≤ (univ : Finset C).card := by
    simpa only [card_univ] using (min_le_right (Fintype.card K) (Fintype.card C))
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq sm
  have hs' : s.card ≤ Fintype.card K := hs.le.trans (min_le_left _ _)
  obtain ⟨f,hf,he⟩ := attain_menu FinDist.uniform id (fun _ : C => 1) s hs'
  rw [rotating, hs] at he
  refine ⟨f,hf,he,fun g hg => ?_⟩
  rw [he]
  apply (award_bound FinDist.uniform id (fun _ => 1) (fun _ => zero_le_one) g).trans
  rw [rotating]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (le_min (necessary g hg) (card_le_univ _))

/-- On two controls requiring opposite decisions, one profile cannot fit both. -/
theorem two_controls :
    ¬ Implements Unit (fun b : Bool => some b) ∧
      Implements Bool (fun b : Bool => some b) := by
  have full : labels (fun b : Bool => some b) = univ := by
    ext b
    simp [mem_labels]
  simp [implements_iff, full]

end Recovery.Profiles
