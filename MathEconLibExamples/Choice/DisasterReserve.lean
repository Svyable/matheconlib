/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.RestrictedPooling
import Mathlib.Tactic.Linarith

/-!
# Mobile disaster stock under damaged delivery networks

One scenario occurs. Local depots deliver along surviving routes, then a mobile
reserve can reach any residual demand. The same stock is committed before the
scenario is known. This applies separately to divisible food or water.
-/

@[expose] public section

namespace MathEconLib.Examples.DisasterReserve

open MathEconLib.Optimization.RestrictedPooling Finset

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype J]
  (p : Ω → I → ℝ) (q : Ω → J → ℝ) (R : Ω → I → J → Prop)

/-- Local shipments plus nonnegative deliveries from a single mobile stock. -/
def Covers (r : ℝ) : Prop :=
  ∀ s, ∃ f : I → J → ℝ, ∃ top : J → ℝ, Feasible (p s) (q s) (R s) f ∧
    (∀ j, 0 ≤ top j) ∧ (∑ j, top j) ≤ r ∧ ∀ j, (∑ i, f i j) + top j = q s j

/-- A single scenario and a single group of destinations certify the minimum reserve.
The upper bound supplies a separate delivery plan after each possible disaster. -/
theorem minimum_stock (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ s j, 0 ≤ q s j) :
    ∃ s B, IsLeast {r | Covers p q R r} (cutDeficit (p s) (q s) (R s) B) := by
  obtain ⟨s, _, hs⟩ := exists_max_image univ
    (fun t ↦ worstDeficit (p t) (q t) (R t)) univ_nonempty
  obtain ⟨B, hB⟩ := exists_worst_cut (p s) (q s) (R s)
  refine ⟨s, B, ?_, ?_⟩
  · intro t
    obtain ⟨f, hf, he⟩ := (max_served (p t) (q t) (R t) (hp t) (hq t)).1
    refine ⟨f, fun j ↦ q t j - ∑ i, f i j, hf, fun j ↦ sub_nonneg.mpr (hf.2.2.2 j),
      ?_, fun j ↦ add_sub_cancel _ _⟩
    rw [sum_sub_distrib, sum_comm (f := fun j i ↦ f i j), ← served, he, sub_sub_cancel, hB]
    exact hs t (mem_univ t)
  · intro r hr
    obtain ⟨f, top, hf, _, htop, he⟩ := hr s
    have total := sum_congr (s₁ := univ) rfl (fun j _ ↦ he j)
    rw [sum_add_distrib, sum_comm (f := fun j i ↦ f i j), ← served] at total
    linarith [served_le_cut hf B]

end MathEconLib.Examples.DisasterReserve
