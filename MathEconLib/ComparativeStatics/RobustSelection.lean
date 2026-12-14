/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.ForMathlib.Order.StrongSetOrder
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Monotone selections with payoff error

On finite menus the exact test below checks each pair of actions that would violate the
order. At least one action must lose to some feasible alternative by **more** than twice
the per-payoff error. At equality the action can tie for first. Errors may vary independently
across actions and parameters, and every tie-breaking choice must respect the order.

The last theorem gives a sufficient meet-and-join test in the spirit of Milgrom and Shannon
(1994), *Monotone Comparative Statics*, Theorem 4′, https://doi.org/10.2307/2951479.
The margins concern a supplied cardinal payoff scale. Strict single crossing alone supplies
no quantitative bound for a prescribed error radius.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics

open Choice Preferences

variable {X : Type*} {S T : Set X} {u v : X → ℝ} {ε : ℝ} {x : X}

/-- A feasible action can maximize some perturbed payoff exactly when its regret is
at most twice the error. For sufficiency, raise all values by `ε` and cap at `u x + ε`. -/
theorem exists_perturbation_maximizer_iff (hε : 0 ≤ ε) :
    (∃ f : X → ℝ, (∀ z ∈ S, |f z - u z| ≤ ε) ∧ x ∈ maximizers (Preference.ofUtility f) S) ↔
      x ∈ S ∧ ∀ z ∈ S, u z ≤ u x + 2 * ε := by
  constructor
  · rintro ⟨f, hf, hx⟩
    obtain ⟨hx, hmax⟩ := (mem_maximizers_ofUtility f).mp hx
    refine ⟨hx, fun z hz ↦ ?_⟩
    have h := isMaxOn_iff.mp hmax z hz
    linarith [(abs_le.mp (hf z hz)).1, (abs_le.mp (hf x hx)).2]
  · rintro ⟨hx, hgap⟩
    refine ⟨fun z ↦ min (u z + ε) (u x + ε), ?_, (mem_maximizers_ofUtility _).mpr ⟨hx, ?_⟩⟩
    · intro z hz
      rw [abs_le, le_sub_iff_add_le]
      refine ⟨le_min ?_ ?_, ?_⟩
      · linarith
      · linarith [hgap z hz]
      · linarith [min_le_left (u z + ε) (u x + ε)]
    · rw [isMaxOn_iff]
      intro z _
      change min (u z + ε) (u x + ε) ≤ min (u x + ε) (u x + ε)
      rw [min_self]
      exact min_le_right _ _

/-- An exact finite-menu test for ordered maximizers under independent perturbations.
It also applies to infinite menus without any attainment assumption. -/
theorem robust_maximizers_le_iff [Preorder X] (hε : 0 ≤ ε) :
    (∀ f g : X → ℝ, (∀ z ∈ S, |f z - u z| ≤ ε) → (∀ z ∈ T, |g z - v z| ≤ ε) →
      ∀ x ∈ maximizers (Preference.ofUtility f) S,
      ∀ y ∈ maximizers (Preference.ofUtility g) T, x ≤ y) ↔
    ∀ x ∈ S, ∀ y ∈ T, ¬ x ≤ y →
      (∃ z ∈ S, u x + 2 * ε < u z) ∨ (∃ z ∈ T, v y + 2 * ε < v z) := by
  constructor
  · intro h x hx y hy hxy
    by_contra! hgap
    obtain ⟨f, hf, hfx⟩ := (exists_perturbation_maximizer_iff hε).mpr ⟨hx, hgap.1⟩
    obtain ⟨g, hg, hgy⟩ := (exists_perturbation_maximizer_iff hε).mpr ⟨hy, hgap.2⟩
    exact hxy (h f g hf hg x hfx y hgy)
  · intro h f g hf hg x hx y hy
    obtain ⟨hxS, hu⟩ := (exists_perturbation_maximizer_iff hε).mp ⟨f, hf, hx⟩
    obtain ⟨hyT, hv⟩ := (exists_perturbation_maximizer_iff hε).mp ⟨g, hg, hy⟩
    by_contra hxy
    rcases h x hxS y hyT hxy with ⟨z, hz, hlt⟩ | ⟨z, hz, hlt⟩
    · exact (hu z hz).not_gt hlt
    · exact (hv z hz).not_gt hlt

/-- If an upward move from the meet is within the lower parameter's error allowance,
require a strict gain beyond the allowance from moving to the join at the higher parameter.
On a chain with a fixed menu this is a margin version of strict single crossing. -/
theorem monotone_of_crossing_margin [Lattice X] {P : Type*} [PartialOrder P]
    {A : P → Set X} {U F : X → P → ℝ} {a : P → X} (hε : 0 ≤ ε)
    (hA : ∀ p q, p < q → StrongSetLE (A p) (A q))
    (hmargin : ∀ p q, p < q → ∀ x ∈ A p, ∀ y ∈ A q, ¬ x ≤ y →
      U (x ⊓ y) p ≤ U x p + 2 * ε → U y q + 2 * ε < U (x ⊔ y) q)
    (herr : ∀ p, ∀ z ∈ A p, |F z p - U z p| ≤ ε)
    (ha : ∀ p, a p ∈ maximizers (Preference.ofUtility (F · p)) (A p)) :
    Monotone a := by
  intro p q hpq
  rcases hpq.lt_or_eq with hlt | rfl
  · refine (robust_maximizers_le_iff (u := (U · p)) (v := (U · q)) (S := A p) (T := A q)
      hε).mpr ?_ (F · p) (F · q) (herr p) (herr q) _ (ha p) _ (ha q)
    intro x hx y hy hxy
    obtain ⟨hi, hs⟩ := hA p q hlt hx hy
    rcases lt_or_ge (U x p + 2 * ε) (U (x ⊓ y) p) with h | h
    · exact Or.inl ⟨_, hi, h⟩
    · exact Or.inr ⟨_, hs, hmargin p q hlt x hx y hy hxy h⟩
  · exact le_rfl

end MathEconLib.ComparativeStatics
