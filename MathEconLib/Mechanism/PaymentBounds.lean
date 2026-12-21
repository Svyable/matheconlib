/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.MinimumRegret
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Sharp regret with lower and upper payment bounds

A cap at report u implies an upper bound on the payment at every true type t,
via the deviation to u. Combine the tightest such bound with each payment floor
to obtain a second family of difference constraints. Both families spend one
unit of tolerance per edge.

Two copies of each report encode even a constraint from a type to itself as
a genuine deviation. Averaging the two copies recovers a potential on types.
Shifting that potential up to the floors and clipping it at the caps recovers
a feasible payment. This reduces bounded payments to the unrestricted theorem
of MinimumRegret, without changing the optimal tolerance.
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {T O : Type*} [Fintype T] (v : T → O → ℝ) (f : T → O) (L U : T → ℝ)

/-- At true type t, the tightest ceiling implied by all deviations when reports
are charged their caps, before adding the allowed regret. -/
noncomputable def deviationCeiling (t : T) : ℝ :=
  Finset.univ.inf' ⟨t, Finset.mem_univ t⟩ fun u => U u + misreportLoss v f u t

/-- The tighter of the direct loss and the cap-implied ceiling less the source floor. -/
noncomputable def boundedLoss (s t : T) : ℝ :=
  min (misreportLoss v f s t) (deviationCeiling v f U t - L s)

/-- Auxiliary valuation on two copies of each type. The outcome rule is the identity.
Distinct copies can expose a binding cap constraint even at the same original type. -/
noncomputable def boundedValuation (t s : T × Bool) : ℝ := by
  classical
  exact if t = s then 0 else -boundedLoss v f L U s.1 t.1

private theorem cross_value (s t : T) (b : Bool) :
    boundedValuation v f L U (t, b) (s, !b) = -boundedLoss v f L U s t := by
  cases b <;> simp [boundedValuation]

private theorem feasible_lift (p : T → ℝ) (ε : ℝ) (hp : ∀ t, L t ≤ p t ∧ p t ≤ U t)
    (hr : RegretAtMost v f p ε) :
    RegretAtMost (boundedValuation v f L U) id (fun i => p i.1) ε := by
  classical
  intro t s
  have hd (u : T) : p t.1 ≤ p u + misreportLoss v f u t.1 + ε := by
    unfold misreportLoss
    linarith [hr t.1 u]
  have hc : p t.1 - ε ≤ deviationCeiling v f U t.1 := by
    exact Finset.le_inf' (s := Finset.univ) ⟨t.1, Finset.mem_univ _⟩
      (fun u => U u + misreportLoss v f u t.1) fun u _ => by
        linarith [hd u, (hp u).2]
  have h : p t.1 - p s.1 - ε ≤ boundedLoss v f L U s.1 t.1 :=
    le_min (by linarith [hd s.1]) (by linarith [(hp s.1).1])
  by_cases he : t = s
  · subst s
    have hε : 0 ≤ ε := by linarith [hr t.1 t.1]
    exact le_add_of_nonneg_right hε
  · simp [boundedValuation, he]
    linarith

private theorem feasible_recover (hLU : ∀ t, L t ≤ U t) (anchor : T) (ε : ℝ)
    (r : T × Bool → ℝ) (hr : RegretAtMost (boundedValuation v f L U) id r ε) :
    ∃ p, (∀ t, L t ≤ p t ∧ p t ≤ U t) ∧ RegretAtMost v f p ε := by
  classical
  let q := fun t => (r (t, true) + r (t, false)) / 2
  have edge (s t : T) : q t - q s ≤ boundedLoss v f L U s t + ε := by
    have h0 := hr (t, false) (s, true)
    have h1 := hr (t, true) (s, false)
    have self (x : T × Bool) : boundedValuation v f L U x x = 0 := by
      simp [boundedValuation]
    simp only [id_eq, self] at h0 h1
    rw [show boundedValuation v f L U (t, false) (s, true) = _ from
      cross_value v f L U s t false] at h0
    rw [show boundedValuation v f L U (t, true) (s, false) = _ from
      cross_value v f L U s t true] at h1
    unfold q
    linarith
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun i => L i - q i)
    ⟨anchor, Finset.mem_univ anchor⟩
  let z := fun t => q t + (L a - q a)
  let p := fun t => min (U t) (z t)
  refine ⟨p, fun t => ⟨le_min (hLU t) ?_, min_le_left _ _⟩, fun t s => ?_⟩
  · unfold z
    linarith [ha t (Finset.mem_univ t)]
  · have hc : deviationCeiling v f U t ≤ U s + misreportLoss v f s t :=
      Finset.inf'_le (fun u => U u + misreportLoss v f u t) (Finset.mem_univ s)
    have h₁ : q t - q a ≤ deviationCeiling v f U t - L a + ε :=
      (edge a t).trans (add_le_add (min_le_right _ _) le_rfl)
    have h₂ : q t - q s ≤ misreportLoss v f s t + ε :=
      (edge s t).trans (add_le_add (min_le_left _ _) le_rfl)
    have ht : p t ≤ z t := min_le_right _ _
    have hps : p t - misreportLoss v f s t - ε ≤ p s := by
      apply le_min
      · unfold z at ht
        linarith
      · unfold z at ht ⊢
        linarith
    unfold misreportLoss at hps
    linarith

/-- Exact feasibility transfer. Floors and caps are hard constraints and ε is spent
only on the original incentive comparisons. -/
theorem exists_bounded_payment_iff (hLU : ∀ t, L t ≤ U t) (anchor : T) (ε : ℝ) :
    (∃ p, (∀ t, L t ≤ p t ∧ p t ≤ U t) ∧ RegretAtMost v f p ε) ↔
      ∃ r, RegretAtMost (boundedValuation v f L U) id r ε := by
  constructor
  · rintro ⟨p, hp, hr⟩
    exact ⟨_, feasible_lift v f L U p ε hp hr⟩
  · rintro ⟨r, hr⟩
    exact feasible_recover v f L U hLU anchor ε r hr

/-- A simple cycle on the doubled space certifies the exact least regret attainable
under arbitrary compatible pointwise floors and caps. -/
theorem minimumRegret_bounded (hLU : ∀ t, L t ≤ U t) (anchor : T) :
    ∃ a l, (a :: l).Nodup ∧
      IsLeast {ε | ∃ p, (∀ t, L t ≤ p t ∧ p t ≤ U t) ∧ RegretAtMost v f p ε}
        (cycleRegret (boundedValuation v f L U) id a l) ∧
      IsGreatest {x | ∃ b k, x = cycleRegret (boundedValuation v f L U) id b k}
        (cycleRegret (boundedValuation v f L U) id a l) := by
  obtain ⟨a, l, hn, hmin, hmax⟩ := minimumRegret (boundedValuation v f L U) id (anchor, false)
  obtain ⟨r, _, hr⟩ := hmin.1
  refine ⟨a, l, hn, ⟨(exists_bounded_payment_iff v f L U hLU anchor _).2 ⟨r, hr⟩, ?_⟩, hmax⟩
  intro ε hε
  exact (exists_payment_regretAtMost_iff _ _ ε).1
    ((exists_bounded_payment_iff v f L U hLU anchor ε).1 hε) a l hn

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
