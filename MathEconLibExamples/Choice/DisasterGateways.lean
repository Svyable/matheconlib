/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.AidReserve
public import MathEconLibExamples.Choice.DisasterTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Disaster treaties when only some countries can receive aid

The coverage events and domestic contributions must be fixed before the state
is known. The failure witness is allowed to depend on both of these choices.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterGateways

open InternationalReserve DisasterContributions DisasterSubsidy AidReserve AidEntry
  StockChance MathEconLib.Probability

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
  (C : Finset I → ℝ) (cap : I → ℝ) (L : Ω → I → I → ℝ)
  (E : Ω → Finset I) (c : I → Ω → ℝ) (ok : I → Set Ω → Prop)

/-- One compliant treaty and one domestic funding vector for all states. -/
def reserves : Set ℝ :=
  {g | ∃ A : I → Set Ω, (∀ i, ok i (A i)) ∧ g ∈ budgets C cap L E (bill c A)}

/-- A cut inaccessible to direct aid defeats each joint choice. -/
def blocked : Prop :=
  ∀ A : I → Set Ω, (∀ i, ok i (A i)) → ∀ x ∈ allowed C cap,
    ∃ w S, Disjoint S (E w) ∧ incoming (L w) S < ∑ i ∈ S, (bill c A i w - x i)

theorem failure_iff [Finite Ω] (hL : ∀ w i j, 0 ≤ L w i j) :
    reserves C cap L E c ok = ∅ ↔ blocked C cap L E c ok := by
  constructor
  · intro h A ha
    apply (impossible C cap L E _ hL).mp
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    have he : g ∈ reserves C cap L E c ok := ⟨A, ha, hg⟩
    rw [h] at he
    exact he
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro g ⟨A, ha, hg⟩
    rw [(impossible C cap L E _ hL).mpr (h A ha)] at hg
    exact hg

variable [Fintype Ω] [Nonempty Ω]

omit [Fintype Ω] in
/-- Every restricted plan works under the original free-entry convention. -/
theorem free_entry : reserves C cap L E c ok ⊆ subsidies C cap L c ok := by
  rintro g ⟨A, ha, x, ⟨⟨hx, hk⟩, hc⟩, h⟩
  choose z f hz hf hb hd using h
  obtain ⟨w⟩ := ‹Nonempty Ω›
  refine ⟨A, ha, (Finset.sum_nonneg fun i _ => (hz w).1 i).trans (hb w),
    x, f, z, ⟨hx, hc⟩, hk, fun u i j => ⟨(hf u).1 i j, (hf u).2 i j⟩,
    fun u i => (hz u).1 i, hb, ?_⟩
  intro u i
  have e := hd u i
  unfold AidEntry.residual at e
  linarith

/-- Discard impossible schedules before minimizing over the remaining menu. -/
theorem optimal (hL : ∀ w i j, 0 ≤ L w i j) (h : ¬ blocked C cap L E c ok) :
    ∃ (A : I → Set Ω) (x : I → ℝ), (∀ i, ok i (A i)) ∧
      x ∈ viable C cap L E (bill c A) ∧
      IsLeast (reserves C cap L E c ok) (worst L (bill c A) x) := by
  let T := {A : I → Set Ω | (∀ i, ok i (A i)) ∧ (viable C cap L E (bill c A)).Nonempty}
  obtain ⟨g, A, ha, hg⟩ := Set.nonempty_iff_ne_empty.mpr
    (mt (failure_iff C cap L E c ok hL).mp h)
  obtain ⟨x, hx, _⟩ := (budget_iff _ _ _ _ _ hL _).mp hg
  let t : T := ⟨A, ha, x, hx⟩
  choose y hy hm using fun B : T => AidReserve.minimum C cap L E (bill c B.val) hL B.2.2
  let cost := fun B : T => worst L (bill c B.val) (y B)
  have ne : (Set.range cost).Nonempty := ⟨_, t, rfl⟩
  obtain ⟨_, ⟨B, rfl⟩, best⟩ := attained ne (Set.finite_range cost)
  refine ⟨B.val, y B, B.2.1, hy B, ⟨B.val, B.2.1, (hm B).1⟩, ?_⟩
  rintro b ⟨V, hv, he⟩
  obtain ⟨v, hv', _⟩ := (budget_iff _ _ _ _ _ hL _).mp he
  let W : T := ⟨V, hv, v, hv'⟩
  exact (best ⟨W, rfl⟩).trans ((hm W).2 he)

/-- Use the pooled outside options of the same no-harm treaty, even when
the implementation constraints prevent every compliant schedule. -/
theorem treaty_result (p : FinDist Ω) (D : I → Set Ω) (δ : ℝ) (r old : I → ℝ)
    (hc : ∀ i w, 0 ≤ c i w) (hu : ∀ i, r i ≤ 1) (hL : ∀ w i j, 0 ≤ L w i j) :
    let rule := standard c p D δ r old
    ∃ K : Finset I → ℝ, (∀ S, IsLeast (costs c rule S) (K S)) ∧
      ((reserves K cap L E c rule = ∅ ↔ blocked K cap L E c rule) ∧
        (¬ blocked K cap L E c rule →
          ∃ (A : I → Set Ω) (x : I → ℝ), (∀ i, rule i (A i)) ∧
            x ∈ viable K cap L E (bill c A) ∧
            IsLeast (reserves K cap L E c rule) (worst L (bill c A) x))) := by
  obtain ⟨K, hK, _⟩ := redesign c _ hc (universal c p D δ r old hu)
  exact ⟨K, hK, failure_iff K cap L E c _ hL, optimal K cap L E c _ hL⟩

/-- In the two-country corridor of DisasterSubsidy only the second
treasury can receive relief. Cash for the first must cross the border. -/
def one_port (a b t : ℝ) : Set ℝ :=
  reserves exitCost (fun i => if i then b else a)
    (fun _ i j => if i && !j then t else 0) (fun _ => {true}) shock keep

/-- A hard access threshold and a distinct funding threshold, both inclusive. -/
theorem threshold (a b t g : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) :
    g ∈ one_port a b t ↔ 3 - a ≤ t ∧ 3 - a - b ≤ g := by
  constructor
  · intro h
    have low := (corridor a b t ha ha' hb hb' ht).2 (free_entry _ _ _ _ _ _ h)
    obtain ⟨A, hA, x, ⟨⟨_, hx⟩, _⟩, he⟩ := h
    obtain ⟨z, f, hz, hf, _, hd⟩ := he false
    have hz0 := hz.2 false
    have h1 := hd false
    have h2 := hf.2 true false
    have h3 := hx false
    have h4 : 0 ≤ f false true := hf.1 false true
    norm_num [AidEntry.residual, bill, shock, mandatory (hA false)] at hz0 h1 h2 h3
    exact ⟨by linarith, by linarith [min_le_left b t]⟩
  · rintro ⟨ht', hg⟩
    let x := fun i : Bool => if i then b else a
    have hx : x ∈ allowed exitCost x := by
      refine ⟨⟨fun i => ?_, le_rfl⟩, fun S => ?_⟩
      · change 0 ≤ x i
        cases i <;> simp [x, ha, hb]
      · have h := add_le_add ((peak_least shock (fun _ => Set.univ) S).1 true)
          ((peak_least shock (fun _ => Set.univ) S).1 false)
        rw [← Finset.sum_add_distrib] at h
        have h' : ∑ i ∈ S, (x i + x i) ≤ exitCost S + exitCost S := by
          refine le_trans (Finset.sum_le_sum ?_) h
          intro i _
          cases i <;> simp [x, bill, shock] <;> linarith
        rw [Finset.sum_add_distrib] at h'
        linarith
    refine ⟨fun _ => Set.univ, keep_all, x, hx, fun w => ?_⟩
    let z := fun i : Bool => if i then 3 - a - b else 0
    let f := fun i j : Bool => if !w && i && !j then 3 - a else 0
    refine ⟨z, f, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simpa [z] using hg, ?_⟩
    · intro i
      change 0 ≤ z i
      cases i <;> simp [z]
      · linarith
    · intro i
      cases i <;> simp [z, hg]
    · intro i j
      change 0 ≤ f i j
      unfold f
      split <;> linarith
    · intro i j
      cases w <;> cases i <;> cases j <;> simp [f, ht, ht']
    · intro i
      cases w <;> cases i <;> norm_num [AidEntry.residual, bill, shock, f, x, z] <;> linarith

end MathEconLib.Examples.DisasterGateways
