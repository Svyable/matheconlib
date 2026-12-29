/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.DisasterNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The minimum subsidy across disaster treaties

Countries may redesign coverage on exit at the unrestricted pooled cost.
Fiscal and network constraints govern implementation of the grand treaty.
The outside fund can deliver directly to every country in every state.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterSubsidy

open InternationalReserve DisasterContributions DisasterNetwork StockChance
  MathEconLib.Probability

variable {I Ω : Type*} [Fintype I] (C : Finset I → ℝ) (cap : I → ℝ)
  (lim : Ω → I → I → ℝ) (c : I → Ω → ℝ) (ok : I → Set Ω → Prop)

/-- One schedule chosen before the shock and one reserve for all shocks. -/
def subsidies : Set ℝ :=
  {g | ∃ A : I → Set Ω, (∀ i, ok i (A i)) ∧ g ∈ grants C cap lim (bill c A)}

variable [Fintype Ω] [DecidableEq I] [DecidableEq Ω]

/-- Minimize over compliant schedules, maximizing the certified lower
bound separately for each. No exchange of the two extrema is required. -/
theorem optimum (hc : ∀ i w, 0 ≤ c i w) (hC : ∀ S, 0 ≤ C S)
    (hk : ∀ i, 0 ≤ cap i) (hl : ∀ w i j, 0 ≤ lim w i j) (hall : ∀ i, ok i Set.univ) :
    ∃ g, IsLeast (subsidies C cap lim c ok) g ∧
      IsLeast {v | ∃ A : I → Set Ω, (∀ i, ok i (A i)) ∧
        IsGreatest (values C cap lim (bill c A)) v} g := by
  have hn (A : I → Set Ω) (i : I) (w : Ω) : 0 ≤ bill c A i w := by
    unfold bill
    split
    · exact hc i w
    · exact le_rfl
  choose m hm hp using fun A => exact_grant C cap lim (bill c A)
    (fallback C cap lim _ hC hk hl (hn A))
  let T : Set (I → Set Ω) := {A | ∀ i, ok i (A i)}
  have ht : T.Nonempty := ⟨fun _ => Set.univ, hall⟩
  obtain ⟨_, ⟨A, ha, rfl⟩, best⟩ := attained (ht.image m) ((Set.toFinite T).image m)
  refine ⟨m A, ⟨⟨A, ha, (hm A).1⟩, ?_⟩, ⟨A, ha, hp A⟩, ?_⟩
  · rintro g ⟨B, hb, hg⟩
    exact (best ⟨B, hb, rfl⟩).trans ((hm B).2 hg)
  · rintro v ⟨B, hb, hv⟩
    exact (best ⟨B, hb, rfl⟩).trans (hv.2 (hp B).1)

omit [DecidableEq I] [DecidableEq Ω] [Fintype Ω] in
/-- The unconstrained financing gap remains a lower bound even when
some money can be stranded behind a closed border. -/
theorem pooled_floor (hC : IsLeast (costs c ok Finset.univ) (C Finset.univ))
    {b g : ℝ} (hb : IsLeast (gaps C) b) (hg : g ∈ subsidies C cap lim c ok) :
    b ≤ g := by
  obtain ⟨A, ha, hg⟩ := hg
  obtain ⟨x, hx, _, h⟩ := aggregate C cap lim _ hg
  have h1 := hC.2 ⟨A, fun i _ => ha i, h⟩
  have h2 : b ≤ C Finset.univ - ∑ i, x i := hb.2 ⟨x, hx, by rw [add_sub_cancel]⟩
  linarith

/-- Recover the exit costs from the original no-harm conditional standards
and solve the restricted treaty. The two sides use the same compliance rule. -/
theorem international_aid (p : FinDist Ω) (D : I → Set Ω) (δ : ℝ) (r x : I → ℝ)
    [Nonempty Ω] (hc : ∀ i w, 0 ≤ c i w) (hk : ∀ i, 0 ≤ cap i)
    (hl : ∀ w i j, 0 ≤ lim w i j) (hu : ∀ i, r i ≤ 1) :
    let rule := standard c p D δ r x
    ∃ K : Finset I → ℝ, (∀ S, IsLeast (costs c rule S) (K S)) ∧
      ∃ g, IsLeast (subsidies K cap lim c rule) g ∧
        IsLeast {v | ∃ A : I → Set Ω, (∀ i, rule i (A i)) ∧
          IsGreatest (values K cap lim (bill c A)) v} g := by
  have hall := universal c p D δ r x hu
  obtain ⟨K, hK, _⟩ := redesign c _ hc hall
  refine ⟨K, hK, optimum K cap lim c _ hc ?_ hk hl hall⟩
  intro S
  obtain ⟨A, _, h⟩ := (hK S).1
  obtain ⟨w⟩ := ‹Nonempty Ω›
  refine le_trans (Finset.sum_nonneg ?_) (h w)
  intro i _
  unfold bill
  split
  · exact hc i w
  · exact le_rfl

/-- Opposite shocks, with the larger bill in the first country. -/
def shock (i w : Bool) : ℝ := if i = w then (if i then 2 else 3) else 0

/-- Every incumbent bill is covered, so redesign cannot remove any promise. -/
def keep := standard shock TwoStocks.adverse (fun _ => Set.univ) (1 / 8)
  (fun _ => 1) (fun _ => 3)

def exitCost := peak shock (fun _ => Set.univ)

theorem mandatory {i : Bool} {A : Set Bool} (h : keep i A) : A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro w
  exact h.1 w (by cases w <;> cases i <;> norm_num [shock])

theorem keep_all (i : Bool) : keep i Set.univ :=
  universal _ _ _ _ _ _ (by intro j; exact le_rfl) i

theorem exit_exact (S : Finset Bool) : IsLeast (costs shock keep S) (exitCost S) := by
  refine ⟨⟨_, fun i _ => keep_all i, (peak_least _ _ _).1⟩, ?_⟩
  rintro g ⟨A, ha, hg⟩
  apply (peak_least shock (fun _ => Set.univ) S).2
  intro w
  refine le_trans (Finset.sum_le_sum ?_) (hg w)
  intro i hi
  simp [bill, mandatory (ha i hi)]

/-- With treasuries a and b at most one, a one-way link of capacity t
saves exactly min b t. The same contributions must handle the reverse shock. -/
theorem corridor (a b t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : 0 ≤ t) :
    IsLeast (subsidies exitCost (fun i => if i then b else a)
      (fun _ i j => if i && !j then t else 0) shock keep) (3 - a - min b t) := by
  let x := fun i : Bool => if i then b else a
  let f := fun w i j : Bool => if !w && i && !j then min b t else 0
  let z := fun w i : Bool => if i = w then (if w then 2 - b else 3 - a - min b t) else 0
  have hm := le_min hb ht
  have h1 := min_le_left b t
  have h2 := min_le_right b t
  have h3 : 2 - b ≤ 3 - a - min b t := by linarith
  have hx : acceptable exitCost x := by
    refine ⟨fun i => by cases i <;> simp [x, ha, hb], fun S => ?_⟩
    have h := add_le_add ((peak_least shock (fun _ => Set.univ) S).1 true)
      ((peak_least shock (fun _ => Set.univ) S).1 false)
    rw [← Finset.sum_add_distrib] at h
    have h' : ∑ i ∈ S, (x i + x i) ≤ exitCost S + exitCost S := by
      refine le_trans (Finset.sum_le_sum ?_) h
      intro i _
      cases i <;> simp [x, bill, shock] <;> linarith
    rw [Finset.sum_add_distrib] at h'
    linarith
  constructor
  · refine ⟨fun _ => Set.univ, keep_all, by linarith, x, f, z, hx, fun _ => le_rfl,
      ?_, ?_, ?_, ?_⟩
    · intro w i j
      cases w <;> cases i <;> cases j <;> simp [f, ht, hm, h2]
    · intro w i
      have h0 : 0 ≤ 3 - a - min b t := by linarith
      have h₀ : 0 ≤ 2 - b := by linarith
      cases w <;> cases i <;> simp [z, h0, h₀]
    · intro w
      cases w <;> simp [z, h3]
    · intro w i
      cases w <;> cases i <;> simp [x, z, f, bill, shock] <;> linarith
  · rintro g ⟨A, hA, hg⟩
    have he : A = fun _ => Set.univ := funext fun i => mandatory (hA i)
    subst A
    obtain ⟨y, _, hy, hd⟩ := aggregate _ _ _ _ hg
    have h := hd false
    have hy0 := hy false
    have hy1 := hy true
    simp [bill, shock] at h hy0 hy1
    obtain ⟨_, u, q, v, _, hu, hq, hv, hv', hd'⟩ := hg
    have h4 := hd' false false
    have h5 := hv' false
    have h6 := (hq false true false).2
    have h7 := hu false
    simp [bill, shock] at h4 h5 h6 h7
    rcases le_total b t with hl | hl
    · rw [min_eq_left hl]
      linarith
    · rw [min_eq_right hl]
      linarith [hv false true, (hq false false true).1]

end MathEconLib.Examples.DisasterSubsidy
