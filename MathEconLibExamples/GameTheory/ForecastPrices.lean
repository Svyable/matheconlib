/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.ForecastFunding
public import MathEconLibExamples.GameTheory.GrantPrices
import Mathlib.Tactic.Linarith

/-!
# Certifying the fiscal value of a forecast with one report

A single price vector for a single old report can certify the entire saving.
The informed authority supplies feasible allocations for all its reports.
The old authority cannot match their cost if the priced claim is strictly higher.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ForecastPrices

open Finset Probability GrantInterval ForecastFunding

variable {I Ω S T : Type*} [Fintype I] [Fintype S] [Fintype T]
variable (lo hi : I → ℝ) (v : Finset I → Ω → ℝ) (B : ℝ)

/-- Restrict all coalition claims to the states a report leaves possible. -/
def restricted (A : Set Ω) (C : Finset I) (ω : A) : ℝ := v C ω.val

/-- A payment plan chosen after learning the set of possible states. -/
def pays (A : Set Ω) (g : ℝ) : Prop := Funds lo hi (restricted v A) B g

/-- An allocation meeting more claims can be reused when some are ruled out. -/
theorem restrict_plan (A D : Set Ω) (h : A ⊆ D) (g : ℝ) :
    pays lo hi v B D g → pays lo hi v B A g := by
  rintro ⟨x, hx, he⟩
  obtain ⟨hb, hl, hc⟩ := (feasible_iff _ _ _ _ _).mp hx
  exact ⟨x, (feasible_iff _ _ _ _ _).mpr
    ⟨hb, hl, fun C ω => hc C ⟨ω.val, h ω.property⟩⟩, he⟩

private theorem ceilings (h : hi ∈ (program lo hi v B).feasible) (A : Set Ω) :
    hi ∈ (program lo hi (restricted v A) B).feasible := by
  obtain ⟨hb, hl, hc⟩ := (feasible_iff _ _ _ _ _).mp h
  exact (feasible_iff _ _ _ _ _).mpr ⟨hb, hl, fun C ω => hc C ω.val⟩

/-- The coalition program supplies all the required report-level intervals. -/
theorem schedule (h : hi ∈ (program lo hi v B).feasible) (P : Ω → FinDist S) :
    ∃ a, Schedule (pays lo hi v B) P ((∑ i, hi i) - B) a := by
  have aux (s : S) : ∃ m, m ≤ (∑ i, hi i) - B ∧
      ∀ g, pays lo hi v B (cell P s) g ↔ g ∈ Set.Icc m ((∑ i, hi i) - B) := by
    obtain ⟨x, hx, _, he⟩ := grant_interval _ _ _ _ (ceilings lo hi v B h (cell P s))
    have hf := ((program _ _ _ _).mem_solutions_iff.mp hx).1
    have hu := ((feasible_iff _ _ _ _ _).mp hf).2.1.2
    exact ⟨_, sub_le_sub_right (sum_le_sum fun i _ => hu i) B, he⟩
  exact Classical.axiomOfChoice aux

variable [Nonempty S] [Nonempty T]

/-- Total savings are nonnegative under any stochastic garbling. This comparison
allows arbitrary state spaces because only the sets of reports are finite. -/
theorem savings (h : hi ∈ (program lo hi v B).feasible)
    (P : Ω → FinDist S) (K : S → FinDist T) :
    ∃ m n, IsLeast {g | Guarantees (pays lo hi v B) P g} m ∧
      IsLeast {g | Guarantees (pays lo hi v B) (fun ω => FinDist.finMixture (P ω) K) g} n ∧
      m ≤ n := by
  obtain ⟨a, ha⟩ := schedule lo hi v B h P
  obtain ⟨b, hb⟩ := schedule lo hi v B h (fun ω => FinDist.finMixture (P ω) K)
  exact ⟨_, _, ha.least, hb.least,
    worst_le_of_garbling (restrict_plan lo hi v B) K ha hb⟩

/-- One worst report and a matching price certificate attain the common minimum. -/
theorem witness (h : hi ∈ (program lo hi v B).feasible) (P : Ω → FinDist S)
    [∀ s, Fintype (cell P s)] :
    ∃ (s : S) (p : Row I (cell P s) → ℝ),
      Certifies lo hi (restricted v (cell P s)) B p ∧
      IsLeast {g | Guarantees (pays lo hi v B) P g}
        (pricedGrant lo hi (restricted v (cell P s)) B p) := by
  obtain ⟨a, ha⟩ := schedule lo hi v B h P
  obtain ⟨s, _, hs⟩ := exists_mem_eq_sup' univ_nonempty a
  obtain ⟨p, hp, _, hf, _, he⟩ := attained_grant _ _ _ _ (ceilings lo hi v B h (cell P s))
  have h₁ := (((ha s).2 _).mp hf).1
  have h₂ := ((he _).mp (((ha s).2 _).mpr ⟨le_rfl, (ha s).1⟩)).1
  exact ⟨s, p, hp, by rw [le_antisymm h₂ h₁, ← hs]; exact ha.least⟩

omit [Nonempty S] in
/-- To justify buying a forecast, exhibit one feasible informed budget and a
priced old report covering that budget plus the fee. The test is also necessary. -/
theorem purchase_iff (h : hi ∈ (program lo hi v B).feasible)
    (P : Ω → FinDist S) (Q : Ω → FinDist T) [∀ t, Fintype (cell Q t)] (fee : ℝ) :
    (∃ g, Guarantees (pays lo hi v B) P g ∧
      ∀ z, Guarantees (pays lo hi v B) Q z → g + fee ≤ z) ↔
    ∃ g, Guarantees (pays lo hi v B) P g ∧
      ∃ (t : T) (p : Row I (cell Q t) → ℝ),
        Certifies lo hi (restricted v (cell Q t)) B p ∧
        g + fee ≤ pricedGrant lo hi (restricted v (cell Q t)) B p := by
  constructor
  · rintro ⟨g, hg, he⟩
    obtain ⟨t, p, hp, hm⟩ := witness lo hi v B h Q
    exact ⟨g, hg, t, p, hp, he _ hm.1⟩
  · rintro ⟨g, hg, t, p, hp, he⟩
    exact ⟨g, hg, fun z hz => he.trans (grant_lower_bound _ _ _ _ _ hp z (hz t))⟩

end MathEconLib.Examples.ForecastPrices
