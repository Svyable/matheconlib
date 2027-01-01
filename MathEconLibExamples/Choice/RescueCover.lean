/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.CommittedClearing
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Prod

/-!
# Reporting simultaneous bank–asset shortfalls

Each affected node loses its entire unit of external cash. At most k nodes
are affected at once. A report selects the rescue plan before settlement.
A real-valued allocation for a report can be replaced by funding exactly the
nodes where it pays at least one unit. Consequently the precise combinatorial
object is a family of omitted sets, one for each possible report.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

/-- Guarantee unit settlement with a report drawn from L, under every
simultaneous shortfall of up to k units at distinct nodes. Both the budget
and all individual cash injections may be real-valued. -/
def ShockInsurable (B A L : Type*) [Fintype B] [Fintype A] [DecidableEq (B × A)]
    (k : ℕ) (R : ℝ) : Prop :=
  ∃ g : {D : Finset (B × A) // D.card ≤ k} → L,
    ReportedBudget 0 (fun D i => if i ∈ D.val then 0 else 1) 1 0 1 g R

/-- The omitted nodes for each report must save at least the budget gap,
and every admissible shock must avoid one of those omitted sets. -/
theorem shock_insurable_real_iff (B A L : Type*) [Fintype B] [Fintype A] [DecidableEq (B × A)]
    (k K : ℕ) {R : ℝ} (hlo : (K : ℝ) ≤ R) (hhi : R < (K : ℝ) + 1) :
    ShockInsurable B A L k R ↔
      ∃ O : L → Finset (B × A), (∀ l, Fintype.card (B × A) - K ≤ (O l).card) ∧
        ∀ D : Finset (B × A), D.card ≤ k → ∃ l, Disjoint D (O l) := by
  classical
  constructor
  · rintro ⟨g, h⟩
    unfold ReportedBudget CommittedBudget at h
    choose u hu hb hq using h
    let F (l : L) := Finset.univ.filter fun i => 1 ≤ u l i
    refine ⟨fun l => (F l)ᶜ, fun l => ?_, fun D hD => ?_⟩
    · have hc : ((F l).card : ℝ) ≤ R := by
        calc
          _ = ∑ i, if 1 ≤ u l i then (1 : ℝ) else 0 :=
            Finset.natCast_card_filter _ _
          _ ≤ ∑ i, u l i := Finset.sum_le_sum fun i _ => by
            split
            · assumption
            · exact hu l i
          _ ≤ _ := hb l
      rw [Finset.card_compl]
      have hlt : ((F l).card : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact hc.trans_lt hhi
      exact Nat.sub_le_sub_left (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)) _
    · let d : {D : Finset (B × A) // D.card ≤ k} := ⟨D, hD⟩
      refine ⟨g d, Finset.disjoint_left.mpr ?_⟩
      intro i hi
      have stepEq : min (1 : ℝ) (max 0
          ((if i ∈ D then 0 else 1) + u (g d) i + receipts 0 1 i)) = 1 :=
        congrFun (hq (g d) ⟨d, rfl⟩).1.2 i
      simp only [ite_eq_left hi, zero_add, receipts, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at stepEq
      have he := hu (g d) i
      exact fun hn => Finset.mem_compl.mp hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by grind⟩)
  · rintro ⟨O, ho, cover⟩
    choose g hg using fun d : {D : Finset (B × A) // D.card ≤ k} => cover d.val d.property
    refine ⟨g, fun l => ?_⟩
    let u (i : B × A) : ℝ := if i ∈ (O l)ᶜ then 1 else 0
    refine ⟨u, fun i => ?_, ?_, fun s => ?_⟩
    · unfold u
      split <;> simp
    · have hc : (O l)ᶜ.card ≤ K := by
        rw [Finset.card_compl]
        have := ho l
        omega
      simpa only [u, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        using! (Nat.cast_le.mpr hc).trans hlo
    · have hdis : Disjoint s.val.val (O l) := by
        have hs := hg s.val
        rw [s.property] at hs
        exact hs
      let c (i : B × A) : ℝ := if i ∈ s.val.val then 0 else 1
      have hq : clears 0 1 (c + u) 0 1 := by
        refine ⟨by simp, funext fun i => ?_⟩
        by_cases hi : i ∈ s.val.val
        · have hh := Finset.disjoint_left.mp hdis hi
          simp [step, c, hi, u, hh, receipts]
        · simp [step, c, hi, u, receipts]
          split <;> norm_num
      exact ⟨hq, fun _ hp => unique 0 1 (c + u) 0 (by simp) (by simp) hp hq⟩

/-- At an integer appropriation the cover test uses natural arithmetic only. -/
theorem shock_insurable_iff (B A L : Type*) [Fintype B] [Fintype A] [DecidableEq (B × A)]
    (k K : ℕ) :
    ShockInsurable B A L k K ↔
      ∃ O : L → Finset (B × A), (∀ l, Fintype.card (B × A) - K ≤ (O l).card) ∧
        ∀ D : Finset (B × A), D.card ≤ k → ∃ l, Disjoint D (O l) :=
  shock_insurable_real_iff B A L k K le_rfl (by linarith)

end MathEconLib.Examples.Choice.InterbankClearing
