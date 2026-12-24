/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.InformationConstrainedRepair
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-size comparison certificates for sorted earnings

For the group-constrained repair model, adjusted net income must be monotone in earnings
and constant across each block of tied earnings. Consecutive comparisons and reverse
comparisons for adjacent ties suffice. This preserves the entire feasible set and hence
the same componentwise least payment and expected budget, not just feasibility.
-/

public section
namespace MathEconLib.Probability.FinDist.Examples.InformationRepair

/-- Consecutive sorted comparisons suffice for every earnings comparison,
provided tied consecutive points also satisfy the reverse inequality. -/
theorem all_comparisons_iff_adjacent {n : ℕ} (earn adj : Fin (n + 1) → ℝ)
    (hs : Monotone earn) :
    (∀ i j, earn i ≤ earn j → adj i ≤ adj j) ↔
    ∀ k : Fin n, adj k.castSucc ≤ adj k.succ ∧
      (earn k.castSucc = earn k.succ → adj k.succ ≤ adj k.castSucc) := by
  constructor
  · intro h k
    refine ⟨h _ _ (hs k.castSucc_lt_succ.le),?_⟩
    intro he
    exact h _ _ he.ge
  · intro h
    let R : Fin (n + 1) → Fin (n + 1) → Prop := fun i j ↦
      earn i ≤ earn j ∧ adj i ≤ adj j ∧ (earn i = earn j → adj j ≤ adj i)
    let _ : IsTrans (Fin (n + 1)) R := ⟨fun i j k hij hjk ↦ by
      refine ⟨hij.1.trans hjk.1,hij.2.1.trans hjk.2.1,?_⟩
      intro he
      have h₁ : earn i = earn j := le_antisymm hij.1 (hjk.1.trans (le_of_eq he.symm))
      have h₂ : earn j = earn k := h₁.symm.trans he
      exact (hjk.2.2 h₂).trans (hij.2.2 h₁)⟩
    have hc : ∀ i j : Fin (n + 1), i < j → R i j := by
      apply (Fin.liftFun_iff_succ R (f := fun i ↦ i)).2
      intro k
      exact ⟨hs k.castSucc_lt_succ.le,(h k).1,(h k).2⟩
    intro i j hij
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact (hc i j hlt).2.1
    · subst j
      exact le_rfl
    · exact (hc j i hgt).2.2 (le_antisymm (hs hgt.le) hij)

/-- The exact group repair feasible set is preserved by the sparse sorted certificate. -/
theorem feasible_iff_adjacent {n : ℕ} {G : Type*} (label : Fin (n + 1) → G)
    (earn net : Fin (n + 1) → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (hs : Monotone earn) :
    Feasible label earn net line rate pay ↔
      (∀ g, 0 ≤ pay g) ∧ (∀ i, line ≤ net i + pay (label i)) ∧
      (∀ k : Fin n,
        net k.castSucc + pay (label k.castSucc) + rate*(earn k.succ-earn k.castSucc) ≤
          net k.succ + pay (label k.succ) ∧
        (earn k.castSucc = earn k.succ →
          net k.succ + pay (label k.succ) ≤ net k.castSucc + pay (label k.castSucc))) := by
  let adj := fun i ↦ net i + pay (label i) - rate*earn i
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    have ha : ∀ i j, earn i ≤ earn j → adj i ≤ adj j := by
      intro i j hij
      dsimp [adj]
      linarith only [h.2.2 i j hij]
    have hv := (all_comparisons_iff_adjacent earn adj hs).1 ha
    intro k
    refine ⟨?_,?_⟩
    · have hh := (hv k).1
      dsimp [adj] at hh
      linarith only [hh]
    · intro he
      have hh := (hv k).2 he
      dsimp [adj] at hh
      rw [he] at hh
      linarith only [hh]
  · rintro ⟨h0,hf,hk⟩
    refine ⟨h0,hf,?_⟩
    have ha : ∀ k : Fin n, adj k.castSucc ≤ adj k.succ ∧
        (earn k.castSucc = earn k.succ → adj k.succ ≤ adj k.castSucc) := by
      intro k
      refine ⟨?_,?_⟩
      · dsimp [adj]
        linarith only [(hk k).1]
      · intro he
        dsimp [adj]
        rw [he]
        linarith only [(hk k).2 he]
    intro i j hij
    have hh := (all_comparisons_iff_adjacent earn adj hs).2 ha i j hij
    dsimp [adj] at hh
    linarith only [hh]

/-- Dropping the reverse edge on a tied pair gives a false comparison certificate. -/
example : (∀ k : Fin 1, (k.castSucc.val : ℝ) ≤ (k.succ.val : ℝ)) ∧
    ¬ (∀ i j : Fin 2, (0:ℝ) ≤ 0 → (i.val:ℝ) ≤ j.val) := by
  constructor
  · intro k
    exact_mod_cast (show k.castSucc.val ≤ k.succ.val from k.castSucc_lt_succ.le)
  · intro h
    have hh := h 1 0 (by norm_num)
    norm_num at hh


/-- A balanced collection of household comparisons cancels all group payments.
The witness can represent a cycle with repeated labels or comparisons, indexed by positions. -/
theorem comparison_cycle_budget_independent {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hp : Feasible label earn net line rate pay) :
    rate*(∑ k ∈ C, (earn (t k)-earn (s k))) ≤
      ∑ k ∈ C, (net (t k)-net (s k)) := by
  have h := Finset.sum_le_sum (fun k hk ↦ hp.2.2 (s k) (t k) (hC k hk))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  simp only [Finset.sum_sub_distrib] at h ⊢
  linarith only [h,balanced pay]

/-- Positive gross span certificates bound every enforceable retention rate. -/
theorem comparison_cycle_rate_le {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hspan : 0 < ∑ k ∈ C, (earn (t k)-earn (s k)))
    (hp : Feasible label earn net line rate pay) :
    rate ≤ (∑ k ∈ C, (net (t k)-net (s k))) /
      (∑ k ∈ C, (earn (t k)-earn (s k))) :=
  (le_div_iff₀ hspan).2
    (comparison_cycle_budget_independent label earn net line rate pay s t C hC balanced hp)

/-- A zero-span negative-net comparison cycle precludes every rate and every budget. -/
theorem comparison_zero_span_infeasible {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hspan : (∑ k ∈ C, (earn (t k)-earn (s k))) = 0)
    (hnet : (∑ k ∈ C, (net (t k)-net (s k))) < 0) :
    ¬ ∃ pay, Feasible label earn net line rate pay := by
  rintro ⟨pay,hp⟩
  have h := comparison_cycle_budget_independent label earn net line rate pay s t C hC balanced hp
  rw [hspan,mul_zero] at h
  exact (not_lt_of_ge h) hnet

end MathEconLib.Probability.FinDist.Examples.InformationRepair
