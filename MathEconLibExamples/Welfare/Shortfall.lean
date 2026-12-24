/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Income floors and insurance deductibles

The same lower-tail test prices two policies on a finite population. A transfer agency can
observe income and target households without administrative costs. An insurer observes losses
and pays the entire excess above the deductible. Budgets are expectations per person or policy.
Neither calculation assumes equal weights or rules out ties at the threshold.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples

variable {α : Type*} [Fintype α] (d : FinDist α)

private theorem shortfall_le_iff (x : α → ℝ) (z b : ℝ) :
    d.expect (fun i ↦ max (z - x i) 0) ≤ b ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, p * z - d.bottomMass x p ≤ b := by
  constructor
  · intro hb p hp
    obtain ⟨w, hw, he⟩ := d.exists_mem_partialWeights_bottomMass_eq x hp
    obtain ⟨hw0, hwd, hsum⟩ := mem_partialWeights.mp hw
    apply le_trans _ hb
    rw [he, ← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib, expect_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw0 i)).trans
      (mul_le_mul_of_nonneg_right (hwd i) (le_max_right _ 0))
  · intro h
    have hu : d.probEvent {i | x i < z} ≤ d.probEvent {i | x i ≤ z} :=
      d.probEvent_mono (by
        intro i hi
        change x i < z at hi
        change x i ≤ z
        exact hi.le)
    have hh := h _ ⟨d.probEvent_nonneg {i | x i < z}, d.probEvent_le_one _⟩
    rw [d.bottomMass_cutoff_eq x le_rfl hu, sub_sub_cancel] at hh
    exact hh

/-- Nonnegative transfers can bring everyone to the poverty line within budget exactly
when the budget covers the aggregate gap of every bottom fraction of the population. -/
theorem incomeFloor_feasible_iff (income : α → ℝ) (line budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧ (∀ i, line ≤ income i + pay i) ∧
      d.expect pay ≤ budget) ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, p * line - d.bottomMass income p ≤ budget := by
  rw [← shortfall_le_iff]
  constructor
  · rintro ⟨pay, h0, hfloor, hb⟩
    refine (d.expect_mono _ pay fun i ↦ max_le ?_ (h0 i)).trans hb
    linarith only [hfloor i]
  · intro hb
    refine ⟨fun i ↦ max (line - income i) 0, fun i ↦ le_max_right _ _, fun i ↦ ?_, hb⟩
    linarith only [le_max_left (line - income i) (0 : ℝ)]

/-- The expected indemnity fits a premium exactly when every upper fraction of losses,
net of its deductible bill, fits that premium. Negating losses selects the upper tail. -/
theorem deductible_covered_iff (loss : α → ℝ) (deductible premium : ℝ) :
    d.expect (fun i ↦ max (loss i - deductible) 0) ≤ premium ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        -d.bottomMass (fun i ↦ -loss i) p - p * deductible ≤ premium := by
  have hneg (i : α) : -deductible - -loss i = loss i - deductible := by linarith
  have htail (p x : ℝ) : p * -deductible - x = -x - p * deductible := by
    rw [mul_neg]
    linarith
  simpa only [hneg, htail] using
    shortfall_le_iff d (fun i ↦ -loss i) (-deductible) premium

section Cliffs

variable (earn net : α → ℝ) (rate : ℝ)

/-- Minimum supplement at a given earnings point to preserve a specified fraction
of gross earnings gains. Here net is disposable income before supplements. -/
noncomputable def cliffTopUp (i : α) : ℝ := by
  classical
  exact (Finset.univ.filter fun j ↦ earn j ≤ earn i).sup'
    ⟨i, by simp⟩ (fun j ↦ net j + rate * (earn i - earn j) - net i)

private theorem cliffTopUp_le_iff (i : α) (c : ℝ) :
    cliffTopUp earn net rate i ≤ c ↔
      ∀ j, earn j ≤ earn i → net j + rate * (earn i - earn j) - net i ≤ c := by
  classical
  unfold cliffTopUp
  constructor
  · intro h j hj
    apply le_trans _ h
    have hm : j ∈ Finset.univ.filter (fun a ↦ earn a ≤ earn i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.le_sup' (fun a ↦ net a + rate * (earn i - earn a) - net i) hm
  · intro h
    refine Finset.sup'_le _ _ ?_
    intro j hj
    exact h j (Finset.mem_filter.mp hj).2

private theorem lower_bound (i j : α) (h : earn j ≤ earn i) :
    net j + rate * (earn i - earn j) - net i ≤ cliffTopUp earn net rate i :=
  (cliffTopUp_le_iff earn net rate i _).mp le_rfl j h

/-- The least supplement is feasible simultaneously for every earnings comparison,
including comparisons between tied earnings. At rate zero this removes all downward jumps. -/
theorem cliffTopUp_feasible :
    (∀ i, 0 ≤ cliffTopUp earn net rate i) ∧
    ∀ i j, earn i ≤ earn j →
      net i + cliffTopUp earn net rate i + rate * (earn j - earn i) ≤
        net j + cliffTopUp earn net rate j := by
  constructor
  · intro i
    simpa using lower_bound earn net rate i i le_rfl
  · intro i j hij
    have hi : cliffTopUp earn net rate i ≤
        net j + cliffTopUp earn net rate j - net i - rate * (earn j - earn i) := by
      apply (cliffTopUp_le_iff earn net rate i _).mpr
      intro k hk
      have h := lower_bound earn net rate j k (hk.trans hij)
      simp only [mul_sub] at h ⊢
      linarith only [h]
    linarith only [hi]

/-- Exact budget for a supplement-only reform on a finite earnings grid.
No upper bound on the supplement is imposed. -/
theorem cliffRepair_feasible_iff (budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧
      (∀ i j, earn i ≤ earn j →
        net i + pay i + rate * (earn j - earn i) ≤ net j + pay j) ∧
      d.expect pay ≤ budget) ↔ d.expect (cliffTopUp earn net rate) ≤ budget := by
  constructor
  · rintro ⟨pay, h0, hgain, hb⟩
    refine (d.expect_mono _ pay ?_).trans hb
    intro i
    apply (cliffTopUp_le_iff earn net rate i _).mpr
    intro j hj
    linarith only [hgain j i hj, h0 j]
  · intro hb
    obtain ⟨h0, hgain⟩ := cliffTopUp_feasible earn net rate
    exact ⟨_, h0, hgain, hb⟩

/-- A cliff can require a supplement even after net income has started rising again.
The last point needs two units despite gaining one unit on the previous point. -/
theorem cliff_persists_after_recovery :
    cliffTopUp (fun i : Fin 3 ↦ (i.val : ℝ))
      (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else 1) 0 2 = 2 := by
  apply le_antisymm
  · apply (cliffTopUp_le_iff _ _ _ _ _).mpr
    intro j _
    fin_cases j <;> norm_num
  · have h := lower_bound (fun i : Fin 3 ↦ (i.val : ℝ))
      (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else 1) 0 2 0 (by norm_num)
    norm_num at h ⊢
    exact h

end Cliffs

end MathEconLib.Probability.FinDist.Examples
