/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.GibbsBudgetMonotone
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact worst case for every global budget

Let `m` be the least payoff on the support of the reference law `d`, and `A` the event where it
is attained. As the risk-sensitivity parameter `γ` grows, the Gibbs tilt `Q_γ ∝ d · exp (-γ x)`
concentrates on `A`, and its budget `KL(Q_γ ‖ d)` rises continuously from `0` to `-log d(A)`.
So every budget is spent exactly by some Gibbs tilt or saturates:

* `tendsto_gibbsBudget_atTop`: `KL(Q_γ ‖ d) → -log d(A)` as `γ → ∞`;
* `exists_gibbsBudget_eq`: every `K ∈ [0, -log d(A))` equals `KL(Q_γ ‖ d)` for some `γ ≥ 0`;
* `exists_gibbs_optimizer`: for `0 < K < -log d(A)` the Gibbs tilt at that `γ > 0` is an exact
  minimizer of the expected payoff over the global budget set;
* `isLeast_expect_klBudgetSet_zero`: at `K = 0` the reference law is the only feasible law;
* `exists_isLeast_expect_klBudgetSet`: **Every budget has an exact worst case.** For every
  `K ≥ 0` the worst expected payoff over the budget set is attained: by `d` at `K = 0`, by a
  Gibbs tilt below saturation, and by `d` conditioned on `A` from `K = -log d(A)` on
  (`isLeast_expect_klBudgetSet_of_saturated`).

This is the classical Lagrangian picture of the KL-constrained problem (Hansen and Sargent's
constraint and multiplier preferences, after Donsker and Varadhan). No novelty is claimed.
-/

@[expose] public section

open BigOperators Filter Topology
open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α]

/-- Partition sum shifted by the minimum payoff, `Σ d(a) exp (-(x(a) - m) γ)`. -/
noncomputable def shiftedZ (d : FinDist α) (x : α → ℝ) (m γ : ℝ) : ℝ :=
  ∑ a, d.pmf a * Real.exp (-((x a - m) * γ))

/-- Shifted first moment, `Σ d(a) (x(a) - m) γ exp (-(x(a) - m) γ)`. -/
noncomputable def shiftedV (d : FinDist α) (x : α → ℝ) (m γ : ℝ) : ℝ :=
  ∑ a, d.pmf a * ((x a - m) * γ * Real.exp (-((x a - m) * γ)))

variable (d : FinDist α) (x : α → ℝ)

lemma shiftedZ_pos (m γ : ℝ) : 0 < shiftedZ d x m γ := by
  have h := expect_exp_pos d (fun a ↦ -((x a - m) * γ))
  rw [expect_eq_sum] at h
  exact h.trans_eq (Finset.sum_congr rfl fun a _ ↦ smul_eq_mul _ _)

/-- The Gibbs budget in shifted coordinates. -/
lemma gibbsBudget_eq_shifted (m γ : ℝ) :
    gibbsBudget γ d x = -(shiftedV d x m γ / shiftedZ d x m γ) - Real.log (shiftedZ d x m γ) := by
  have hW := shiftedZ_pos d x m γ
  have hE : 0 < Real.exp (-γ * m) := Real.exp_pos _
  have hW' := hW.ne'
  have hE' := hE.ne'
  have hsplit : ∀ a, -γ * x a = -γ * m + -((x a - m) * γ) := fun a ↦ by ring
  have hZ : gibbsZ d x γ = Real.exp (-γ * m) * shiftedZ d x m γ := by
    rw [gibbsZ, shiftedZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsplit a, Real.exp_add]
    ring
  have hN : γ * gibbsN d x γ =
      γ * m * gibbsZ d x γ + Real.exp (-γ * m) * shiftedV d x m γ := by
    rw [gibbsN, gibbsZ, shiftedV, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsplit a, Real.exp_add]
    ring
  have h1 : -γ * (gibbsN d x γ / gibbsZ d x γ) =
      -(γ * m) - shiftedV d x m γ / shiftedZ d x m γ := by
    rw [show -γ * (gibbsN d x γ / gibbsZ d x γ) = -(γ * gibbsN d x γ) / gibbsZ d x γ by ring,
      hN, hZ]
    field_simp
    ring
  have h2 : Real.log (gibbsZ d x γ) = -γ * m + Real.log (shiftedZ d x m γ) := by
    rw [hZ, Real.log_mul hE' hW', Real.log_exp]
  rw [gibbsBudget_eq, h1, h2]
  ring

/-- The Gibbs budget vanishes at `γ = 0`. -/
lemma gibbsBudget_zero : gibbsBudget 0 d x = 0 := by
  have hZ : gibbsZ d x 0 = 1 := by
    rw [gibbsZ]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact d.sum_one
  rw [gibbsBudget_eq, hZ, Real.log_one]
  ring

variable {d x} {m : ℝ}

lemma tendsto_shiftedZ (hmin : ∀ a ∈ d.support, m ≤ x a) :
    Tendsto (shiftedZ d x m) atTop (𝓝 (d.probEvent (minEvent d x m))) := by
  have hterm : ∀ a, Tendsto (fun γ ↦ d.pmf a * Real.exp (-((x a - m) * γ))) atTop
      (𝓝 (if a ∈ minEvent d x m then d.pmf a else 0)) := by
    intro a
    by_cases hA : a ∈ minEvent d x m
    · rw [ite_eq_left hA]
      obtain ⟨-, hxa⟩ := hA
      simp only [hxa, sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
    · rw [ite_eq_right hA]
      rcases eq_or_lt_of_le (d.nonneg a) with h0 | hpos
      · simp only [← h0, zero_mul]
        exact tendsto_const_nhds
      · have hle := hmin a ((mem_support d).2 hpos)
        have hne : x a ≠ m := fun h ↦ hA (mem_minEvent.2 ⟨hpos, h⟩)
        have hc : 0 < x a - m := sub_pos.2 (lt_of_le_of_ne hle (Ne.symm hne))
        have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (d.pmf a)
        rw [mul_zero] at h
        exact h
  have h := tendsto_finsetSum Finset.univ fun a _ ↦ hterm a
  rw [probEvent_eq_sum_ite]
  exact h

lemma tendsto_shiftedV (hmin : ∀ a ∈ d.support, m ≤ x a) :
    Tendsto (shiftedV d x m) atTop (𝓝 0) := by
  have hterm : ∀ a, Tendsto (fun γ ↦ d.pmf a * ((x a - m) * γ * Real.exp (-((x a - m) * γ))))
      atTop (𝓝 0) := by
    intro a
    rcases eq_or_lt_of_le (d.nonneg a) with h0 | hpos
    · simp only [← h0, zero_mul]
      exact tendsto_const_nhds
    · rcases eq_or_lt_of_le (sub_nonneg.2 (hmin a ((mem_support d).2 hpos))) with hc | hc
      · simp only [← hc, zero_mul, mul_zero]
        exact tendsto_const_nhds
      · have hl := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simp only [pow_one] at hl
        have h := (hl.comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (d.pmf a)
        rw [mul_zero] at h
        exact h
  have h := tendsto_finsetSum Finset.univ fun a _ ↦ hterm a
  rw [Finset.sum_const_zero] at h
  exact h

/-- **Limit of the Gibbs budget.** As `γ → ∞`, `KL(Q_γ ‖ d) → -log d(A)`. -/
theorem tendsto_gibbsBudget_atTop {a₀ : α} (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) :
    Tendsto (fun γ ↦ gibbsBudget γ d x) atTop
      (𝓝 (-Real.log (d.probEvent (minEvent d x m)))) := by
  have hA : 0 < d.probEvent (minEvent d x m) :=
    ha₀.trans_le (d.pmf_le_probEvent _ (mem_minEvent.2 ⟨ha₀, hx₀⟩))
  have hlim := ((tendsto_shiftedV hmin).div (tendsto_shiftedZ hmin) hA.ne').neg.sub
    ((tendsto_shiftedZ hmin).log hA.ne')
  rw [zero_div, neg_zero, zero_sub] at hlim
  exact hlim.congr fun γ ↦ (gibbsBudget_eq_shifted d x m γ).symm

/-- **Every budget below saturation is a Gibbs budget.** -/
theorem exists_gibbsBudget_eq {a₀ : α} (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : K < -Real.log (d.probEvent (minEvent d x m))) :
    ∃ γ, 0 ≤ γ ∧ gibbsBudget γ d x = K := by
  obtain ⟨g₀, hg₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_gibbsBudget_atTop ha₀ hx₀ hmin)).1 K hK)
  have h1 : K < gibbsBudget (max g₀ 0) d x := hg₀ _ (le_max_left _ _)
  obtain ⟨γ, hγ, hγK⟩ := intermediate_value_Icc (le_max_right g₀ 0)
    (continuous_gibbsBudget d x).continuousOn ⟨(gibbsBudget_zero d x).trans_le hK0, h1.le⟩
  exact ⟨γ, hγ.1, hγK⟩

/-- **Exact Gibbs optimizer below saturation.** For `0 < K < -log d(A)` some `γ > 0` spends
exactly `K`, and its Gibbs tilt minimizes the expected payoff over the global budget set. -/
theorem exists_gibbs_optimizer {a₀ : α} (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ} (hK0 : 0 < K)
    (hK : K < -Real.log (d.probEvent (minEvent d x m))) :
    ∃ γ, 0 < γ ∧ gibbsBudget γ d x = K ∧
      IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K)
        ((d.tilt fun a ↦ -γ * x a).expect x) := by
  obtain ⟨γ, hγ0, hγK⟩ := exists_gibbsBudget_eq ha₀ hx₀ hmin hK0.le hK
  have hγ : 0 < γ := by
    rcases hγ0.lt_or_eq with h | h
    · exact h
    · rw [← h, gibbsBudget_zero] at hγK
      linarith
  have hleast := isLeast_expect_klBudgetSet_gibbsBudget hγ d x
  rw [hγK] at hleast
  exact ⟨γ, hγ, hγK, hleast⟩

variable (d x) in
/-- At budget zero the reference law is the only feasible law. -/
theorem isLeast_expect_klBudgetSet_zero :
    IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d 0) (d.expect x) := by
  refine ⟨⟨d, self_mem_klBudgetSet d 0, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h0 : klDiv q d ≤ 0 := by
    have h : klDiv q d ≤ ENNReal.ofReal 0 := hq
    rwa [ENNReal.ofReal_zero] at h
  exact le_of_eq (congrArg (fun q : FinDist α ↦ q.expect x)
    ((klDiv_eq_zero_iff q d).1 (le_antisymm h0 bot_le))).symm

/-- **Every global budget has an exact worst case.** For every `K ≥ 0` the least expected payoff
over the global budget set is attained: by `d` at `K = 0`, by a Gibbs tilt for
`0 < K < -log d(A)`, and by `d` conditioned on the minimizing event from `-log d(A)` on. -/
theorem exists_isLeast_expect_klBudgetSet {a₀ : α} (ha₀ : 0 < d.pmf a₀) (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ v, IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K) v := by
  rcases hK0.lt_or_eq with hpos | hzero
  · rcases lt_or_ge K (-Real.log (d.probEvent (minEvent d x m))) with hlt | hge
    · obtain ⟨γ, -, -, hleast⟩ := exists_gibbs_optimizer ha₀ hx₀ hmin hpos hlt
      exact ⟨_, hleast⟩
    · obtain ⟨-, -, hleast⟩ := isLeast_expect_klBudgetSet_of_saturated ha₀ hx₀ hmin hge
      exact ⟨m, hleast⟩
  · rw [← hzero]
    exact ⟨_, isLeast_expect_klBudgetSet_zero d x⟩

end MathEconLib.Decision
