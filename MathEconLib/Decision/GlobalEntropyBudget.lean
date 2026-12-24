/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.DynamicGibbsTilt
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One global entropy budget

Nature may distort a finite reference law `d` to any law `Q` with `KL(Q ‖ d) ≤ K`: one
information budget for the whole object, which for a path law means one budget for the entire
trajectory rather than a separate cap on every transition row. This file gives the robust
(worst-case) expected payoff under that budget its exact Lagrangian certificate and attainment.

## Main results

* `klBudgetSet d K`: Laws within extended Kullback–Leibler divergence `K` of `d`.
* `entropicCE_sub_le_expect_of_mem_klBudgetSet`: **Certificate.** For every `γ > 0`, every law in
  the budget set pays at least `CE_γ(d, x) - K / γ`.
* `entropicCE_sub_le_robustExpect`: The same bound for the robust value `robustExpect d K x`.
* `isLeast_expect_klBudgetSet_gibbsBudget`: **Exact attainment.** At the budget
  `K = KL(Q_γ ‖ d)` spent by the Gibbs law `Q_γ = d.tilt (-γ x)`, the Gibbs law is a worst case
  and the certificate is tight: the worst expected payoff is `CE_γ(d, x) - K / γ`.
* `isLeast_pathLaw_gibbsKernel`: Path form. The path law of the dynamic Gibbs kernel is a
  worst-case trajectory law for one global KL budget on the reference path law.
* `klDivReal_eq_klDivReal_add_expect_log`: Change of reference measure for KL.
* `isLeast_expect_klBudgetSet_of_saturated`: **Saturation.** Let `A` be the set of payoff
  minimizers inside the reference support. Once `K ≥ -log d(A)`, the worst expected payoff is the
  minimum payoff, attained by conditioning `d` on `A`.
* `le_klDivReal_of_expect_eq_min`: **Saturation boundary.** Any law within the support of `d`
  whose expected payoff equals the minimum spends at least `-log d(A)`, so the minimum is
  reachable within budget `K` exactly when `K ≥ -log d(A)`.

## Classical background

The certificate and its attainment are the entropy duality of Donsker and Varadhan (1975), in
the form used by Hansen and Sargent (2001) for multiplier and constraint preferences; the path
form uses the dynamic exponential tilt of `MathEconLib.DynamicProgramming.DynamicGibbsTilt`.
No novelty is claimed.

## Scope

The derivative `d/dγ KL(Q_γ ‖ d) = γ Var_{Q_γ}(x)` is in
`MathEconLib.Decision.GibbsBudgetMonotone`, and the exact Gibbs optimizer for every budget strictly
below the saturation level is in `MathEconLib.Decision.GlobalBudgetOptimizer`.
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α]

/-! ### The budget set -/

/-- Laws within extended Kullback–Leibler divergence `K` of the reference law `d`. Every member
is supported on `d`. -/
def klBudgetSet (d : FinDist α) (K : ℝ) : Set (FinDist α) :=
  {q | klDiv q d ≤ ENNReal.ofReal K}

/-- A law within a finite budget is supported on the reference law. -/
lemma support_subset_of_mem_klBudgetSet {d q : FinDist α} {K : ℝ}
    (hq : q ∈ klBudgetSet d K) : q.support ⊆ d.support :=
  (klDiv_ne_top_iff q d).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)

/-- Membership in the budget set, in real form. -/
lemma mem_klBudgetSet_iff {d q : FinDist α} {K : ℝ} (hK : 0 ≤ K) :
    q ∈ klBudgetSet d K ↔ ∃ h : q.support ⊆ d.support, klDivReal q d h ≤ K := by
  constructor
  · intro hq
    have h := support_subset_of_mem_klBudgetSet hq
    refine ⟨h, ?_⟩
    have hle : klDiv q d ≤ ENNReal.ofReal K := hq
    rwa [klDiv_eq_ofReal h, ENNReal.ofReal_le_ofReal_iff hK] at hle
  · rintro ⟨h, hle⟩
    change klDiv q d ≤ ENNReal.ofReal K
    rw [klDiv_eq_ofReal h]
    exact ENNReal.ofReal_le_ofReal hle

/-- The reference law is in every budget set. -/
lemma self_mem_klBudgetSet (d : FinDist α) (K : ℝ) : d ∈ klBudgetSet d K := by
  change klDiv d d ≤ ENNReal.ofReal K
  rw [klDiv_self]
  exact bot_le

/-- Budget sets grow with the budget. -/
lemma klBudgetSet_mono (d : FinDist α) {K K' : ℝ} (h : K ≤ K') :
    klBudgetSet d K ⊆ klBudgetSet d K' :=
  fun _ hq ↦ hq.trans (ENNReal.ofReal_le_ofReal h)

/-- Robust expected payoff: the worst expected payoff over the budget set. -/
noncomputable def robustExpect (d : FinDist α) (K : ℝ) (x : α → ℝ) : ℝ :=
  sInf ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K)

/-! ### Certificate -/

/-- **Lagrangian certificate.** For every `γ > 0` and `K ≥ 0`, every law within budget `K` of `d`
has expected payoff at least `CE_γ(d, x) - K / γ`. -/
theorem entropicCE_sub_le_expect_of_mem_klBudgetSet {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    {d q : FinDist α} (hq : q ∈ klBudgetSet d K) (x : α → ℝ) :
    entropicCE γ d x - K / γ ≤ q.expect x := by
  obtain ⟨h, hle⟩ := (mem_klBudgetSet_iff hK).1 hq
  have h1 := entropicCE_le_variational hγ h x
  have h2 : 0 ≤ (K - klDivReal q d h) / γ := div_nonneg (sub_nonneg.2 hle) hγ.le
  rw [sub_div] at h2
  linarith

/-- The expected payoff is bounded below on every budget set. -/
lemma bddBelow_expect_klBudgetSet (d : FinDist α) {K : ℝ} (hK : 0 ≤ K) (x : α → ℝ) :
    BddBelow ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K) := by
  refine ⟨entropicCE 1 d x - K / 1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact entropicCE_sub_le_expect_of_mem_klBudgetSet one_pos hK hq x

/-- The certificate bounds the robust value: `CE_γ(d, x) - K / γ ≤ robustExpect d K x`. -/
theorem entropicCE_sub_le_robustExpect {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (d : FinDist α)
    (x : α → ℝ) : entropicCE γ d x - K / γ ≤ robustExpect d K x := by
  refine le_csInf ⟨d.expect x, d, self_mem_klBudgetSet d K, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact entropicCE_sub_le_expect_of_mem_klBudgetSet hγ hK hq x

/-! ### Exact attainment -/

/-- The budget spent by the Gibbs law `d.tilt (-γ x)`: `KL(d.tilt (-γ x) ‖ d)`. -/
noncomputable def gibbsBudget (γ : ℝ) (d : FinDist α) (x : α → ℝ) : ℝ :=
  klDivReal (d.tilt fun a ↦ -γ * x a) d (support_tilt_subset d _)

lemma gibbsBudget_nonneg (γ : ℝ) (d : FinDist α) (x : α → ℝ) : 0 ≤ gibbsBudget γ d x :=
  klDivReal_nonneg _ _ _

/-- The Gibbs law exhausts exactly its own budget. -/
lemma tilt_mem_klBudgetSet_gibbsBudget (γ : ℝ) (d : FinDist α) (x : α → ℝ) :
    (d.tilt fun a ↦ -γ * x a) ∈ klBudgetSet d (gibbsBudget γ d x) := by
  change klDiv _ d ≤ _
  rw [klDiv_eq_ofReal (support_tilt_subset d _)]
  exact le_rfl

/-- At the Gibbs budget the certificate is tight:
`CE_γ(d, x) - KL(Q_γ ‖ d) / γ = E_{Q_γ} x`. -/
theorem entropicCE_sub_gibbsBudget_div {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    entropicCE γ d x - gibbsBudget γ d x / γ = (d.tilt fun a ↦ -γ * x a).expect x := by
  rw [entropicCE_eq_tilt_objective hγ d x, gibbsBudget]
  ring

/-- **Exact attainment.** At the budget `K = KL(Q_γ ‖ d)` spent by the Gibbs law
`Q_γ = d.tilt (-γ x)`, the Gibbs law minimizes expected payoff over the budget set. -/
theorem isLeast_expect_klBudgetSet_gibbsBudget {γ : ℝ} (hγ : 0 < γ) (d : FinDist α)
    (x : α → ℝ) :
    IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d (gibbsBudget γ d x))
      ((d.tilt fun a ↦ -γ * x a).expect x) := by
  refine ⟨⟨_, tilt_mem_klBudgetSet_gibbsBudget γ d x, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [← entropicCE_sub_gibbsBudget_div hγ d x]
  exact entropicCE_sub_le_expect_of_mem_klBudgetSet hγ (gibbsBudget_nonneg γ d x) hq x

/-- The robust value at the Gibbs budget equals the certificate:
`robustExpect d K x = CE_γ(d, x) - K / γ` for `K = KL(Q_γ ‖ d)`. -/
theorem robustExpect_gibbsBudget {γ : ℝ} (hγ : 0 < γ) (d : FinDist α) (x : α → ℝ) :
    robustExpect d (gibbsBudget γ d x) x = entropicCE γ d x - gibbsBudget γ d x / γ := by
  rw [entropicCE_sub_gibbsBudget_div hγ d x]
  exact (isLeast_expect_klBudgetSet_gibbsBudget hγ d x).csInf_eq

/-! ### Path form: one budget for the whole trajectory -/

section Path

universe u

variable {A : ℕ → Type u} [∀ t, Fintype (A t)]

open MathEconLib.DynamicProgramming

/-- **One global trajectory budget.** With one KL budget on the reference path law `P`, equal to
the divergence spent by the global Gibbs tilt of `P`, the path law of the dynamic Gibbs kernel
minimizes the expected accumulated reward. -/
theorem isLeast_pathLaw_gibbsKernel {γ : ℝ} (hγ : 0 < γ)
    (p : ∀ t, PathHistory A t → FinDist (A t)) (r : ∀ t, PathHistory A t → A t → ℝ)
    (g : ∀ t, PathHistory A t → ℝ) (n : ℕ) :
    IsLeast ((fun Q : FinDist (PathHistory A n) ↦ Q.expect (totalReward r g n)) ''
        klBudgetSet (pathLaw p n) (gibbsBudget γ (pathLaw p n) (totalReward r g n)))
      ((pathLaw (gibbsKernel γ p r g n) n).expect (totalReward r g n)) := by
  rw [pathLaw_gibbsKernel]
  exact isLeast_expect_klBudgetSet_gibbsBudget hγ _ _

/-- The dynamic Gibbs path law exhausts exactly the global budget. -/
theorem pathLaw_gibbsKernel_mem_klBudgetSet (γ : ℝ)
    (p : ∀ t, PathHistory A t → FinDist (A t)) (r : ∀ t, PathHistory A t → A t → ℝ)
    (g : ∀ t, PathHistory A t → ℝ) (n : ℕ) :
    pathLaw (gibbsKernel γ p r g n) n ∈
      klBudgetSet (pathLaw p n) (gibbsBudget γ (pathLaw p n) (totalReward r g n)) := by
  rw [pathLaw_gibbsKernel]
  exact tilt_mem_klBudgetSet_gibbsBudget γ _ _

end Path

/-! ### Change of reference measure -/

/-- Expectations only see the support. -/
lemma expect_congr_support {q : FinDist α} {f g : α → ℝ}
    (h : ∀ a ∈ q.support, f a = g a) :
    q.expect f = q.expect g := by
  rw [expect_eq_sum_support, expect_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [h a ha]

/-- **Change of reference measure.** If `Q` is supported on `c` and `c` on `d`, then
`KL(Q ‖ d) = KL(Q ‖ c) + E_Q[log (c / d)]`. -/
theorem klDivReal_eq_klDivReal_add_expect_log {Q c d : FinDist α}
    (hQc : Q.support ⊆ c.support) (hcd : c.support ⊆ d.support) :
    klDivReal Q d (hQc.trans hcd) =
      klDivReal Q c hQc + Q.expect fun a ↦ Real.log (c.pmf a / d.pmf a) := by
  rw [klDivReal_eq_sum, klDivReal_eq_sum, expect_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul]
  rcases eq_or_lt_of_le (Q.nonneg a) with hQ | hQ
  · rw [← hQ]
    simp
  · have hc : 0 < c.pmf a := (mem_support c).1 (hQc ((mem_support Q).2 hQ))
    have hd : 0 < d.pmf a := (mem_support d).1 (hcd ((mem_support c).2 hc))
    have hsplit : Q.pmf a / d.pmf a = Q.pmf a / c.pmf a * (c.pmf a / d.pmf a) := by
      rw [div_mul_div_comm, mul_comm (Q.pmf a) (c.pmf a), mul_div_mul_left _ _ hc.ne']
    rw [hsplit, Real.log_mul (div_pos hQ hc).ne' (div_pos hc hd).ne']
    ring

/-! ### Saturation -/

/-- On its support, the expected payoff is at least any lower bound of the payoff there. -/
lemma le_expect_of_forall_support {q : FinDist α} {x : α → ℝ} {m : ℝ}
    (h : ∀ a ∈ q.support, m ≤ x a) : m ≤ q.expect x := by
  have := q.expect_mono_of_support (fun _ ↦ m) x h
  rwa [expect_const] at this

section Saturation

variable (d : FinDist α) (x : α → ℝ) (m : ℝ)

/-- The event that the payoff is at its minimum `m` inside the reference support. -/
def minEvent : Set α := {a | 0 < d.pmf a ∧ x a = m}

/-- Membership in the minimizing event is decidable (classically, through the order on `ℝ`). -/
noncomputable instance decidablePredMemMinEvent : DecidablePred (· ∈ minEvent d x m) :=
  fun a ↦ inferInstanceAs (Decidable (0 < d.pmf a ∧ x a = m))

variable {d x m}

lemma mem_minEvent {a : α} : a ∈ minEvent d x m ↔ 0 < d.pmf a ∧ x a = m :=
  Iff.rfl

/-- Masses of the conditional law on an event of positive mass. -/
lemma conditionalOn_pmf_eq_ite (E : Set α) [DecidablePred (· ∈ E)] (hE : 0 < d.probEvent E)
    (a : α) :
    (d.conditionalOn E hE).pmf a = if a ∈ E then d.pmf a / d.probEvent E else 0 := by
  change (d.conditionalOn E hE) a = _
  rw [conditionalOn_apply, condProb_eq_ite]
  by_cases ha : a ∈ E
  · exact (ite_eq_left ⟨ha, hE⟩).trans (ite_eq_left ha).symm
  · exact (ite_eq_right fun h ↦ ha h.1).trans (ite_eq_right ha).symm

/-- Conditioning `d` on an event of positive mass spends exactly `-log d(E)`. -/
theorem klDivReal_conditionalOn (E : Set α) [DecidablePred (· ∈ E)]
    (hE : 0 < d.probEvent E) (h : (d.conditionalOn E hE).support ⊆ d.support) :
    klDivReal (d.conditionalOn E hE) d h = -Real.log (d.probEvent E) := by
  rw [klDivReal_eq_sum]
  have hterm : ∀ a, (d.conditionalOn E hE).pmf a *
      Real.log ((d.conditionalOn E hE).pmf a / d.pmf a) =
        (d.conditionalOn E hE).pmf a * -Real.log (d.probEvent E) := by
    intro a
    rw [conditionalOn_pmf_eq_ite]
    by_cases ha : a ∈ E
    · rw [ite_eq_left ha]
      rcases eq_or_lt_of_le (d.nonneg a) with hd | hd
      · rw [← hd]
        simp
      · rw [div_right_comm, div_self hd.ne', one_div, Real.log_inv]
    · rw [ite_eq_right ha]
      simp
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul,
    (d.conditionalOn E hE).sum_one, one_mul]

/-- The conditional law on an event of positive mass is supported on the event. -/
lemma mem_of_mem_support_conditionalOn {E : Set α} [DecidablePred (· ∈ E)]
    {hE : 0 < d.probEvent E} {a : α} (ha : a ∈ (d.conditionalOn E hE).support) : a ∈ E := by
  rw [mem_support, conditionalOn_pmf_eq_ite] at ha
  by_contra hn
  rw [ite_eq_right hn] at ha
  exact lt_irrefl _ ha

/-- The conditional law on an event of positive mass is supported on the reference law. -/
lemma support_conditionalOn_subset {E : Set α} [DecidablePred (· ∈ E)]
    (hE : 0 < d.probEvent E) : (d.conditionalOn E hE).support ⊆ d.support := by
  rw [support_subset_iff]
  intro a ha
  rw [conditionalOn_pmf_eq_ite, ha, zero_div, ite_self]

/-- **Saturation.** Let `m` be the minimum payoff over the reference support, attained there,
and let `A = minEvent d x m`. Once `K ≥ -log d(A)`, the conditional law of `d` on `A` lies in
the budget set and minimizes expected payoff, with value `m`. -/
theorem isLeast_expect_klBudgetSet_of_saturated {a₀ : α} (ha₀ : 0 < d.pmf a₀)
    (hx₀ : x a₀ = m)
    (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ}
    (hK : -Real.log (d.probEvent (minEvent d x m)) ≤ K) :
    ∃ hA : 0 < d.probEvent (minEvent d x m),
      d.conditionalOn (minEvent d x m) hA ∈ klBudgetSet d K ∧
        IsLeast ((fun q : FinDist α ↦ q.expect x) '' klBudgetSet d K) m := by
  have hA : 0 < d.probEvent (minEvent d x m) :=
    ha₀.trans_le (d.pmf_le_probEvent _ (mem_minEvent.2 ⟨ha₀, hx₀⟩))
  have hsupp := support_conditionalOn_subset (d := d) hA
  have hKL := klDivReal_conditionalOn (minEvent d x m) hA hsupp
  have hK0 : 0 ≤ K := by
    have := klDivReal_nonneg _ _ hsupp
    rw [hKL] at this
    linarith
  have hmem : d.conditionalOn (minEvent d x m) hA ∈ klBudgetSet d K :=
    (mem_klBudgetSet_iff hK0).2 ⟨hsupp, hKL.trans_le hK⟩
  refine ⟨hA, hmem, ⟨_, hmem, ?_⟩, ?_⟩
  · change (d.conditionalOn (minEvent d x m) hA).expect x = m
    rw [expect_congr_support (g := fun _ ↦ m)
      fun a ha ↦ (mem_minEvent.1 (mem_of_mem_support_conditionalOn ha)).2, expect_const]
  · rintro _ ⟨q, hq, rfl⟩
    exact le_expect_of_forall_support fun a ha ↦
      hmin a (support_subset_of_mem_klBudgetSet hq ha)

/-- A law supported on the reference law whose expected payoff equals the minimum `m` is
supported on the minimizing event. -/
lemma mem_minEvent_of_expect_eq {q : FinDist α} (hq : q.support ⊆ d.support)
    (hmin : ∀ a ∈ d.support, m ≤ x a) (he : q.expect x = m) {a : α} (ha : a ∈ q.support) :
    a ∈ minEvent d x m := by
  have hda : a ∈ d.support := hq ha
  refine mem_minEvent.2 ⟨(mem_support d).1 hda, le_antisymm ?_ (hmin a hda)⟩
  rcases le_or_gt (x a) m with hle | hlt
  · exact hle
  exfalso
  have hsum : q.expect (fun b ↦ x b - m) = 0 := by
    rw [expect_sub, he, expect_const, sub_self]
  rw [expect_eq_sum_support] at hsum
  have hnonneg : ∀ b ∈ q.support, 0 ≤ q.pmf b • (x b - m) := fun b hb ↦
    smul_nonneg (q.nonneg b) (sub_nonneg.2 (hmin b (hq hb)))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum a ha
  rw [smul_eq_mul] at hzero
  rcases mul_eq_zero.1 hzero with h0 | h0
  · exact ((mem_support q).1 ha).ne' h0
  · linarith

/-- **Saturation boundary.** Every law supported on the reference law whose expected payoff equals
the minimum `m` spends at least `-log d(A)` of entropy, where `A = minEvent d x m`. -/
theorem le_klDivReal_of_expect_eq_min {q : FinDist α} (hq : q.support ⊆ d.support)
    (hmin : ∀ a ∈ d.support, m ≤ x a) (he : q.expect x = m)
    (hA : 0 < d.probEvent (minEvent d x m)) :
    -Real.log (d.probEvent (minEvent d x m)) ≤ klDivReal q d hq := by
  have hsupp := support_conditionalOn_subset (d := d) hA
  have hqc : q.support ⊆ (d.conditionalOn (minEvent d x m) hA).support := by
    intro a ha
    have hm := mem_minEvent_of_expect_eq hq hmin he ha
    rw [mem_support, conditionalOn_pmf_eq_ite, ite_eq_left hm]
    exact div_pos (mem_minEvent.1 hm).1 hA
  have hsplit := klDivReal_eq_klDivReal_add_expect_log hqc hsupp
  have hlog : q.expect (fun a ↦ Real.log
      ((d.conditionalOn (minEvent d x m) hA).pmf a / d.pmf a)) =
        -Real.log (d.probEvent (minEvent d x m)) := by
    rw [expect_congr_support (g := fun _ ↦ -Real.log (d.probEvent (minEvent d x m))),
      expect_const]
    intro a ha
    have hm := mem_minEvent_of_expect_eq hq hmin he ha
    rw [conditionalOn_pmf_eq_ite, ite_eq_left hm, div_right_comm,
      div_self (mem_minEvent.1 hm).1.ne', one_div, Real.log_inv]
  have hnn := klDivReal_nonneg q _ hqc
  have heq : klDivReal q d hq = klDivReal q d (hqc.trans hsupp) := rfl
  rw [heq, hsplit, hlog]
  linarith

/-- **Saturation boundary, budget form.** For `K ≥ 0`, the minimum payoff `m` is attained within
budget `K` if and only if `K ≥ -log d(A)`. -/
theorem exists_mem_klBudgetSet_expect_eq_min_iff {a₀ : α} (ha₀ : 0 < d.pmf a₀)
    (hx₀ : x a₀ = m) (hmin : ∀ a ∈ d.support, m ≤ x a) {K : ℝ} (hK0 : 0 ≤ K) :
    (∃ q ∈ klBudgetSet d K, q.expect x = m) ↔
      -Real.log (d.probEvent (minEvent d x m)) ≤ K := by
  have hA : 0 < d.probEvent (minEvent d x m) :=
    ha₀.trans_le (d.pmf_le_probEvent _ (mem_minEvent.2 ⟨ha₀, hx₀⟩))
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨hsupp, hle⟩ := (mem_klBudgetSet_iff hK0).1 hq
    exact (le_klDivReal_of_expect_eq_min hsupp hmin he hA).trans hle
  · intro hK
    obtain ⟨hA', hmem, -⟩ := isLeast_expect_klBudgetSet_of_saturated ha₀ hx₀ hmin hK
    refine ⟨_, hmem, ?_⟩
    rw [expect_congr_support (g := fun _ ↦ m)
      fun a ha ↦ (mem_minEvent.1 (mem_of_mem_support_conditionalOn ha)).2, expect_const]

end Saturation

end MathEconLib.Decision
