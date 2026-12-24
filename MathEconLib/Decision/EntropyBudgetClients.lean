/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.GlobalEntropyBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two small clients of one global entropy budget

## Event risk: the binary-divergence certificate

Let `E` be an event, such as a one-off income shock, with reference probability
`p = d(E) ∈ (0, 1)`. Moving its probability to `q` costs at least the binary divergence
`binaryKL q p = q log (q / p) + (1 - q) log ((1 - q) / (1 - p))`, which is `KL(Q ‖ d)` for the
law `eventReweight d E q` that rescales `d` inside `E` and inside its complement and keeps the
nominal conditional laws. So the event probabilities reachable within one budget `K ≥ 0` are
exactly the `q ∈ [0, 1]` with `binaryKL q p ≤ K`: a sharp event-risk certificate, finer than the
generic Pinsker relaxation `|q - p| ≤ √(K / 2)`.

## Two-period loan workout: one global budget is not a set of row caps

A loan is current or delinquent in each of two periods. Under the reference law the loan is
delinquent with probability `1/10` in the first period; after a current period it is delinquent
with probability `1/10`, and after a delinquent period with probability `1/2`. With one global
budget `K = log (10/9)` on the joint law, nature may spend the whole budget on the rare
delinquency history and make a second delinquency certain there (joint divergence
`log 2 / 10 ≤ K`), which no row cap of size `K` allows (row divergence `log 2 > K`). Conversely,
making the loan current in both periods satisfies every row cap but exceeds the global budget.
The two feasible sets are incomparable at the same `K`, so rectangular (row-wise) and global
ambiguity must never be identified. In general, row caps `K` on two periods imply the global
budget `2 K`.

## Main results

* `klDivReal_eq_binaryKL_add`: `KL(Q ‖ d) = binaryKL q p + KL(Q ‖ eventReweight d E q)` for every
  `Q` supported on `d` with `Q(E) = q`.
* `isLeast_klDivReal_probEvent`: `binaryKL q p` is the least divergence among laws with
  `Q(E) = q`, attained by `eventReweight d E q`.
* `exists_mem_klBudgetSet_probEvent_eq_iff`: **Sharp event-risk certificate.**
* `rowBudgetSet_subset_globalBudgetSet`: Row caps `K` imply the global budget `2 K`.
* `loan_globalBudget_rowBudget_incomparable`: **Falsifier.** The loan-workout global and row-cap
  feasible sets at `K = log (10/9)` each contain a law outside the other.

## Classical background

The binary-divergence bound is the data-processing inequality for KL under the coarsening to
the event and its complement, attained by keeping conditional laws (Csiszár; Cover and Thomas,
*Elements of Information Theory*). Rectangularity of ambiguity sets and its failure for a single
trajectory budget are discussed by Epstein and Schneider (2003) and Iyengar (2005).
No novelty is claimed.
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLib.Decision

variable {α β : Type*} [Fintype α] [Fintype β]

/-! ### Binary divergence and event reweighting -/

/-- Binary Kullback–Leibler divergence, in nats, of a coin with heads probability `q` from one
with heads probability `p`. -/
noncomputable def binaryKL (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- The binary divergence of a coin from itself is zero. -/
lemma binaryKL_self (p : ℝ) : binaryKL p p = 0 := by
  have h : ∀ x : ℝ, x * Real.log (x / x) = 0 := by
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · rw [hx, zero_mul]
    · rw [div_self hx, Real.log_one, mul_zero]
  rw [binaryKL, h, h, add_zero]

section Event

variable (d : FinDist α) (E : Set α) [DecidablePred (· ∈ E)]

/-- Event probability as a sum of masses. -/
lemma probEvent_eq_sum_ite_pmf : d.probEvent E = ∑ a, if a ∈ E then d.pmf a else 0 :=
  probEvent_eq_sum_ite d E

/-- The event and its complement carry total mass one. -/
lemma probEvent_add_sum_compl : d.probEvent E + ∑ a, (if a ∈ E then 0 else d.pmf a) = 1 := by
  rw [probEvent_eq_sum_ite_pmf, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans d.sum_one
  by_cases ha : a ∈ E
  · rw [ite_eq_left ha, ite_eq_left ha, add_zero]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_add]

/-- Every outcome outside the event weighs at most the complement's mass. -/
lemma pmf_le_sum_compl {a : α} (ha : a ∉ E) :
    d.pmf a ≤ ∑ b, (if b ∈ E then 0 else d.pmf b) := by
  have h := Finset.single_le_sum (f := fun b ↦ if b ∈ E then 0 else d.pmf b)
    (fun b _ ↦ by
      by_cases hb : b ∈ E
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb]
        exact d.nonneg b) (Finset.mem_univ a)
  rwa [ite_eq_right ha] at h

variable {d E}

/-- The law that gives the event probability `q` and keeps the conditional laws of `d` inside the
event and inside its complement. -/
noncomputable def eventReweight (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < d.probEvent E)
    (hp1 : d.probEvent E < 1) : FinDist α :=
  ⟨fun a ↦ if a ∈ E then q * d.pmf a / d.probEvent E
    else (1 - q) * d.pmf a / (1 - d.probEvent E),
    fun a ↦ by
      change 0 ≤ (if a ∈ E then q * d.pmf a / d.probEvent E
        else (1 - q) * d.pmf a / (1 - d.probEvent E))
      by_cases ha : a ∈ E
      · rw [ite_eq_left ha]
        exact div_nonneg (mul_nonneg hq0 (d.nonneg a)) hp0.le
      · rw [ite_eq_right ha]
        exact div_nonneg (mul_nonneg (sub_nonneg.2 hq1) (d.nonneg a)) (sub_nonneg.2 hp1.le),
    by
      change ∑ a, (if a ∈ E then q * d.pmf a / d.probEvent E
        else (1 - q) * d.pmf a / (1 - d.probEvent E)) = 1
      have hp1' : 1 - d.probEvent E ≠ 0 := (sub_pos.2 hp1).ne'
      have hsplit : ∀ a, (if a ∈ E then q * d.pmf a / d.probEvent E
          else (1 - q) * d.pmf a / (1 - d.probEvent E)) =
            q / d.probEvent E * (if a ∈ E then d.pmf a else 0) +
              (1 - q) / (1 - d.probEvent E) * (if a ∈ E then 0 else d.pmf a) := by
        intro a
        by_cases ha : a ∈ E
        · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
          ring
        · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
          ring
      have hc : ∑ a, (if a ∈ E then 0 else d.pmf a) = 1 - d.probEvent E := by
        linarith [probEvent_add_sum_compl d E]
      rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← probEvent_eq_sum_ite_pmf, hc, div_mul_cancel₀ _ hp0.ne',
        div_mul_cancel₀ _ hp1']
      ring⟩

variable {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {hp0 : 0 < d.probEvent E} {hp1 : d.probEvent E < 1}

lemma eventReweight_pmf (a : α) :
    (eventReweight q hq0 hq1 hp0 hp1).pmf a =
      if a ∈ E then q * d.pmf a / d.probEvent E
      else (1 - q) * d.pmf a / (1 - d.probEvent E) :=
  rfl

/-- The reweighted law gives the event probability `q`. -/
theorem probEvent_eventReweight : (eventReweight q hq0 hq1 hp0 hp1).probEvent E = q := by
  rw [probEvent_eq_sum_ite_pmf]
  have hterm : ∀ a, (if a ∈ E then (eventReweight q hq0 hq1 hp0 hp1).pmf a else 0) =
      q / d.probEvent E * (if a ∈ E then d.pmf a else 0) := by
    intro a
    rw [eventReweight_pmf]
    by_cases ha : a ∈ E
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
      ring
    · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, ← probEvent_eq_sum_ite_pmf,
    div_mul_cancel₀ _ hp0.ne']

/-- The reweighted law is supported on the reference law. -/
lemma support_eventReweight_subset :
    (eventReweight q hq0 hq1 hp0 hp1).support ⊆ d.support := by
  rw [support_subset_iff]
  intro a ha
  rw [eventReweight_pmf, ha]
  by_cases hE : a ∈ E
  · rw [ite_eq_left hE, mul_zero, zero_div]
  · rw [ite_eq_right hE, mul_zero, zero_div]

/-- **Exact event-cost decomposition.** For every law `Q` supported on `d` with `Q(E) = q`,
`KL(Q ‖ d) = binaryKL q p + KL(Q ‖ eventReweight d E q)`. -/
theorem klDivReal_eq_binaryKL_add {Q : FinDist α} (hQ : Q.support ⊆ d.support)
    (hQE : Q.probEvent E = q) :
    ∃ hQc : Q.support ⊆ (eventReweight q hq0 hq1 hp0 hp1).support,
      klDivReal Q d hQ = binaryKL q (d.probEvent E) +
        klDivReal Q (eventReweight q hq0 hq1 hp0 hp1) hQc := by
  have hcompl : ∑ a, (if a ∈ E then 0 else Q.pmf a) = 1 - q := by
    linarith [probEvent_add_sum_compl Q E]
  have hQc : Q.support ⊆ (eventReweight q hq0 hq1 hp0 hp1).support := by
    intro a ha
    have hQa : 0 < Q.pmf a := (mem_support Q).1 ha
    have hda : 0 < d.pmf a := (mem_support d).1 (hQ ha)
    rw [mem_support, eventReweight_pmf]
    by_cases hE : a ∈ E
    · rw [ite_eq_left hE]
      have hq : 0 < q := hQE ▸ hQa.trans_le (Q.pmf_le_probEvent E hE)
      exact div_pos (mul_pos hq hda) hp0
    · rw [ite_eq_right hE]
      have hq : 0 < 1 - q := hcompl ▸ hQa.trans_le (pmf_le_sum_compl Q E hE)
      exact div_pos (mul_pos hq hda) (sub_pos.2 hp1)
  refine ⟨hQc, ?_⟩
  have hsplit := klDivReal_eq_klDivReal_add_expect_log hQc support_eventReweight_subset
  have hlog : Q.expect (fun a ↦ Real.log
      ((eventReweight q hq0 hq1 hp0 hp1).pmf a / d.pmf a)) =
        binaryKL q (d.probEvent E) := by
    rw [expect_congr_support (g := fun a ↦ if a ∈ E then Real.log (q / d.probEvent E)
      else Real.log ((1 - q) / (1 - d.probEvent E)))]
    · rw [expect_eq_sum]
      have hterm : ∀ a, Q.pmf a • (if a ∈ E then Real.log (q / d.probEvent E)
          else Real.log ((1 - q) / (1 - d.probEvent E))) =
            Real.log (q / d.probEvent E) * (if a ∈ E then Q.pmf a else 0) +
              Real.log ((1 - q) / (1 - d.probEvent E)) * (if a ∈ E then 0 else Q.pmf a) := by
        intro a
        rw [smul_eq_mul]
        by_cases ha : a ∈ E
        · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
          ring
        · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
          ring
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← probEvent_eq_sum_ite_pmf, hQE, hcompl, binaryKL]
      ring
    · intro a ha
      have hda : 0 < d.pmf a := (mem_support d).1 (hQ ha)
      rw [eventReweight_pmf]
      by_cases hE : a ∈ E
      · rw [ite_eq_left hE, ite_eq_left hE, div_right_comm, mul_div_assoc, div_self hda.ne',
          mul_one]
      · rw [ite_eq_right hE, ite_eq_right hE, div_right_comm, mul_div_assoc, div_self hda.ne',
          mul_one]
  have heq : klDivReal Q d hQ = klDivReal Q d (hQc.trans support_eventReweight_subset) := rfl
  rw [heq, hsplit, hlog]
  ring

/-- Moving the event probability to `q` costs at least `binaryKL q p`. -/
theorem binaryKL_le_klDivReal {Q : FinDist α} (hQ : Q.support ⊆ d.support)
    (hQE : Q.probEvent E = q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < d.probEvent E)
    (hp1 : d.probEvent E < 1) : binaryKL q (d.probEvent E) ≤ klDivReal Q d hQ := by
  obtain ⟨hQc, h⟩ := klDivReal_eq_binaryKL_add (hq0 := hq0) (hq1 := hq1) (hp0 := hp0)
    (hp1 := hp1) hQ hQE
  rw [h]
  linarith [klDivReal_nonneg Q _ hQc]

/-- The reweighted law spends exactly `binaryKL q p`. -/
theorem klDivReal_eventReweight :
    klDivReal (eventReweight q hq0 hq1 hp0 hp1) d support_eventReweight_subset =
      binaryKL q (d.probEvent E) := by
  obtain ⟨hQc, h⟩ := klDivReal_eq_binaryKL_add (hq0 := hq0) (hq1 := hq1) (hp0 := hp0)
    (hp1 := hp1) support_eventReweight_subset probEvent_eventReweight
  have h0 : klDivReal (eventReweight q hq0 hq1 hp0 hp1) (eventReweight q hq0 hq1 hp0 hp1) hQc =
      0 := klDivReal_self _
  rw [h, h0, add_zero]

/-- **Minimum cost of moving an event probability.** Among laws supported on `d` that give the
event probability `q`, the least divergence from `d` is `binaryKL q p`. -/
theorem isLeast_klDivReal_probEvent (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < d.probEvent E)
    (hp1 : d.probEvent E < 1) :
    IsLeast {k : ℝ | ∃ (Q : FinDist α) (h : Q.support ⊆ d.support),
        Q.probEvent E = q ∧ k = klDivReal Q d h}
      (binaryKL q (d.probEvent E)) := by
  refine ⟨⟨eventReweight q hq0 hq1 hp0 hp1, support_eventReweight_subset,
      probEvent_eventReweight, klDivReal_eventReweight.symm⟩, ?_⟩
  rintro _ ⟨Q, h, hQE, rfl⟩
  exact binaryKL_le_klDivReal h hQE hq0 hq1 hp0 hp1

/-- **Sharp event-risk certificate.** For `K ≥ 0` and `q ∈ [0, 1]`, some law within budget `K`
of `d` gives the event probability `q` exactly when `binaryKL q p ≤ K`. -/
theorem exists_mem_klBudgetSet_probEvent_eq_iff {K : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hp0 : 0 < d.probEvent E) (hp1 : d.probEvent E < 1) :
    (∃ Q ∈ klBudgetSet d K, Q.probEvent E = q) ↔ binaryKL q (d.probEvent E) ≤ K := by
  constructor
  · rintro ⟨Q, hQ, hQE⟩
    obtain ⟨h, hle⟩ := (mem_klBudgetSet_iff hK).1 hQ
    exact (binaryKL_le_klDivReal h hQE hq0 hq1 hp0 hp1).trans hle
  · intro hle
    refine ⟨eventReweight q hq0 hq1 hp0 hp1, (mem_klBudgetSet_iff hK).2
      ⟨support_eventReweight_subset, ?_⟩, probEvent_eventReweight⟩
    rw [klDivReal_eventReweight]
    exact hle

end Event

/-! ### Global budget versus row caps -/

/-- Two-period laws `(μ, κ)` whose joint law is within one global KL budget `K` of the reference
joint law of `(μ₀, κ₀)`. -/
def globalBudgetSet (μ₀ : FinDist α) (κ₀ : α → FinDist β) (K : ℝ) :
    Set (FinDist α × (α → FinDist β)) :=
  {x | compProd x.1 x.2 ∈ klBudgetSet (compProd μ₀ κ₀) K}

/-- Two-period laws `(μ, κ)` whose first-period law and every transition row are each within a
separate cap `K` of the reference: rectangular ambiguity. -/
def rowBudgetSet (μ₀ : FinDist α) (κ₀ : α → FinDist β) (K : ℝ) :
    Set (FinDist α × (α → FinDist β)) :=
  {x | x.1 ∈ klBudgetSet μ₀ K ∧ ∀ a, x.2 a ∈ klBudgetSet (κ₀ a) K}

/-- Row caps `K ≥ 0` on both periods imply the global budget `2 K`. -/
theorem rowBudgetSet_subset_globalBudgetSet (μ₀ : FinDist α) (κ₀ : α → FinDist β) {K : ℝ}
    (hK : 0 ≤ K) : rowBudgetSet μ₀ κ₀ K ⊆ globalBudgetSet μ₀ κ₀ (2 * K) := by
  intro x hx
  obtain ⟨μ, κ⟩ := x
  have hμ : μ ∈ klBudgetSet μ₀ K := hx.1
  have hκ : ∀ a, κ a ∈ klBudgetSet (κ₀ a) K := hx.2
  change compProd μ κ ∈ klBudgetSet (compProd μ₀ κ₀) (2 * K)
  obtain ⟨hμs, hμK⟩ := (mem_klBudgetSet_iff hK).1 hμ
  have hκs : ∀ a, (κ a).support ⊆ (κ₀ a).support := fun a ↦
    support_subset_of_mem_klBudgetSet (hκ a)
  have hjoint : (compProd μ κ).support ⊆ (compProd μ₀ κ₀).support :=
    (compProd_support_subset_iff μ κ μ₀ κ₀).2 ⟨hμs, fun a _ ↦ hκs a⟩
  refine (mem_klBudgetSet_iff (by linarith)).2 ⟨hjoint, ?_⟩
  rw [klDivReal_compProd]
  have hrow : μ.expect (fun a ↦ (klDiv (κ a) (κ₀ a)).toReal) ≤ K := by
    have := μ.expect_mono _ (fun _ ↦ K) fun a ↦ ENNReal.toReal_le_of_le_ofReal hK (hκ a)
    rwa [expect_const] at this
  linarith

/-! ### The loan-workout falsifier -/

/-- A coin on `Bool` with probability `p` of `true`. -/
noncomputable def bernoulliBool (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist Bool :=
  ⟨fun b ↦ if b then p else 1 - p,
    fun b ↦ by
      cases b
      · exact sub_nonneg.2 h1
      · exact h0,
    by
      rw [Fintype.sum_bool]
      change p + (1 - p) = 1
      ring⟩

lemma bernoulliBool_pmf_true (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliBool p h0 h1).pmf true = p :=
  rfl

lemma bernoulliBool_pmf_false (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliBool p h0 h1).pmf false = 1 - p :=
  rfl

/-- Reference first-period law: delinquent (`true`) with probability `1/10`. -/
noncomputable def loanPrior : FinDist Bool :=
  bernoulliBool (1 / 10) (by norm_num) (by norm_num)

/-- Reference transition: delinquent next period with probability `1/2` after a delinquent
period and `1/10` after a current one. -/
noncomputable def loanKernel : Bool → FinDist Bool
  | true => bernoulliBool (1 / 2) (by norm_num) (by norm_num)
  | false => bernoulliBool (1 / 10) (by norm_num) (by norm_num)

/-- Stress on the rare delinquency history: after a delinquent period, a second delinquency is
certain; after a current period, the reference transition. -/
noncomputable def stressKernel : Bool → FinDist Bool
  | true => FinDist.pure true
  | false => bernoulliBool (1 / 10) (by norm_num) (by norm_num)

/-- Always current: no delinquency in either period. -/
noncomputable def currentKernel : Bool → FinDist Bool
  | true => bernoulliBool (1 / 2) (by norm_num) (by norm_num)
  | false => FinDist.pure false

/-- The common budget `log (10/9)`. -/
noncomputable def loanBudget : ℝ := Real.log (10 / 9)

lemma subset_support_of_forall_pos {γ : Type*} [Fintype γ] {d : FinDist γ}
    (h : ∀ a, 0 < d.pmf a) (q : FinDist γ) : q.support ⊆ d.support :=
  fun a _ ↦ (mem_support d).2 (h a)

lemma loanJoint_pos (x : Bool × Bool) : 0 < (compProd loanPrior loanKernel).pmf x := by
  obtain ⟨a, b⟩ := x
  rw [compProd_pmf]
  cases a <;> cases b <;>
    simp only [loanPrior, loanKernel, bernoulliBool_pmf_true, bernoulliBool_pmf_false] <;>
    norm_num

lemma loanKernel_pos (a b : Bool) : 0 < (loanKernel a).pmf b := by
  cases a <;> cases b <;>
    simp only [loanKernel, bernoulliBool_pmf_true, bernoulliBool_pmf_false] <;> norm_num

lemma loanPrior_pos (b : Bool) : 0 < loanPrior.pmf b := by
  cases b <;> simp only [loanPrior, bernoulliBool_pmf_true, bernoulliBool_pmf_false] <;> norm_num

/-- The stress law spends `log 2 / 10` of the global budget. -/
theorem klDivReal_stress :
    klDivReal (compProd loanPrior stressKernel) (compProd loanPrior loanKernel)
        (subset_support_of_forall_pos loanJoint_pos _) = 1 / 10 * Real.log 2 := by
  rw [klDivReal_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, compProd_pmf, loanPrior, loanKernel,
    stressKernel, bernoulliBool_pmf_true, bernoulliBool_pmf_false, pure_pmf]
  norm_num

/-- The stressed delinquency row spends `log 2`. -/
theorem klDivReal_stress_row :
    klDivReal (stressKernel true) (loanKernel true)
        (subset_support_of_forall_pos (loanKernel_pos true) _) = Real.log 2 := by
  rw [klDivReal_eq_sum]
  simp only [Fintype.sum_bool, loanKernel, stressKernel, bernoulliBool_pmf_true,
    bernoulliBool_pmf_false, pure_pmf]
  norm_num

/-- Making a current period certain spends `log (10/9)` against a `1/10` delinquency risk. -/
theorem klDivReal_pure_false_loanKernel :
    klDivReal (FinDist.pure false) (loanKernel false)
        (subset_support_of_forall_pos (loanKernel_pos false) _) = Real.log (10 / 9) := by
  rw [klDivReal_eq_sum]
  simp only [Fintype.sum_bool, loanKernel, bernoulliBool_pmf_true, bernoulliBool_pmf_false,
    pure_pmf]
  norm_num

/-- The same cost in the first period. -/
theorem klDivReal_pure_false_loanPrior :
    klDivReal (FinDist.pure false) loanPrior
        (subset_support_of_forall_pos loanPrior_pos _) = Real.log (10 / 9) := by
  rw [klDivReal_eq_sum]
  simp only [Fintype.sum_bool, loanPrior, bernoulliBool_pmf_true, bernoulliBool_pmf_false,
    pure_pmf]
  norm_num

/-- The always-current law spends `log (100/81)` of the global budget. -/
theorem klDivReal_current :
    klDivReal (compProd (FinDist.pure false) currentKernel) (compProd loanPrior loanKernel)
        (subset_support_of_forall_pos loanJoint_pos _) = Real.log (100 / 81) := by
  rw [klDivReal_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, compProd_pmf, loanPrior, loanKernel,
    currentKernel, bernoulliBool_pmf_true, bernoulliBool_pmf_false, pure_pmf]
  norm_num

lemma loanBudget_pos : 0 < loanBudget := Real.log_pos (by norm_num)

lemma loanBudget_lt_log_two : loanBudget < Real.log 2 :=
  Real.log_lt_log (by norm_num) (by norm_num)

lemma loanBudget_lt_log_100_81 : loanBudget < Real.log (100 / 81) :=
  Real.log_lt_log (by norm_num) (by norm_num)

lemma log_two_div_ten_le_loanBudget : 1 / 10 * Real.log 2 ≤ loanBudget := by
  have h : Real.log 2 ≤ Real.log ((10 / 9 : ℝ) ^ 10) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  unfold loanBudget
  push_cast at h
  linarith

/-- **Global budget, rare-history stress.** The stress law lies in the global budget set. -/
theorem stress_mem_globalBudgetSet :
    (loanPrior, stressKernel) ∈ globalBudgetSet loanPrior loanKernel loanBudget :=
  show compProd loanPrior stressKernel ∈ klBudgetSet (compProd loanPrior loanKernel) loanBudget
  from (mem_klBudgetSet_iff loanBudget_pos.le).2 ⟨subset_support_of_forall_pos loanJoint_pos _,
    klDivReal_stress.trans_le log_two_div_ten_le_loanBudget⟩

/-- **No row cap allows it.** The stress law violates the row cap on the delinquency row. -/
theorem stress_not_mem_rowBudgetSet :
    (loanPrior, stressKernel) ∉ rowBudgetSet loanPrior loanKernel loanBudget := by
  intro hmem
  have hrow : stressKernel true ∈ klBudgetSet (loanKernel true) loanBudget := hmem.2 true
  obtain ⟨h, hle⟩ := (mem_klBudgetSet_iff loanBudget_pos.le).1 hrow
  have hval : klDivReal (stressKernel true) (loanKernel true) h = Real.log 2 :=
    klDivReal_stress_row
  linarith [loanBudget_lt_log_two]

/-- The always-current law satisfies every row cap. -/
theorem current_mem_rowBudgetSet :
    (FinDist.pure false, currentKernel) ∈ rowBudgetSet loanPrior loanKernel loanBudget := by
  change FinDist.pure false ∈ klBudgetSet loanPrior loanBudget ∧
    ∀ a, currentKernel a ∈ klBudgetSet (loanKernel a) loanBudget
  refine ⟨(mem_klBudgetSet_iff loanBudget_pos.le).2
    ⟨subset_support_of_forall_pos loanPrior_pos _, ?_⟩, fun a ↦ ?_⟩
  · exact klDivReal_pure_false_loanPrior.le
  · cases a
    · exact (mem_klBudgetSet_iff loanBudget_pos.le).2
        ⟨subset_support_of_forall_pos (loanKernel_pos false) _,
          klDivReal_pure_false_loanKernel.le⟩
    · refine (mem_klBudgetSet_iff loanBudget_pos.le).2
        ⟨subset_support_of_forall_pos (loanKernel_pos true) _, ?_⟩
      have h0 : klDivReal (currentKernel true) (loanKernel true)
          (subset_support_of_forall_pos (loanKernel_pos true) _) = 0 := klDivReal_self _
      exact (le_of_eq h0).trans loanBudget_pos.le

/-- The always-current law exceeds the global budget. -/
theorem current_not_mem_globalBudgetSet :
    (FinDist.pure false, currentKernel) ∉ globalBudgetSet loanPrior loanKernel loanBudget := by
  intro hmem
  have hmem' : compProd (FinDist.pure false) currentKernel ∈
      klBudgetSet (compProd loanPrior loanKernel) loanBudget := hmem
  obtain ⟨h, hle⟩ := (mem_klBudgetSet_iff loanBudget_pos.le).1 hmem'
  have hval : klDivReal (compProd (FinDist.pure false) currentKernel)
      (compProd loanPrior loanKernel) h = Real.log (100 / 81) := klDivReal_current
  linarith [loanBudget_lt_log_100_81]

/-- **Falsifier: global and rectangular ambiguity are incomparable.** At the same budget
`K = log (10/9)`, each feasible set contains a two-period law outside the other. -/
theorem loan_globalBudget_rowBudget_incomparable :
    ¬ globalBudgetSet loanPrior loanKernel loanBudget ⊆
        rowBudgetSet loanPrior loanKernel loanBudget ∧
      ¬ rowBudgetSet loanPrior loanKernel loanBudget ⊆
        globalBudgetSet loanPrior loanKernel loanBudget :=
  ⟨fun h ↦ stress_not_mem_rowBudgetSet (h stress_mem_globalBudgetSet),
    fun h ↦ current_not_mem_globalBudgetSet (h current_mem_rowBudgetSet)⟩

end MathEconLib.Decision
