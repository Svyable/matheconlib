/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.AdjacentRepair
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Which group payments a minimum budget pins down

In the information-constrained repair model, every feasible payment lies above the
componentwise least payment `t` (`pathPayment_least`), so every nonnegative-weight budget is
minimized by `t`. Other minimizers usually exist. This file describes them exactly.

Call a household comparison from group `u` to group `v` *binding* at `t` when it holds with
equality. The binding comparisons form a directed graph on groups.

* `pinned_iff_activeReach_positive` (pinning criterion): a group's payment takes the same value in
  every minimum-budget solution iff some forward path of binding comparisons leads from that group
  to a group containing a household of positive weight. A group with no population can therefore
  have a uniquely determined, strictly positive payment.
* `exists_unpinned_raise` (unpinned raise): otherwise, raising every group reachable from it by any
  common amount up to the smallest slack of a comparison leaving that set gives another
  minimum-budget solution. `feasible_raise_iff` states the exact window for any set of groups.
* `displacement_le_iff`, `displacement_eq_iff` (displacement order): for an unpinned group `g`,
  every minimum-budget solution moves `v` at least as much as `g` iff `v` is reachable from `g`,
  and `g`, `v` move in lockstep iff they are mutually reachable. So the strongly connected
  components of the binding graph among unpinned groups are the units of policy flexibility.
* `exists_raise_minBudget_iff` (flexibility directions): a set of groups can rise together by a
  positive amount at minimum budget iff it is closed under binding comparisons and carries no
  positive weight.

The direction of the edges matters. `upper_free_example` uses the same economy and least payment
as `lower_pinned_example`, with a binding comparison from the populated group into the empty
group. That empty group keeps its ranked tight-payment certificate (`TightPaymentCertificate`),
so its least payment is certified, but its payment is not pinned: it can rise without bound.

Classical ingredients: systems of difference constraints and their shortest-path potentials,
through the path-potential theorem of Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra
Barretto de Queiroz that the parent file instantiates, and the complementary-slackness picture of
an optimal face of a linear program, where only binding constraints matter near an optimum.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples.InformationRepair

open Finset

variable {I G : Type*} (label : I → G) (earn net : I → ℝ) (line rate : ℝ)

/-! ## The binding comparison graph -/

/-- A household comparison from group `u` to group `v` holds with equality at `pay`. -/
@[expose] def ActiveEdge (pay : G → ℝ) (u v : G) : Prop :=
  ∃ i j, label i = u ∧ label j = v ∧ earn i ≤ earn j ∧
    net i + pay u + rate * (earn j - earn i) = net j + pay v

/-- Forward reachability through binding comparisons, including the empty path. -/
@[expose] def ActiveReach (pay : G → ℝ) : G → G → Prop :=
  Relation.ReflTransGen (ActiveEdge label earn net rate pay)

/-- A binding comparison passes any feasible displacement forward: it can only grow. -/
theorem sub_le_sub_of_activeEdge {t q : G → ℝ} (hq : Feasible label earn net line rate q)
    {u v : G} (h : ActiveEdge label earn net rate t u v) : q u - t u ≤ q v - t v := by
  obtain ⟨i, j, rfl, rfl, hij, he⟩ := h
  have hc := hq.2.2 i j hij
  linarith only [hc, he]

/-- Displacements from `t` are monotone along forward binding paths. -/
theorem sub_le_sub_of_activeReach {t q : G → ℝ} (hq : Feasible label earn net line rate q)
    {u v : G} (h : ActiveReach label earn net rate t u v) : q u - t u ≤ q v - t v := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (sub_le_sub_of_activeEdge label earn net line rate hq he)

/-! ## Raising a set of payments -/

open Classical in
/-- Raise the payment of every group in `S` by `δ`. -/
@[expose] noncomputable def raise (pay : G → ℝ) (S : Set G) (δ : ℝ) (g : G) : ℝ :=
  if g ∈ S then pay g + δ else pay g

theorem raise_of_mem {pay : G → ℝ} {S : Set G} {δ : ℝ} {g : G} (hg : g ∈ S) :
    raise pay S δ g = pay g + δ := by
  classical
  simp [raise, hg]

theorem raise_of_notMem {pay : G → ℝ} {S : Set G} {δ : ℝ} {g : G} (hg : g ∉ S) :
    raise pay S δ g = pay g := by
  classical
  simp [raise, hg]

/-- The slack of a household comparison at `pay`. -/
@[expose] def comparisonSlack (pay : G → ℝ) (i j : I) : ℝ :=
  net j + pay (label j) - (net i + pay (label i) + rate * (earn j - earn i))

/-- Exact raise window: raising a set of groups by `δ ≥ 0` keeps a feasible payment feasible iff
`δ` is at most the slack of every comparison leaving the set. Floors, nonnegativity and every
other comparison are untouched. -/
theorem feasible_raise_iff {pay : G → ℝ} (hp : Feasible label earn net line rate pay)
    {S : Set G} {δ : ℝ} (hδ : 0 ≤ δ) :
    Feasible label earn net line rate (raise pay S δ) ↔
      ∀ i j, earn i ≤ earn j → label i ∈ S → label j ∉ S →
        δ ≤ comparisonSlack label earn net rate pay i j := by
  constructor
  · intro h i j hij hi hj
    have hc := h.2.2 i j hij
    rw [raise_of_mem hi, raise_of_notMem hj] at hc
    unfold comparisonSlack
    linarith only [hc]
  · intro h
    have hle : ∀ g, pay g ≤ raise pay S δ g := by
      intro g
      by_cases hg : g ∈ S
      · rw [raise_of_mem hg]
        linarith only [hδ]
      · rw [raise_of_notMem hg]
    refine ⟨fun g ↦ (hp.1 g).trans (hle g), fun i ↦ ?_, ?_⟩
    · linarith only [hp.2.1 i, hle (label i)]
    · intro i j hij
      have hc := hp.2.2 i j hij
      by_cases hi : label i ∈ S <;> by_cases hj : label j ∈ S
      · rw [raise_of_mem hi, raise_of_mem hj]
        linarith only [hc]
      · have hs := h i j hij hi hj
        unfold comparisonSlack at hs
        rw [raise_of_mem hi, raise_of_notMem hj]
        linarith only [hs]
      · rw [raise_of_notMem hi, raise_of_mem hj]
        linarith only [hc, hδ]
      · rw [raise_of_notMem hi, raise_of_notMem hj]
        exact hc

/-- A set of groups closed under binding comparisons. -/
@[expose] def ActiveClosed (pay : G → ℝ) (S : Set G) : Prop :=
  ∀ u v, u ∈ S → ActiveEdge label earn net rate pay u v → v ∈ S

/-- Everything reachable from a group is closed under binding comparisons. -/
theorem activeClosed_reach (pay : G → ℝ) (g : G) :
    ActiveClosed label earn net rate pay {v | ActiveReach label earn net rate pay g v} :=
  fun _ _ hu he ↦ Relation.ReflTransGen.tail hu he

private theorem finite_pos_floor {A : Type*} [Finite A] (f : A → ℝ)
    (hf : ∀ a, 0 < f a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ f a := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let f' : Option A → ℝ := fun a ↦ a.elim 1 f
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f'
    ⟨none, Finset.mem_univ _⟩
  refine ⟨f' i, ?_, fun a ↦ hi (some a) (Finset.mem_univ _)⟩
  cases i with
  | none => exact zero_lt_one
  | some a => exact hf a

/-- Every comparison leaving a binding-closed set has strictly positive slack, so for finitely many
households a positive common raise of the whole set stays feasible. -/
theorem exists_raise_window [Finite I] {pay : G → ℝ} (hp : Feasible label earn net line rate pay)
    {S : Set G} (hS : ActiveClosed label earn net rate pay S) :
    ∃ ε > 0, ∀ δ, 0 ≤ δ → δ ≤ ε → Feasible label earn net line rate (raise pay S δ) := by
  classical
  let f : I × I → ℝ := fun ij ↦
    if earn ij.1 ≤ earn ij.2 ∧ label ij.1 ∈ S ∧ label ij.2 ∉ S then
      comparisonSlack label earn net rate pay ij.1 ij.2 else 1
  have hf : ∀ ij, 0 < f ij := by
    rintro ⟨i, j⟩
    by_cases h : earn i ≤ earn j ∧ label i ∈ S ∧ label j ∉ S
    · simp only [f, h, and_self, not_false_eq_true, ↓reduceIte]
      unfold comparisonSlack
      apply sub_pos.mpr
      apply lt_of_le_of_ne (hp.2.2 i j h.1)
      intro he
      exact h.2.2 (hS _ _ h.2.1 ⟨i, j, rfl, rfl, h.1, he⟩)
    · simp only [f, h, ↓reduceIte]
      exact zero_lt_one
  obtain ⟨ε, hε, hmin⟩ := finite_pos_floor f hf
  refine ⟨ε, hε, fun δ hδ hδε ↦ (feasible_raise_iff label earn net line rate hp hδ).2 ?_⟩
  intro i j hij hi hj
  have h : earn i ≤ earn j ∧ label i ∈ S ∧ label j ∉ S := ⟨hij, hi, hj⟩
  have hm := hmin (i, j)
  simp only [f, h, and_self, not_false_eq_true, ↓reduceIte] at hm
  exact hδε.trans hm

/-- Every feasible repair problem has a componentwise least feasible payment. The feasible payment
itself serves as the auxiliary cap in the parent file's cycle certificate. -/
theorem exists_least_feasible {pay : G → ℝ} (hp : Feasible label earn net line rate pay) :
    ∃ t, Feasible label earn net line rate t ∧
      ∀ q, Feasible label earn net line rate q → t ≤ q := by
  have h := Quiver.hasNoNegativeCycle_of_potential
    (paymentPotential_valid label earn net line rate hp le_rfl)
  exact ⟨pathPayment label earn net line rate pay,
    (pathPayment_feasible label earn net line rate h).1,
    fun q hq ↦ pathPayment_least label earn net line rate h hq⟩

/-! ## The optimal face -/

/-- Pinning on a face: fix the least payment on a set of groups `P`. Among feasible payments that
agree with `t` on `P`, the payment of `g` is forced iff a forward binding path leads from `g`
into `P`. -/
theorem fixed_on_face_iff [Finite I] {t : G → ℝ} (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) (P : G → Prop) (g : G) :
    (∀ q, Feasible label earn net line rate q → (∀ p, P p → q p = t p) → q g = t g) ↔
      ∃ p, P p ∧ ActiveReach label earn net rate t g p := by
  constructor
  · intro h
    by_contra hn
    simp only [not_exists, not_and] at hn
    obtain ⟨ε, hε, hwin⟩ := exists_raise_window label earn net line rate ht
      (activeClosed_reach label earn net rate t g)
    have hq := h _ (hwin ε hε.le le_rfl)
      (fun p hp ↦ raise_of_notMem (fun hr ↦ hn p hp hr))
    rw [raise_of_mem (show g ∈ {v | ActiveReach label earn net rate t g v} from
      Relation.ReflTransGen.refl)] at hq
    linarith only [hq, hε]
  · rintro ⟨p, hp, hr⟩ q hq hqP
    have h1 := sub_le_sub_of_activeReach label earn net line rate hq hr
    rw [hqP p hp] at h1
    have h2 := hleast q hq g
    linarith only [h1, h2]

section Budget

variable [Fintype I]

/-- Total payments under nonnegative household weights, for instance population shares. -/
@[expose] def budget (μ : I → ℝ) (q : G → ℝ) : ℝ := ∑ i, μ i * q (label i)

/-- A feasible payment with the smallest budget among all feasible payments. -/
@[expose] def IsMinBudget (μ : I → ℝ) (q : G → ℝ) : Prop :=
  Feasible label earn net line rate q ∧
    ∀ q', Feasible label earn net line rate q' → budget label μ q ≤ budget label μ q'

/-- A group's payment is pinned when all minimum-budget solutions agree on it. -/
@[expose] def Pinned (μ : I → ℝ) (g : G) : Prop :=
  ∀ q q', IsMinBudget label earn net line rate μ q →
    IsMinBudget label earn net line rate μ q' → q g = q' g

/-- The minimum-budget solutions are exactly the feasible payments that agree with the least
payment on every household of positive weight. -/
theorem isMinBudget_iff {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) {q : G → ℝ} :
    IsMinBudget label earn net line rate μ q ↔
      Feasible label earn net line rate q ∧ ∀ i, 0 < μ i → q (label i) = t (label i) := by
  constructor
  · rintro ⟨hq, hmin⟩
    refine ⟨hq, ?_⟩
    have hle := hmin t ht
    have hterm : ∀ i ∈ (univ : Finset I), 0 ≤ μ i * (q (label i) - t (label i)) :=
      fun i _ ↦ mul_nonneg (hμ i) (sub_nonneg.2 (hleast q hq _))
    have hdiff : ∑ i, μ i * (q (label i) - t (label i)) =
        budget label μ q - budget label μ t := by
      simp only [budget, mul_sub, Finset.sum_sub_distrib]
    have hsum : ∑ i, μ i * (q (label i) - t (label i)) = 0 :=
      le_antisymm (by linarith only [hdiff, hle]) (Finset.sum_nonneg hterm)
    intro i hi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum i (mem_univ _)
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hi.ne'
    · linarith only [h]
  · rintro ⟨hq, heq⟩
    refine ⟨hq, fun q' hq' ↦ ?_⟩
    have hbt : budget label μ q = budget label μ t := by
      unfold budget
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (hμ i).lt_or_eq with h | h
      · rw [heq i h]
      · rw [← h, zero_mul, zero_mul]
    rw [hbt]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hleast q' hq' _) (hμ i)

/-- Pinning criterion (reverse-tight reachability). With nonnegative weights and least feasible
payment `t`, a group's payment is the same in every minimum-budget solution iff a forward path of
binding comparisons at `t` leads from it to a group containing a household of positive weight.
The group itself may have no weight at all. -/
theorem pinned_iff_activeReach_positive {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) (g : G) :
    Pinned label earn net line rate μ g ↔
      ∃ i, 0 < μ i ∧ ActiveReach label earn net rate t g (label i) := by
  have hmin : ∀ q, IsMinBudget label earn net line rate μ q ↔
      Feasible label earn net line rate q ∧ ∀ i, 0 < μ i → q (label i) = t (label i) :=
    fun q ↦ isMinBudget_iff label earn net line rate hμ ht hleast
  have htmin : IsMinBudget label earn net line rate μ t := (hmin t).2 ⟨ht, fun _ _ ↦ rfl⟩
  have hface := fixed_on_face_iff label earn net line rate ht hleast
    (fun p ↦ ∃ i, label i = p ∧ 0 < μ i) g
  constructor
  · intro hpin
    obtain ⟨p, ⟨i, rfl, hi⟩, hr⟩ := hface.1 fun q hq hqP ↦
      hpin q t ((hmin q).2 ⟨hq, fun i hi ↦ hqP _ ⟨i, rfl, hi⟩⟩) htmin
    exact ⟨i, hi, hr⟩
  · rintro ⟨i, hi, hr⟩
    have hfix := hface.2 ⟨label i, ⟨i, rfl, hi⟩, hr⟩
    have hfix' : ∀ q, IsMinBudget label earn net line rate μ q → q g = t g := by
      intro q hq
      obtain ⟨hqf, hqe⟩ := (hmin q).1 hq
      exact hfix q hqf (by rintro _ ⟨j, rfl, hj⟩; exact hqe j hj)
    intro q q' hq hq'
    rw [hfix' q hq, hfix' q' hq']

/-- Unpinned raise: an unpinned group and everything it reaches by binding comparisons can rise
together, by any amount up to a positive window, without changing the minimum budget. -/
theorem exists_unpinned_raise {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) {g : G}
    (hg : ¬ Pinned label earn net line rate μ g) :
    ∃ ε > 0, ∀ δ, 0 ≤ δ → δ ≤ ε → IsMinBudget label earn net line rate μ
      (raise t {v | ActiveReach label earn net rate t g v} δ) := by
  rw [pinned_iff_activeReach_positive label earn net line rate hμ ht hleast] at hg
  simp only [not_exists, not_and] at hg
  obtain ⟨ε, hε, hwin⟩ := exists_raise_window label earn net line rate ht
    (activeClosed_reach label earn net rate t g)
  refine ⟨ε, hε, fun δ hδ hδε ↦
    (isMinBudget_iff label earn net line rate hμ ht hleast).2 ⟨hwin δ hδ hδε, ?_⟩⟩
  intro i hi
  exact raise_of_notMem (hg i hi)

/-- Flexibility directions: raising a set of groups `S` together by some positive amount gives
another minimum-budget solution iff `S` is closed under binding comparisons and contains no group
with a household of positive weight. With `displacement_eq_iff`, every minimum-budget direction
is constant on the strongly connected components of the binding graph among unpinned groups. -/
theorem exists_raise_minBudget_iff {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) (S : Set G) :
    (∃ δ > 0, IsMinBudget label earn net line rate μ (raise t S δ)) ↔
      ActiveClosed label earn net rate t S ∧ ∀ i, 0 < μ i → label i ∉ S := by
  have hmin : ∀ q, IsMinBudget label earn net line rate μ q ↔
      Feasible label earn net line rate q ∧ ∀ i, 0 < μ i → q (label i) = t (label i) :=
    fun q ↦ isMinBudget_iff label earn net line rate hμ ht hleast
  constructor
  · rintro ⟨δ, hδ, hq⟩
    obtain ⟨hf, he⟩ := (hmin _).1 hq
    refine ⟨fun u v hu huv ↦ ?_, fun i hi hS ↦ ?_⟩
    · by_contra hv
      obtain ⟨i, j, rfl, rfl, hij, htight⟩ := huv
      have hs := (feasible_raise_iff label earn net line rate ht hδ.le).1 hf i j hij hu hv
      unfold comparisonSlack at hs
      linarith only [hs, htight, hδ]
    · have h := he i hi
      rw [raise_of_mem hS] at h
      linarith only [h, hδ]
  · rintro ⟨hS, hpos⟩
    obtain ⟨ε, hε, hwin⟩ := exists_raise_window label earn net line rate ht hS
    exact ⟨ε, hε, (hmin _).2 ⟨hwin ε hε.le le_rfl, fun i hi ↦ raise_of_notMem (hpos i hi)⟩⟩

/-- Displacement order: for an unpinned group `g`, every minimum-budget solution moves `v` at
least as much as `g` exactly when `v` is reachable from `g` by binding comparisons. -/
theorem displacement_le_iff {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) {g : G}
    (hg : ¬ Pinned label earn net line rate μ g) (v : G) :
    (∀ q, IsMinBudget label earn net line rate μ q → q g - t g ≤ q v - t v) ↔
      ActiveReach label earn net rate t g v := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨ε, hε, hraise⟩ := exists_unpinned_raise label earn net line rate hμ ht hleast hg
    have hq := h _ (hraise ε hε.le le_rfl)
    rw [raise_of_mem (show g ∈ {w | ActiveReach label earn net rate t g w} from
      Relation.ReflTransGen.refl), raise_of_notMem hv] at hq
    linarith only [hq, hε]
  · intro hr q hq
    exact sub_le_sub_of_activeReach label earn net line rate hq.1 hr

/-- Lockstep: an unpinned group and `v` move by the same amount in every minimum-budget solution
exactly when each is reachable from the other by binding comparisons. -/
theorem displacement_eq_iff {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) {g : G}
    (hg : ¬ Pinned label earn net line rate μ g) (v : G) :
    (∀ q, IsMinBudget label earn net line rate μ q → q g - t g = q v - t v) ↔
      ActiveReach label earn net rate t g v ∧ ActiveReach label earn net rate t v g := by
  have hpin := pinned_iff_activeReach_positive label earn net line rate hμ ht hleast
  constructor
  · intro h
    have hgv := (displacement_le_iff label earn net line rate hμ ht hleast hg v).1
      fun q hq ↦ (h q hq).le
    have hv : ¬ Pinned label earn net line rate μ v := by
      intro hpv
      obtain ⟨i, hi, hr⟩ := (hpin v).1 hpv
      exact hg ((hpin g).2 ⟨i, hi, hgv.trans hr⟩)
    exact ⟨hgv, (displacement_le_iff label earn net line rate hμ ht hleast hv g).1
      fun q hq ↦ (h q hq).ge⟩
  · rintro ⟨hgv, hvg⟩ q hq
    exact le_antisymm (sub_le_sub_of_activeReach label earn net line rate hq.1 hgv)
      (sub_le_sub_of_activeReach label earn net line rate hq.1 hvg)

/-- With no weight anywhere, nothing is pinned. -/
theorem not_pinned_of_weight_zero {t : G → ℝ} (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) (g : G) :
    ¬ Pinned label earn net line rate (fun _ ↦ 0) g := by
  rw [pinned_iff_activeReach_positive label earn net line rate (fun _ ↦ le_rfl) ht hleast]
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

/-- Under a finite population distribution the budget is the expected payment of `#1077`. -/
theorem budget_pmf (d : FinDist I) (q : G → ℝ) :
    budget label d.pmf q = d.expect (fun i ↦ q (label i)) := by
  simp only [budget, FinDist.expect_eq_sum, smul_eq_mul]

/-- The pinning criterion for the expected budget of a finite population distribution: all
expected-budget minimizers agree on `g` iff a binding path leads from `g` to a group with a
household of positive probability. -/
theorem expect_pinned_iff (d : FinDist I) {t : G → ℝ}
    (ht : Feasible label earn net line rate t)
    (hleast : ∀ q, Feasible label earn net line rate q → t ≤ q) (g : G) :
    (∀ q q',
      (Feasible label earn net line rate q ∧ ∀ r, Feasible label earn net line rate r →
        d.expect (fun i ↦ q (label i)) ≤ d.expect (fun i ↦ r (label i))) →
      (Feasible label earn net line rate q' ∧ ∀ r, Feasible label earn net line rate r →
        d.expect (fun i ↦ q' (label i)) ≤ d.expect (fun i ↦ r (label i))) →
      q g = q' g) ↔
      ∃ i, 0 < d.pmf i ∧ ActiveReach label earn net rate t g (label i) := by
  rw [← pinned_iff_activeReach_positive label earn net line rate d.nonneg ht hleast]
  simp only [Pinned, IsMinBudget, budget_pmf]

end Budget

/-! ## Controls

One economy for all three controls: two groups `0` and `1`, one household each, earnings
`0` and `1`, net incomes zero, income floor `1` and full retention. The least payment is
`(1, 2)` and the comparison from group `0` to group `1` binds. -/

/-- Group labels of the controls: one household per group. -/
abbrev ctlLabel : Fin 2 → Fin 2 := id

/-- Earnings `0` and `1`. -/
abbrev ctlEarn (i : Fin 2) : ℝ := i.val

/-- Least payment `(1, 2)`. -/
abbrev ctlLeast (g : Fin 2) : ℝ := g.val + 1

theorem ctl_feasible :
    Feasible ctlLabel ctlEarn (fun _ ↦ 0) 1 1 ctlLeast := by
  refine ⟨fun g ↦ by positivity, fun i ↦ ?_, fun i j _ ↦ le_of_eq ?_⟩
  · have : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    simp only [ctlLabel, ctlLeast, id]
    linarith only [this]
  · simp only [ctlLabel, ctlLeast, ctlEarn, id]
    ring

theorem ctl_least (q : Fin 2 → ℝ) (hq : Feasible ctlLabel ctlEarn (fun _ ↦ 0) 1 1 q) :
    ctlLeast ≤ q := by
  have h0 := hq.2.1 0
  have h01 := hq.2.2 0 1 (by norm_num [ctlEarn])
  simp only [ctlLabel, ctlEarn, id] at h0 h01
  norm_num at h0 h01
  intro g
  fin_cases g
  · norm_num [ctlLeast]
    linarith only [h0]
  · norm_num [ctlLeast]
    linarith only [h0, h01]

theorem ctl_activeEdge :
    ActiveEdge ctlLabel ctlEarn (fun _ ↦ 0) 1 ctlLeast 0 1 :=
  ⟨0, 1, rfl, rfl, by norm_num [ctlEarn], by norm_num [ctlEarn, ctlLeast]⟩

/-- Zero population, pinned and positive. All weight sits in group `1`. Group `0` has no
population, yet every minimum-budget solution pays it exactly `1`: the binding comparison into
the populated group forces it. -/
theorem lower_pinned_example :
    (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) 0 = 0 ∧
      Pinned ctlLabel ctlEarn (fun _ ↦ 0) 1 1 (fun i ↦ if i = 1 then 1 else 0) 0 ∧
      ∀ q, IsMinBudget ctlLabel ctlEarn (fun _ ↦ 0) 1 1
        (fun i ↦ if i = 1 then 1 else 0) q → q 0 = 1 := by
  have hμ : ∀ i : Fin 2, (0 : ℝ) ≤ if i = 1 then 1 else 0 := by
    intro i; split_ifs <;> norm_num
  have hpin : Pinned ctlLabel ctlEarn (fun _ ↦ 0) 1 1 (fun i ↦ if i = 1 then 1 else 0) 0 :=
    (pinned_iff_activeReach_positive ctlLabel ctlEarn (fun _ ↦ 0) 1 1 hμ ctl_feasible
      ctl_least 0).2 ⟨1, by norm_num, Relation.ReflTransGen.single ctl_activeEdge⟩
  refine ⟨by norm_num, hpin, fun q hq ↦ ?_⟩
  have htmin := (isMinBudget_iff ctlLabel ctlEarn (fun _ ↦ 0) 1 1 hμ ctl_feasible
    ctl_least).2 ⟨ctl_feasible, fun _ _ ↦ rfl⟩
  rw [hpin q ctlLeast hq htmin]
  norm_num [ctlLeast]

/-- Direction matters. Same economy and least payment, all weight in group `0`. Group `1` is
tied to the populated group by a binding comparison, and its least payment has a ranked
tight-payment certificate, yet its payment is not pinned: `(1, 2 + δ)` is a minimum-budget
solution for every `δ ≥ 0`. -/
theorem upper_free_example :
    ActiveEdge ctlLabel ctlEarn (fun _ ↦ 0) 1 ctlLeast 0 1 ∧
      (∃ rank, TightPaymentCertificate ctlLabel ctlEarn (fun _ ↦ 0) 1 1 ctlLeast rank) ∧
      (∀ δ : ℝ, 0 ≤ δ → IsMinBudget ctlLabel ctlEarn (fun _ ↦ 0) 1 1
        (fun i ↦ if i = 0 then 1 else 0) (raise ctlLeast {1} δ)) ∧
      ¬ Pinned ctlLabel ctlEarn (fun _ ↦ 0) 1 1 (fun i ↦ if i = 0 then 1 else 0) 1 := by
  have hμ : ∀ i : Fin 2, (0 : ℝ) ≤ if i = 0 then 1 else 0 := by
    intro i; split_ifs <;> norm_num
  have hraise : ∀ δ : ℝ, 0 ≤ δ → IsMinBudget ctlLabel ctlEarn (fun _ ↦ 0) 1 1
      (fun i ↦ if i = 0 then 1 else 0) (raise ctlLeast {1} δ) := by
    intro δ hδ
    refine (isMinBudget_iff ctlLabel ctlEarn (fun _ ↦ 0) 1 1 hμ ctl_feasible ctl_least).2
      ⟨(feasible_raise_iff ctlLabel ctlEarn (fun _ ↦ 0) 1 1 ctl_feasible hδ).2 ?_, ?_⟩
    · intro i j hij hi hj
      simp only [ctlLabel, id, Set.mem_singleton_iff] at hi hj
      subst hi
      fin_cases j
      · norm_num [ctlEarn] at hij
      · exact absurd rfl hj
    · intro i hi
      fin_cases i
      · exact raise_of_notMem (by simp)
      · norm_num at hi
  refine ⟨ctl_activeEdge, ?_, hraise, fun hpin ↦ ?_⟩
  · exact (least_iff_exists_tightPaymentCertificate ctlLabel ctlEarn (fun _ ↦ 0) 1 1 ctlLeast
      ctl_feasible).1 ctl_least
  · have h := hpin _ _ (hraise 0 le_rfl) (hraise 1 zero_le_one)
    rw [raise_of_mem (Set.mem_singleton 1), raise_of_mem (Set.mem_singleton 1)] at h
    norm_num at h

/-- Slackening the binding comparison frees the empty group, and the exact window is the slack.
Group `1`'s household now has net income `3`, so the least payment is `(1, 0)` and the
comparison from group `0` has slack `1`. With all weight in group `1`, raising group `0` by
`δ ≥ 0` gives a minimum-budget solution exactly when `δ ≤ 1`. -/
theorem slack_window_example (δ : ℝ) (hδ : 0 ≤ δ) :
    IsMinBudget ctlLabel ctlEarn (fun i ↦ 3 * (i.val : ℝ)) 1 1
        (fun i ↦ if i = 1 then 1 else 0) (raise (fun g ↦ 1 - (g.val : ℝ)) {0} δ) ↔
      δ ≤ 1 := by
  have hμ : ∀ i : Fin 2, (0 : ℝ) ≤ if i = 1 then 1 else 0 := by
    intro i; split_ifs <;> norm_num
  have ht : Feasible ctlLabel ctlEarn (fun i ↦ 3 * (i.val : ℝ)) 1 1
      (fun g ↦ 1 - (g.val : ℝ)) := by
    refine ⟨fun g ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases g <;> norm_num
    · fin_cases i <;> norm_num [ctlLabel]
    · fin_cases i <;> fin_cases j <;> norm_num [ctlLabel, ctlEarn] at *
  have hleast : ∀ q, Feasible ctlLabel ctlEarn (fun i ↦ 3 * (i.val : ℝ)) 1 1 q →
      (fun g ↦ 1 - (g.val : ℝ)) ≤ q := by
    intro q hq g
    have h0 := hq.2.1 0
    have h1 := hq.1 1
    simp only [ctlLabel, id] at h0
    fin_cases g
    · norm_num at h0 ⊢
      linarith only [h0]
    · norm_num at h1 ⊢
      exact h1
  rw [isMinBudget_iff ctlLabel ctlEarn _ 1 1 hμ ht hleast,
    feasible_raise_iff ctlLabel ctlEarn _ 1 1 ht hδ]
  constructor
  · rintro ⟨h, _⟩
    have hs := h 0 1 (by norm_num [ctlEarn]) (by simp [ctlLabel]) (by simp [ctlLabel])
    norm_num [comparisonSlack, ctlLabel, ctlEarn] at hs
    exact hs
  · intro hδ1
    refine ⟨fun i j hij hi hj ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [ctlLabel, id, Set.mem_singleton_iff] at hi hj
      subst hi
      fin_cases j
      · exact absurd rfl hj
      · norm_num [comparisonSlack, ctlLabel, ctlEarn]
        exact hδ1
    · fin_cases i
      · norm_num at hi
      · exact raise_of_notMem (by simp)

end MathEconLib.Probability.FinDist.Examples.InformationRepair
