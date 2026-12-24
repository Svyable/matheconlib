/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.PerformanceDifference
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Discounted occupancy and the overlap certificate for policy loss

`PerformanceDifference` prices a candidate table `v` exactly: `value - v` is the
discounted transport of the one-step residual `δ = step v - v` along the profile's own
transition row. This file turns that identity into an *exposure* certificate. The
normalized discounted visitation distribution of a start state `s`,

`μₛ = (1 - β) ∑' t, β ^ t • P ^ t (s, ·)`,

is built as a genuine `FinDist`: `occupancy`. Its mass on a set `U` of states is the
discounted frequency with which the chain visits `U`, and the exact identity gives

`v s - value s ≥ ℓ • μₛ(U) / (1 - β)`

whenever the residual is nonpositive everywhere and at most `-ℓ` on `U`: the loss at
`s` is at least the per-visit loss `ℓ` times the discounted exposure to `U`, at the
exact `(1 - β)⁻¹` price of `value_le_add_const_of_residual_le`.

Composing with the static restricted-overlap certificate — consumed here as the named
hypothesis `StaticOverlapCertificate`, the division-free Cauchy–Schwarz inequality
`(∑ i, wᵢ Pr(Eᵢ))² ≤ Pr(⋃ i, Eᵢ) • ∑ i, ∑ j, wᵢ wⱼ Pr(Eᵢ ∩ Eⱼ)` for a finite family of
events under one distribution — lower-bounds the exposure of an adverse union from
per-event masses and a restricted overlap row cap, linearly in the number of retained
events rather than quadratically. The second-moment inequality itself is classical;
the contribution here is its transport along discounted occupancy into a statewise
policy-loss certificate.

**What the certificate measures.** `μₛ(U)` is *discounted occupancy*: the
`(1 - β)`-normalized discounted frequency of visits to `U`. It is **not** the
probability of ever hitting `U`. A state visited once, late, contributes almost
nothing to `μₛ(U)` even if it is reached with probability one; a state occupied from
the first period contributes nearly its full mass. Every statement below is about
occupancy, and no conclusion about ever-hitting probabilities should be drawn from it.

## Main declarations

* `transProb`: the `t`-step transition probability of the induced row, through
  `transport`.
* `occupancy`: the discounted visitation distribution `μₛ`, a genuine `FinDist`.
* `occupancy_expect`, `occupancy_eventMass`: its expectation and event mass are the
  `(1 - β)`-normalized discounted transport series.
* `StaticOverlapCertificate`: the static overlap inequality, as an interface.
* `eventMass_union_ge_of_instance`: the row-cap corollary of one instance of the
  static certificate.
* `value_loss_ge_eventMass`: the statewise policy-loss certificate.
* `value_loss_ge_overlap_of_instance`: the composed certificate, exposure bounded
  below by the overlap data.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal Filter

namespace MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- The mass of an event `U` under a finite distribution: the expectation of the
event's indicator. This agrees with `FinDist.probEvent` whenever the latter's
decidability instance is available (`eventMass_eq_probEvent`). -/
noncomputable def eventMass (d : FinDist S) (U : Set S) : ℝ :=
  d.expect (Set.indicator U 1)

theorem eventMass_eq_probEvent (d : FinDist S) (U : Set S) [DecidablePred (· ∈ U)] :
    eventMass d U = d.probEvent U := by
  unfold eventMass
  rw [FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with hx
  · simp [FinDist.pmf_eq_coe]
  · simp

theorem eventMass_nonneg (d : FinDist S) (U : Set S) : 0 ≤ eventMass d U := by
  classical
  unfold eventMass
  exact FinDist.expect_nonneg d _ fun x ↦ by
    rw [Set.indicator_apply]
    split_ifs <;> simp

/-- The static restricted-overlap certificate, as an interface: for every finite
distribution, every finite family of events, and every family of nonnegative
weights, the squared weighted mass is at most the mass of the union times the full
weighted overlap sum. This is the classical division-free second-moment
(Cauchy–Schwarz) inequality; it is *consumed* here as a named hypothesis: the
results below are stated against single instances of it (the unweighted instance
at one distribution and one family feeds `eventMass_union_ge_of_instance`, and
`value_loss_ge_overlap` takes the instance at the occupancy distribution). -/
def StaticOverlapCertificate : Prop :=
  ∀ (d : FinDist S) {ι : Type*} [Fintype ι] (E : ι → Set S) (w : ι → ℝ),
    (∀ i, 0 ≤ w i) →
    (∑ i, w i * eventMass d (E i)) ^ 2 ≤
      eventMass d (⋃ i, E i) * ∑ i, ∑ j, w i * w j * eventMass d (E i ∩ E j)

/-- **Row-cap corollary.** From one instance of the static certificate: if every
event has mass at least `m ≥ 0` and every restricted overlap row sums to at most
`C > 0`, the union has mass at least `(card ι) • m² / C` — linear in the number of
retained events. -/
theorem eventMass_union_ge_of_instance
    {ι : Type*} [Fintype ι] [Nonempty ι] (d : FinDist S) (E : ι → Set S)
    (hCS : (∑ i, eventMass d (E i)) ^ 2 ≤
      eventMass d (⋃ i, E i) * ∑ i, ∑ j, eventMass d (E i ∩ E j))
    {m C : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, m ≤ eventMass d (E i))
    (hC : ∀ i, ∑ j, eventMass d (E i ∩ E j) ≤ C) (hC0 : 0 < C) :
    (Fintype.card ι : ℝ) * m ^ 2 / C ≤ eventMass d (⋃ i, E i) := by
  have h := hCS
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card ι : ℝ) * m ≤ ∑ i, eventMass d (E i) := by
    have h1 : ∑ _i : ι, m = (Fintype.card ι : ℝ) * m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← h1]
    exact Finset.sum_le_sum fun i _ ↦ hm i
  have hX0 : 0 ≤ ∑ i, eventMass d (E i) :=
    le_trans (mul_nonneg hcard.le hm0) hsum
  have hsq : ((Fintype.card ι : ℝ) * m) ^ 2 ≤ (∑ i, eventMass d (E i)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hsum hsum (mul_nonneg hcard.le hm0) hX0
  have hrow : ∑ i, ∑ j, eventMass d (E i ∩ E j) ≤ (Fintype.card ι : ℝ) * C := by
    have h1 : ∑ _i : ι, C = (Fintype.card ι : ℝ) * C := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← h1]
    exact Finset.sum_le_sum fun i _ ↦ hC i
  have hcomb : ((Fintype.card ι : ℝ) * m) ^ 2 ≤
      eventMass d (⋃ i, E i) * ((Fintype.card ι : ℝ) * C) :=
    le_trans hsq (le_trans h
      (mul_le_mul_of_nonneg_left hrow (eventMass_nonneg d _)))
  have h2 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * m ^ 2) ≤
      (Fintype.card ι : ℝ) * (eventMass d (⋃ i, E i) * C) := by
    have e1 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * m ^ 2) =
        ((Fintype.card ι : ℝ) * m) ^ 2 := by ring
    have e2 : (Fintype.card ι : ℝ) * (eventMass d (⋃ i, E i) * C) =
        eventMass d (⋃ i, E i) * ((Fintype.card ι : ℝ) * C) := by ring
    rw [e1, e2]
    exact hcomb
  have h3 : (Fintype.card ι : ℝ) * m ^ 2 ≤ eventMass d (⋃ i, E i) * C :=
    le_of_mul_le_mul_left h2 hcard
  rwa [div_le_iff₀ hC0]

variable (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

/-! ### Transport linearity over finite sums and scalars, iterated -/

theorem transport_zero_apply (s : S) : transport P σ 0 s = 0 := by
  rw [transport, FinDist.expect_eq_sum]
  simp

theorem transport_add_apply (w v : S → ℝ) (s : S) :
    transport P σ (w + v) s = transport P σ w s + transport P σ v s := by
  rw [transport, transport, transport, FinDist.expect_add]

theorem transport_sum_apply {ι : Type*} (F : Finset ι) (w : ι → S → ℝ) (s : S) :
    transport P σ (∑ i ∈ F, w i) s = ∑ i ∈ F, transport P σ (w i) s := by
  classical
  induction F using Finset.induction with
  | empty => simp [transport_zero_apply]
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, transport_add_apply, ih]

theorem transport_iterate_sum_apply {ι : Type*} (F : Finset ι) (w : ι → S → ℝ)
    (t : ℕ) (s : S) :
    (transport P σ)^[t] (∑ i ∈ F, w i) s = ∑ i ∈ F, (transport P σ)^[t] (w i) s := by
  induction t generalizing s with
  | zero => simp [Finset.sum_apply]
  | succ t ih =>
    have hfun : (transport P σ)^[t] (∑ i ∈ F, w i) = ∑ i ∈ F, (transport P σ)^[t] (w i) := by
      funext s
      rw [ih]
      simp only [Finset.sum_apply]
    rw [Function.iterate_succ_apply', hfun, transport_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply']

theorem transport_iterate_smul_apply (c : ℝ) (w : S → ℝ) (t : ℕ) (s : S) :
    (transport P σ)^[t] (c • w) s = c * (transport P σ)^[t] w s := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    have hfun : (transport P σ)^[t] (c • w) = c • (transport P σ)^[t] w := funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfun,
      transport_smul_apply]

theorem transport_iterate_nonneg_apply {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (t : ℕ)
    (s : S) : 0 ≤ (transport P σ)^[t] w s := by
  induction t generalizing s with
  | zero => exact hw s
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact FinDist.expect_nonneg _ _ ih

/-! ### The `t`-step transition probabilities -/

/-- The probability that the chain induced by `σ`, started at `s`, is at `x` after
`t` steps: the `t`-fold transport of the point indicator of `x`. -/
noncomputable def transProb (t : ℕ) (s x : S) : ℝ :=
  (transport P σ)^[t] (Set.indicator {x} 1) s

theorem transProb_nonneg (t : ℕ) (s x : S) : 0 ≤ transProb P σ t s x :=
  transport_iterate_nonneg_apply P σ (fun y ↦ by
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp) t s

theorem transProb_le_one (t : ℕ) (s x : S) : transProb P σ t s x ≤ 1 := by
  have h : (transport P σ)^[t] (Set.indicator {x} 1) s ≤
      (transport P σ)^[t] (fun _ ↦ 1) s :=
    transport_iterate_mono_apply P σ (fun y ↦ by
      classical
      rw [Set.indicator_apply]
      split_ifs <;> simp) t s
  rwa [transport_iterate_const] at h

theorem sum_indicator_singleton (y : S) :
    (∑ x, Set.indicator {x} (1 : S → ℝ)) y = 1 := by
  classical
  rw [Finset.sum_apply]
  simp [Set.indicator_apply, Finset.sum_ite_eq]

theorem sum_transProb (t : ℕ) (s : S) : ∑ x, transProb P σ t s x = 1 := by
  have hsum : (∑ x, Set.indicator {x} (1 : S → ℝ)) = fun _ ↦ 1 := funext sum_indicator_singleton
  calc ∑ x, transProb P σ t s x
      = (transport P σ)^[t] (∑ x, Set.indicator {x} (1 : S → ℝ)) s :=
        (transport_iterate_sum_apply P σ Finset.univ
          (fun x ↦ Set.indicator {x} (1 : S → ℝ)) t s).symm
    _ = (transport P σ)^[t] (fun _ ↦ 1) s := by rw [hsum]
    _ = 1 := by rw [transport_iterate_const]

/-- The kernel expansion of transport: the `t`-step expectation of `w` at `s` is the
`transProb`-weighted sum of the values of `w`. -/
theorem transport_iterate_eq_sum (w : S → ℝ) (t : ℕ) (s : S) :
    (transport P σ)^[t] w s = ∑ x, transProb P σ t s x * w x := by
  have hfun : w = ∑ x, w x • Set.indicator {x} (1 : S → ℝ) := by
    funext y
    classical
    rw [Finset.sum_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq]
  conv_lhs => rw [hfun]
  rw [transport_iterate_sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  show (transport P σ)^[t] (w x • Set.indicator {x} (1 : S → ℝ)) s =
    transProb P σ t s x * w x
  rw [transport_iterate_smul_apply]
  exact mul_comm _ _

theorem summable_transProb (hβ : β < 1) (s x : S) :
    Summable (fun t ↦ (β : ℝ) ^ t * transProb P σ t s x) :=
  summable_transport_series P σ β hβ (Set.indicator {x} 1) s

/-- A finite sum of summable sequences is summable, pointwise. -/
theorem summable_finset_sum_apply {ι : Type*} (F : Finset ι) {f : ℕ → ι → ℝ}
    (hf : ∀ i ∈ F, Summable (f · i)) : Summable (fun t ↦ ∑ i ∈ F, f t i) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F ha ih =>
    have h : (fun t ↦ ∑ i ∈ insert a F, f t i) =
        (fun t ↦ f t a) + (fun t ↦ ∑ i ∈ F, f t i) := by
      funext t
      rw [Finset.sum_insert ha, Pi.add_apply]
    rw [h]
    exact Summable.add (hf a (Finset.mem_insert_self a F))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Interchange of a finite sum with a `tsum`: the finite sum of the column sums is
the `tsum` of the row sums. -/
theorem tsum_finset_sum {ι : Type*} (F : Finset ι) {f : ℕ → ι → ℝ}
    (hf : ∀ i ∈ F, Summable (f · i)) :
    (∑ i ∈ F, ∑' t, f t i) = ∑' t, ∑ i ∈ F, f t i := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F ha ih =>
    have hfa : Summable (f · a) := hf a (Finset.mem_insert_self a F)
    have hFs : Summable (fun t ↦ ∑ i ∈ F, f t i) :=
      summable_finset_sum_apply F (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    calc ∑ i ∈ insert a F, ∑' t, f t i
        = (∑' t, f t a) + ∑ i ∈ F, ∑' t, f t i := Finset.sum_insert ha
      _ = (∑' t, f t a) + ∑' t, ∑ i ∈ F, f t i := by
          rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      _ = ∑' t, (f t a + ∑ i ∈ F, f t i) := (Summable.tsum_add hfa hFs).symm
      _ = ∑' t, ∑ i ∈ insert a F, f t i := by
          refine _root_.tsum_congr fun t ↦ ?_
          rw [Finset.sum_insert ha]

/-! ### The discounted occupancy distribution -/

/-- The occupancy weights are a probability vector: nonnegative coordinates with
total mass one — the `FinDist` membership condition for `occupancy`. -/
theorem occupancy_mem (hβ : β < 1) (s : S) :
    (∀ x, 0 ≤ (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * transProb P σ t s x) ∧
      (∑ x, (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * transProb P σ t s x) = 1 := by
  refine ⟨fun x ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hβ.le))
    (_root_.tsum_nonneg
      (fun t ↦ mul_nonneg (pow_nonneg (NNReal.coe_nonneg β) t)
        (transProb_nonneg P σ t s x))), ?_⟩
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  rw [← Finset.mul_sum, tsum_finset_sum Finset.univ
    fun x _ ↦ summable_transProb P σ β hβ s x]
  have hinner : ∀ t, ∑ x, (β : ℝ) ^ t * transProb P σ t s x = (β : ℝ) ^ t := by
    intro t
    rw [← Finset.mul_sum, sum_transProb, mul_one]
  rw [_root_.tsum_congr hinner,
    (hasSum_geometric_of_lt_one (NNReal.coe_nonneg β) hβ1).tsum_eq]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_lt hβ1).symm)

/-- **The discounted occupancy distribution.** `μₛ = (1 - β) ∑' t, β ^ t • P ^ t (s, ·)`
as a genuine `FinDist`: the point mass at `x` is the `(1 - β)`-normalized discounted
sum of the `t`-step probabilities of being at `x`. Its event masses are discounted
*occupancy* — discounted visit frequencies — not ever-hitting probabilities. -/
noncomputable def occupancy (hβ : β < 1) (s : S) : FinDist S :=
  ⟨fun x ↦ (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * transProb P σ t s x,
    occupancy_mem P σ β hβ s⟩

theorem occupancy_pmf (hβ : β < 1) (s x : S) :
    (occupancy P σ β hβ s).pmf x =
      (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * transProb P σ t s x :=
  rfl

/-- The expectation of `w` under the occupancy distribution is the normalized
discounted transport series of `w`. -/
theorem occupancy_expect (hβ : β < 1) (s : S) (w : S → ℝ) :
    (occupancy P σ β hβ s).expect w =
      (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] w s := by
  calc (occupancy P σ β hβ s).expect w
      = ∑ x, (1 - (β : ℝ)) * ((∑' t, (β : ℝ) ^ t * transProb P σ t s x) * w x) := by
        rw [FinDist.expect_eq_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [occupancy_pmf, smul_eq_mul]
        ring
    _ = (1 - (β : ℝ)) * ∑ x, (∑' t, (β : ℝ) ^ t * transProb P σ t s x) * w x :=
        (Finset.mul_sum ..).symm
    _ = (1 - (β : ℝ)) * ∑ x, ∑' t, ((β : ℝ) ^ t * transProb P σ t s x) * w x := by
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦ _root_.tsum_mul_right.symm
    _ = (1 - (β : ℝ)) * ∑' t, ∑ x, ((β : ℝ) ^ t * transProb P σ t s x) * w x := by
        congr 1
        exact tsum_finset_sum Finset.univ
          fun x _ ↦ (summable_transProb P σ β hβ s x).mul_right (w x)
    _ = (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] w s := by
        congr 1
        refine _root_.tsum_congr fun t ↦ ?_
        rw [show (∑ x, ((β : ℝ) ^ t * transProb P σ t s x) * w x) =
            ∑ x, (β : ℝ) ^ t * (transProb P σ t s x * w x) from
          Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _,
          ← Finset.mul_sum, transport_iterate_eq_sum]

/-- The occupancy mass of `U` is the normalized discounted series of the per-step
probabilities of being in `U`. This is discounted occupancy — the discounted
frequency of visits to `U` — not the probability of ever hitting `U`. -/
theorem occupancy_eventMass (hβ : β < 1) (s : S) (U : Set S) :
    eventMass (occupancy P σ β hβ s) U =
      (1 - (β : ℝ)) * ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (Set.indicator U 1) s := by
  unfold eventMass
  exact occupancy_expect P σ β hβ s (Set.indicator U 1)

/-! ### The policy-loss certificate -/

/-- **Statewise policy-loss certificate.** If the residual `δ = step v - v` of a
candidate table is nonpositive everywhere and at most `-ℓ` on `U`, then the loss
`v s - value s` at every start `s` is at least `ℓ` times the discounted occupancy
of `U` from `s`, at the exact `(1 - β)⁻¹` price:

`ℓ • μₛ(U) / (1 - β) ≤ v s - value s`.

The exposure `μₛ(U)` is discounted occupancy (discounted visit frequency), **not**
the probability of ever hitting `U`. -/
theorem value_loss_ge_eventMass (hβ : β < 1) {v : S → ℝ} {ℓ : ℝ}
    (hδ : residual P σ r β v ≤ 0) (U : Set S)
    (hU : ∀ x ∈ U, residual P σ r β v x ≤ -ℓ) (s : S) :
    ℓ * (eventMass (occupancy P σ β hβ s) U / (1 - (β : ℝ))) ≤
      v s - value P σ r β hβ s := by
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have h1β : (1 - (β : ℝ)) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hβ1).symm
  -- The scaled indicator of `U` is dominated by `-δ`, pointwise.
  have hge : ℓ • Set.indicator U 1 ≤ -residual P σ r β v := by
    classical
    intro x
    rw [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Set.indicator_apply]
    split_ifs with hx
    · simp only [Pi.one_apply, mul_one]
      have h := hU x hx
      linarith
    · simp only [mul_zero]
      have h := hδ x
      simp only [Pi.zero_apply] at h
      linarith
  -- Termwise comparison of the two transported series.
  have hle : ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (ℓ • Set.indicator U 1) s ≤
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (-residual P σ r β v) s :=
    Summable.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left
        (transport_iterate_mono_apply P σ hge t s)
        (pow_nonneg (NNReal.coe_nonneg β) t))
      (summable_transport_series P σ β hβ (ℓ • Set.indicator U 1) s)
      (summable_transport_series P σ β hβ (-residual P σ r β v) s)
  have hleft : ∀ t, (β : ℝ) ^ t * (transport P σ)^[t] (ℓ • Set.indicator U 1) s =
      ((β : ℝ) ^ t * (transport P σ)^[t] (Set.indicator U 1) s) * ℓ := by
    intro t
    rw [transport_iterate_smul_apply]
    ring
  have hright : ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (-residual P σ r β v) s =
      v s - value P σ r β hβ s := by
    have hneg : ∀ t, (β : ℝ) ^ t * (transport P σ)^[t] (-residual P σ r β v) s =
        -((β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s) := by
      intro t
      have hfun : (-residual P σ r β v) = (-1 : ℝ) • residual P σ r β v := by
        simp
      simp only [hfun, transport_iterate_smul_apply]
      ring
    rw [_root_.tsum_congr hneg, _root_.tsum_neg, ← value_sub_eq_tsum P σ r β hβ v s]
    ring
  rw [_root_.tsum_congr hleft, _root_.tsum_mul_right, hright] at hle
  -- `hle` now reads `(∑' t, β ^ t • Prₜ(U)) • ℓ ≤ v s - value s`; divide out `(1 - β)`.
  have hocc : eventMass (occupancy P σ β hβ s) U / (1 - (β : ℝ)) =
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (Set.indicator U 1) s := by
    rw [occupancy_eventMass, mul_div_cancel_left₀ _ h1β]
  rw [hocc, mul_comm ℓ]
  exact hle

/-- **The composed certificate.** The policy-loss bound of
`value_loss_ge_eventMass`, with the discounted exposure of the adverse union
`⋃ i, E i` itself bounded below by one instance of the static overlap certificate:
if every adverse event has occupancy at least `m ≥ 0` from `s` and every restricted
overlap row under `μₛ` sums to at most `C > 0`, then

`ℓ • ((card ι) • m² / C) / (1 - β) ≤ v s - value s`.

The exposure is discounted occupancy of the union, **not** the probability of ever
hitting it. -/
theorem value_loss_ge_overlap_of_instance (hβ : β < 1) {v : S → ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hδ : residual P σ r β v ≤ 0) (s : S)
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Set S)
    (hCS : (∑ i, eventMass (occupancy P σ β hβ s) (E i)) ^ 2 ≤
      eventMass (occupancy P σ β hβ s) (⋃ i, E i) *
        ∑ i, ∑ j, eventMass (occupancy P σ β hβ s) (E i ∩ E j))
    {m C : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i, m ≤ eventMass (occupancy P σ β hβ s) (E i))
    (hC : ∀ i, ∑ j, eventMass (occupancy P σ β hβ s) (E i ∩ E j) ≤ C) (hC0 : 0 < C)
    (hU : ∀ x ∈ ⋃ i, E i, residual P σ r β v x ≤ -ℓ) :
    ℓ * ((Fintype.card ι : ℝ) * m ^ 2 / C) / (1 - (β : ℝ)) ≤
      v s - value P σ r β hβ s := by
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have h1 := value_loss_ge_eventMass P σ r β hβ hδ (⋃ i, E i) hU s
  have h2 := eventMass_union_ge_of_instance (occupancy P σ β hβ s) E hCS hm0 hm hC hC0
  refine le_trans ?_ h1
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hℓ
  rw [div_le_iff₀ h1β, div_mul_cancel₀ _ (ne_of_gt h1β)]
  exact h2

/-- The composed certificate against the static overlap certificate
`StaticOverlapCertificate`, consumed here in the form instantiated at the
occupancy distribution `occupancy P σ β hβ s` and the family `E` (the one-step
application of the interface at that distribution and family, universally
quantified over the weights only). The exposure is discounted occupancy of the
union, **not** the probability of ever hitting it. -/
theorem value_loss_ge_overlap (hβ : β < 1)
    {v : S → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : residual P σ r β v ≤ 0) (s : S)
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Set S)
    (hcert : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i * eventMass (occupancy P σ β hβ s) (E i)) ^ 2 ≤
        eventMass (occupancy P σ β hβ s) (⋃ i, E i) *
          ∑ i, ∑ j, w i * w j * eventMass (occupancy P σ β hβ s) (E i ∩ E j))
    {m C : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i, m ≤ eventMass (occupancy P σ β hβ s) (E i))
    (hC : ∀ i, ∑ j, eventMass (occupancy P σ β hβ s) (E i ∩ E j) ≤ C) (hC0 : 0 < C)
    (hU : ∀ x ∈ ⋃ i, E i, residual P σ r β v x ≤ -ℓ) :
    ℓ * ((Fintype.card ι : ℝ) * m ^ 2 / C) / (1 - (β : ℝ)) ≤
      v s - value P σ r β hβ s := by
  have hCS : (∑ i, eventMass (occupancy P σ β hβ s) (E i)) ^ 2 ≤
      eventMass (occupancy P σ β hβ s) (⋃ i, E i) *
        ∑ i, ∑ j, eventMass (occupancy P σ β hβ s) (E i ∩ E j) := by
    simpa using hcert (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  exact value_loss_ge_overlap_of_instance P σ r β hβ hℓ hδ s E hCS hm0 hm hC hC0 hU

end MathEconLib.GameTheory.StrategicGame.StationaryEvaluation
