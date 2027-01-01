/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Finite assignment and event-weighted estimation

Proposed PO5 interface for design issue #2109, following Tetsuya Kaji's review and Lean
sketches on MathEconLib #1476, review 6579626656. The event-indexed, real-module formulation
also covers survey inclusion totals. See Aronow and Samii (2017), Proposition 8.1 and
Corollary 8.1, https://arxiv.org/html/1305.6156#S8.Thmprop1, and Sävje (2024), Definition 1
and Section 4.3, https://ar5iv.labs.arxiv.org/html/2103.06471v2#Thmdefinition1.
The proofs use the native conditional expectation and do not assume independence.
Exposure-only responses on the assignment support are an additional identifying restriction,
not a premise of general design-conditional unbiasedness.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.CausalInference

namespace AssignmentEstimation

variable {A I R V : Type*} [Fintype A] [Fintype I] [AddCommMonoid V] [Module ℝ V]

/-- Event-weighted Horvitz–Thompson total of recorded outcomes.
Each unit can have a different inclusion event. The estimator is a total; normalization
by population size is a separate choice. Positive event mass is required by its expectation
theorem, not by the totalized real inverse in this definition. -/
noncomputable def eventHT (Q : FinDist A) (E : I → Set A)
    [∀ i, DecidablePred (· ∈ E i)] (observed : A → I → V) (a : A) : V :=
  ∑ i, if a ∈ E i then (Q.probEvent (E i))⁻¹ • observed a i else 0

/-- Under assignment-support consistency and first-order event positivity, the HT total
targets the sum of design-conditional response means. Arbitrary interference is allowed. -/
theorem expect_eventHT (Q : FinDist A) (E : I → Set A)
    [∀ i, DecidablePred (· ∈ E i)] (observed : A → I → V)
    (Y : PotentialResponse A I V) (hpos : ∀ i, 0 < Q.probEvent (E i))
    (hcons : ∀ a, 0 < Q.pmf a → ∀ i, observed a i = Y a i) :
    Q.expect (eventHT Q E observed) =
      ∑ i, (Q.conditionalOn (E i) (hpos i)).expect (fun a ↦ Y a i) := by
  simp only [eventHT, FinDist.expect_eq_sum Q, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FinDist.expect_conditionalOn, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ E i
  · simp only [ite_eq_left ha, smul_smul, ← FinDist.pmf_eq_coe]
    rw [mul_comm (Q.pmf a) ((Q.probEvent (E i))⁻¹)]
    rcases (Q.nonneg a).eq_or_lt with hz | hp
    · simp only [← hz, mul_zero, zero_smul]
    · rw [hcons a hp i]
  · simp only [ite_eq_right ha, smul_zero]

private theorem expect_congr_positive (Q : FinDist A) {f g : A → V}
    (h : ∀ a, 0 < Q.pmf a → f a = g a) :
    Q.expect f = Q.expect g := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases (Q.nonneg a).eq_or_lt with hz | hp
  · simp only [← hz, zero_smul]
  · rw [h a hp]

private theorem conditional_positive (Q : FinDist A) (e : Set A)
    [DecidablePred (· ∈ e)] (hpos : 0 < Q.probEvent e) {a : A}
    (h : 0 < (Q.conditionalOn e hpos).pmf a) :
    a ∈ e ∧ 0 < Q.pmf a := by
  have hh : 0 < Q.condProb e a := by
    simpa only [FinDist.pmf_eq_coe, FinDist.conditionalOn_apply] using h
  by_cases ha : a ∈ e
  · refine ⟨ha, ?_⟩
    rw [Q.condProb_eq_of_pos e ha hpos, ← FinDist.pmf_eq_coe] at hh
    by_contra! hzero
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hzero hpos.le)) hh
  · rw [Q.condProb_eq_zero_of_notMem e ha] at hh
    exact (lt_irrefl 0 hh).elim

/-- A fixed response total is identified when each response equals its designated target
on the positive-mass portion of the corresponding event. Values outside those events or
at zero-mass assignments are unrestricted. -/
theorem expect_eventHT_fixed (Q : FinDist A) (E : I → Set A)
    [∀ i, DecidablePred (· ∈ E i)] (observed : A → I → V)
    (Y : PotentialResponse A I V) (target : I → V)
    (hpos : ∀ i, 0 < Q.probEvent (E i))
    (hcons : ∀ a, 0 < Q.pmf a → ∀ i, observed a i = Y a i)
    (hsuff : ∀ i a, a ∈ E i → 0 < Q.pmf a → Y a i = target i) :
    Q.expect (eventHT Q E observed) = ∑ i, target i := by
  rw [expect_eventHT Q E observed Y hpos hcons]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Q.conditionalOn (E i) (hpos i)).expect_const (target i)]
  apply expect_congr_positive
  intro a ha
  obtain ⟨he, hp⟩ := conditional_positive Q (E i) (hpos i) ha
  exact hsuff i a he hp

/-- Common or unit-specific exposure choice is a specialization of the general event identity.
The estimand remains design-conditional without a response sufficiency premise. -/
theorem expect_exposureHT [DecidableEq R] (Q : FinDist A)
    (D : PotentialResponse A I R) (r : I → R)
    (observed : A → I → V) (Y : PotentialResponse A I V)
    (hpos : ∀ i, 0 < Q.probEvent {a | D a i = r i})
    (hcons : ∀ a, 0 < Q.pmf a → ∀ i, observed a i = Y a i) :
    Q.expect (eventHT Q (fun i ↦ {a | D a i = r i}) observed) =
      ∑ i, (Q.conditionalOn {a | D a i = r i} (hpos i)).expect (fun a ↦ Y a i) :=
  expect_eventHT Q (fun i ↦ {a | D a i = r i}) observed Y hpos hcons

/-- When the response depends only on the chosen exposure on assignment support, the
design-conditional total becomes a fixed potential-response total. -/
theorem expect_exposureHT_fixed [DecidableEq R] (Q : FinDist A)
    (D : PotentialResponse A I R) (r : I → R)
    (observed : A → I → V) (Y : PotentialResponse A I V)
    (Yexposure : PotentialResponse R I V)
    (hpos : ∀ i, 0 < Q.probEvent {a | D a i = r i})
    (hcons : ∀ a, 0 < Q.pmf a → ∀ i, observed a i = Y a i)
    (hsuff : ∀ a, 0 < Q.pmf a → ∀ i, Y a i = PotentialResponse.comp Yexposure D a i) :
    Q.expect (eventHT Q (fun i ↦ {a | D a i = r i}) observed) =
      ∑ i, Yexposure (r i) i := by
  apply expect_eventHT_fixed Q (fun i ↦ {a | D a i = r i}) observed Y _ hpos hcons
  intro i a ha hp
  change D a i = r i at ha
  rw [hsuff a hp i, PotentialResponse.comp_apply, ha]

end AssignmentEstimation

end MathEconLib.CausalInference
