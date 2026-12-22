/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ScoreRegret
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Garbling kernels: the general-experiment bridge to score regret

`ScoreRegret` starts from two laws `μ ν` on one alphabet and a regret bound
`c * TV(μ, ν) ^ 2 ≤ Δ`. This file supplies the missing input side: a general finite
experiment and a Blackwell garbling kernel, and derives the total-variation bound
from the kernel itself.

A garbling kernel `K : Y → FinDist Z` pushes a law on fine signals `Y` to a law on
coarse signals `Z` (`garble`). The kernel is applied after the signal is drawn and
does not see the state; that state-independence is exactly what makes the two
contraction theorems true, and `not_isGarblingOf_state_dependent` shows it cannot
be dropped.

## Main statements

* `tv_garble_le` (data processing): `TV(garble K μ, garble K ν) ≤ TV(μ, ν)`.
  Garbling cannot separate two laws; it can only merge them. The constant kernel
  collapses `TV = 1` to `0` (`tv_garble_const`), so the inequality is strict in
  general, and the identity kernel attains equality (`garble_pure`).
* `brierRegret_not_contracts` (falsifier): Brier regret itself does **not**
  contract under garbling — merging coordinates can increase squared mass
  error — so the certificate travels through total variation, not through the
  coarse Brier regret. Log regret does contract (`logRegret_garble_le`, the
  log-sum inequality), under the support condition, which is essential
  (`logRegret_garble_support_necessary`).
* `tv_garble_le_sqrt_of_regret`, `abs_expect_garble_sub_le_sqrt_of_regret`: a
  score-regret certificate on the fine laws transfers through any garbling kernel
  to the coarse laws, composing `tv_garble_le` with the `ScoreRegret` interface.
* `IsGarblingOf Q P`: experiment `Q : Θ → FinDist Z` is a garbling of experiment
  `P : Θ → FinDist Y` when one state-independent kernel pushes every `P θ` to
  `Q θ`. This is one direction of Blackwell's garbling order; the converse
  (value dominance for all decision problems implies a garbling, under a
  full-support prior) is `isGarblingOf_of_forall_decisionValue_le` in
  `MathEconLib.Decision.BlackwellOrder`.
* `tv_joint_le_sqrt_of_regret` (prior-joint recovery): per-state score-regret
  certificates `c * TV(P θ, Q θ) ^ 2 ≤ Δ θ` compose at a prior `π` to
  `TV(joint π P, joint π Q) ≤ √((∑ θ, π θ * Δ θ) / c)` — the regret budget is
  the prior-weighted average, via `tv_joint_eq_sum` (joint TV is the
  prior-weighted average of per-state TVs) and Jensen. Uniform-budget,
  `[0, 1]`-payoff, and garbled-joint corollaries follow; a certificate at a
  single state does not suffice (`tv_joint_single_state_certificate_insufficient`).
* `expect_joint_garbling`: every payoff `f` on state and coarse signal has the
  same expectation under the coarse joint law as its kernel pullback under the
  fine joint law, and the pullback of a `[0, 1]` payoff is a `[0, 1]` payoff
  (`pullback_mem_Icc`). So every coarse decision rule is replicated by a fine
  one: the sufficiency direction of Blackwell dominance, at the level of payoff
  functions.

## Labels

Everything here is classical: Blackwell (1953) garbling, data processing for total
variation, Jensen for the Brier score. No novelty is claimed; the contribution is
the exact Lean interface connecting a general experiment and garbling kernel to
the `ScoreRegret` certificate, closing the residual named in that file.
Log-regret data processing is proved here (`logRegret_garble_le`); its exact
equality case (garbling is sufficient for the pair) is in
`MathEconLib.Probability.FinDist.LogRegretEquality`, mutual-information data
processing and its sufficiency equality case are in
`MathEconLib.Probability.FinDist.MutualInformation`, strong (quantitative) data
processing is in `MathEconLib.Probability.FinDist.StrongDataProcessing`, and the
converse Blackwell direction is in `MathEconLib.Decision.BlackwellOrder`.

## References

* David Blackwell (1953), *Equivalent Comparisons of Experiments*, *Annals of
  Mathematical Statistics* **24**(2), 265–272.
  [DOI](https://doi.org/10.1214/aoms/1177729032).
* Glenn W. Brier (1950), *Verification of Forecasts Expressed in Terms of
  Probability*, *Monthly Weather Review* **78**(1), 1–3.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.GarblingKernel

open MathEconLib.Probability.ScoreRegret

variable {Θ Y Z W : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype W]

/-- Push a law on fine signals through a garbling kernel: draw `y ~ μ`, then draw
the coarse signal from `K y`. The kernel sees the signal, never the state. -/
noncomputable def garble (K : Y → FinDist Z) (μ : FinDist Y) : FinDist Z :=
  FinDist.finMixture μ K

@[simp] theorem garble_apply (K : Y → FinDist Z) (μ : FinDist Y) (z : Z) :
    garble K μ z = ∑ y, μ y * K y z :=
  rfl

/-- Boundary: the identity kernel (point masses) changes nothing, so total
variation contraction below is attained. -/
theorem garble_pure [DecidableEq Y] (μ : FinDist Y) :
    garble FinDist.pure μ = μ :=
  FinDist.finMixture_pure_right μ

/-- Boundary: a constant kernel forgets the signal entirely. -/
theorem garble_const (ν : FinDist Z) (μ : FinDist Y) :
    garble (fun _ => ν) μ = ν := by
  apply FinDist.ext
  intro z
  have hμ1 : ∑ i, μ i = 1 := μ.sum_one
  simp only [FinDist.pmf_eq_coe, garble_apply, ← Finset.sum_mul, hμ1, one_mul]

/-- Garbling twice is garbling once through the composed kernel. -/
theorem garble_garble (K : Y → FinDist Z) (L : Z → FinDist W) (μ : FinDist Y) :
    garble L (garble K μ) = garble (fun y => garble L (K y)) μ :=
  FinDist.finMixture_assoc μ K L

/-- The coarse mass difference is the kernel average of the fine mass differences. -/
theorem garble_sub_apply (K : Y → FinDist Z) (μ ν : FinDist Y) (z : Z) :
    (garble K μ).pmf z - (garble K ν).pmf z
      = ∑ y, (μ.pmf y - ν.pmf y) * (K y).pmf z := by
  simp only [FinDist.pmf_eq_coe, garble_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **Data processing for total variation.** Garbling both laws through the same
state-independent kernel cannot increase their total variation distance. -/
theorem tv_garble_le (K : Y → FinDist Z) (μ ν : FinDist Y) :
    tv (garble K μ) (garble K ν) ≤ tv μ ν := by
  have hsum : (∑ z, |(garble K μ).pmf z - (garble K ν).pmf z|)
      ≤ ∑ y, |μ.pmf y - ν.pmf y| := by
    calc (∑ z, |(garble K μ).pmf z - (garble K ν).pmf z|)
        = ∑ z, |∑ y, (μ.pmf y - ν.pmf y) * (K y).pmf z| := by
          exact Finset.sum_congr rfl fun z _ => by rw [garble_sub_apply]
      _ ≤ ∑ z, ∑ y, |μ.pmf y - ν.pmf y| * (K y).pmf z := by
          refine Finset.sum_le_sum fun z _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun y _ => by
            rw [abs_mul, abs_of_nonneg ((K y).nonneg z)]
      _ = ∑ y, |μ.pmf y - ν.pmf y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (K y).sum_one, mul_one]
  simp only [FinDist.pmf_eq_coe] at hsum
  unfold tv
  linarith

/-- **Falsifier: Brier regret does not contract under garbling.** Merging
coordinates can increase the squared mass error: with `μ = (1/2, 1/2, 0)`,
`ν = (0, 0, 1)` on `Fin 3` and the kernel merging the first two signals,
`brierRegret μ ν = 3 / 2` but the garbled pair `(1, 0)`, `(0, 1)` has
`brierRegret = 2`. So the regret certificate must be carried on the fine laws
and transferred through total variation (`tv_garble_le_sqrt_of_regret`), not
through the Brier regret of the coarse laws. Log regret does contract, by the
log-sum inequality (`logRegret_garble_le`). -/
theorem brierRegret_not_contracts :
    ∃ (K : Fin 3 → FinDist Bool) (μ ν : FinDist (Fin 3)),
      brierRegret μ ν < brierRegret (garble K μ) (garble K ν) := by
  classical
  let μ : FinDist (Fin 3) :=
    ⟨![1 / 2, 1 / 2, 0], by
      constructor
      · intro i
        fin_cases i <;> simp
      · simp [Fin.sum_univ_three]
        norm_num⟩
  let ν : FinDist (Fin 3) := FinDist.pure 2
  let K : Fin 3 → FinDist Bool := fun i => FinDist.pure (i ≠ 2)
  refine ⟨K, μ, ν, ?_⟩
  have hμ : ∀ i, μ i = ![1 / 2, 1 / 2, 0] i := fun i => rfl
  have hgarbleμ : garble K μ = FinDist.pure true := by
    apply FinDist.ext
    intro b
    cases b <;>
      simp only [FinDist.pmf_eq_coe, garble_apply, K, Fin.sum_univ_three, hμ] <;>
      norm_num
  have hgarbleν : garble K ν = FinDist.pure false := by
    apply FinDist.ext
    intro b
    cases b <;>
      simp only [FinDist.pmf_eq_coe, garble_apply, K, ν, Fin.sum_univ_three] <;>
      norm_num
  rw [hgarbleμ, hgarbleν]
  have h1 : brierRegret μ ν = 3 / 2 := by
    simp only [brierRegret, Fin.sum_univ_three, hμ, ν]
    norm_num [FinDist.pure_pmf]
  have h2 : brierRegret (FinDist.pure true) (FinDist.pure false) = 2 := by
    simp [brierRegret]
    norm_num
  rw [h1, h2]
  norm_num

/-- A score-regret certificate on the fine laws transfers through any garbling
kernel: the coarse laws are within `√(Δ / c)`. -/
theorem tv_garble_le_sqrt_of_regret {c Δ : ℝ} (hc : 0 < c)
    (K : Y → FinDist Z) (μ ν : FinDist Y)
    (h : c * (tv μ ν) ^ 2 ≤ Δ) :
    tv (garble K μ) (garble K ν) ≤ Real.sqrt (Δ / c) :=
  (tv_garble_le K μ ν).trans (tv_le_sqrt_of_regret hc h)

/-- Every `[0, 1]` payoff on coarse signals loses at most `√(Δ / c)` when the
fine laws carry a score-regret certificate `c * TV ^ 2 ≤ Δ`. -/
theorem abs_expect_garble_sub_le_sqrt_of_regret {c Δ : ℝ} (hc : 0 < c)
    (K : Y → FinDist Z) (μ ν : FinDist Y)
    (h : c * (tv μ ν) ^ 2 ≤ Δ)
    (u : Z → ℝ) (hu₀ : ∀ z, 0 ≤ u z) (hu₁ : ∀ z, u z ≤ 1) :
    |(∑ z, (garble K μ).pmf z * u z) - ∑ z, (garble K ν).pmf z * u z|
      ≤ Real.sqrt (Δ / c) :=
  (abs_expect_sub_le_tv _ _ u hu₀ hu₁).trans
    (tv_garble_le_sqrt_of_regret hc K μ ν h)

/-- Falsifier/boundary: contraction is strict in general. Opposite point masses
have `TV = 1`, and a constant kernel collapses them to `TV = 0`. -/
theorem tv_garble_const_collapse :
    tv (FinDist.pure true) (FinDist.pure false) = 1
      ∧ ∀ ν : FinDist Bool,
        tv (garble (fun _ => ν) (FinDist.pure true))
          (garble (fun _ => ν) (FinDist.pure false)) = 0 := by
  refine ⟨logRegret_pure_true_pure_false.2, fun ν => ?_⟩
  rw [garble_const, garble_const, tv_self]

section Experiment

/-- Experiment `Q` is a **garbling** of experiment `P` (Blackwell's order, one
direction) when a single state-independent kernel pushes every fine signal law
`P θ` to the coarse signal law `Q θ`. -/
def IsGarblingOf (Q : Θ → FinDist Z) (P : Θ → FinDist Y) : Prop :=
  ∃ K : Y → FinDist Z, ∀ θ, Q θ = garble K (P θ)

omit [Fintype Θ] in
/-- Every experiment is a garbling of itself, via the identity kernel. -/
theorem isGarblingOf_refl (P : Θ → FinDist Y) :
    IsGarblingOf P P := by
  classical
  exact ⟨FinDist.pure, fun θ => (garble_pure (P θ)).symm⟩

omit [Fintype Θ] in
/-- Garbling is transitive: compose the kernels. -/
theorem IsGarblingOf.trans {P : Θ → FinDist Y} {Q : Θ → FinDist Z}
    {R : Θ → FinDist W} (hQ : IsGarblingOf Q P) (hR : IsGarblingOf R Q) :
    IsGarblingOf R P := by
  obtain ⟨K, hK⟩ := hQ
  obtain ⟨L, hL⟩ := hR
  exact ⟨fun y => garble L (K y), fun θ => by
    rw [hL θ, hK θ, garble_garble]⟩

omit [Fintype Θ] in
/-- Boundary: an uninformative experiment (same signal law in every state) is a
garbling of every experiment, via a constant kernel. -/
theorem isGarblingOf_const (ν : FinDist Z) (P : Θ → FinDist Y) :
    IsGarblingOf (fun _ => ν) P :=
  ⟨fun _ => ν, fun θ => (garble_const ν (P θ)).symm⟩

/-- **State-independence is essential.** A perfectly informative binary
experiment is not a garbling of an uninformative one: any kernel applied to the
same fine law in both states produces the same coarse law in both states, so it
cannot manufacture state information. A state-dependent "kernel" would break
every contraction theorem in this file. -/
theorem not_isGarblingOf_state_dependent :
    ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
        (fun _ : Bool => FinDist.pure ()) := by
  rintro ⟨K, hK⟩
  have h : FinDist.pure true = FinDist.pure false :=
    (hK true).trans (hK false).symm
  have h1 := congrFun (congrArg FinDist.pmf h) true
  simp only [FinDist.pure_pmf] at h1
  norm_num at h1

/-- The joint law of state and signal under prior `π` and experiment `P`. -/
noncomputable def joint (π : FinDist Θ) (P : Θ → FinDist Y) : FinDist (Θ × Y) :=
  ⟨fun x => π.pmf x.1 * (P x.1).pmf x.2,
    fun x => mul_nonneg (π.nonneg x.1) ((P x.1).nonneg x.2), by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, fun θ => (P θ).sum_one, mul_one, π.sum_one]⟩

@[simp] theorem joint_apply (π : FinDist Θ) (P : Θ → FinDist Y) (x : Θ × Y) :
    joint π P x = π x.1 * P x.1 x.2 :=
  rfl

/-- **Blackwell sufficiency at payoff level.** If `Q` is the garbling of `P`
through `K`, every payoff `f` on state and coarse signal has the same
expectation under the coarse joint law as its kernel pullback
`(θ, y) ↦ ∑ z, K y z * f (θ, z)` under the fine joint law. Every coarse
decision rule is replicated by a fine one. -/
theorem expect_joint_garbling (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) (f : Θ × Z → ℝ) :
    (∑ x, (joint π (fun θ => garble K (P θ))).pmf x * f x)
      = ∑ x, (joint π P).pmf x * ∑ z, (K x.2).pmf z * f (x.1, z) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [FinDist.pmf_eq_coe, joint_apply, garble_apply]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => by ring

omit [Fintype Θ] [Fintype Y] in
/-- The kernel pullback of a `[0, 1]` payoff is a `[0, 1]` payoff, so the
replication in `expect_joint_garbling` stays inside the same payoff class the
score-regret interface prices. -/
theorem pullback_mem_Icc (K : Y → FinDist Z) (f : Θ × Z → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (x : Θ × Y) :
    0 ≤ ∑ z, (K x.2).pmf z * f (x.1, z)
      ∧ ∑ z, (K x.2).pmf z * f (x.1, z) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun z _ =>
      mul_nonneg ((K x.2).nonneg z) (hf₀ (x.1, z))
  · calc ∑ z, (K x.2).pmf z * f (x.1, z)
        ≤ ∑ z, (K x.2).pmf z * 1 :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hf₁ (x.1, z)) ((K x.2).nonneg z)
      _ = 1 := by simp only [mul_one, (K x.2).sum_one]

/-- Total variation between the joint laws of two experiments at the same prior
contracts when both are garbled through the same kernel: the per-state signal
laws are the only input, the prior is untouched. -/
theorem tv_joint_garbling_le (π : FinDist Θ) (P Q : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    tv (joint π (fun θ => garble K (P θ))) (joint π (fun θ => garble K (Q θ)))
      ≤ tv (joint π P) (joint π Q) := by
  have hsum : (∑ x : Θ × Z,
        |(joint π (fun θ => garble K (P θ))).pmf x
          - (joint π (fun θ => garble K (Q θ))).pmf x|)
      ≤ ∑ x : Θ × Y, |(joint π P).pmf x - (joint π Q).pmf x| := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun θ _ => ?_
    have hθ : ∀ z : Z,
        |(joint π (fun θ => garble K (P θ))).pmf (θ, z)
          - (joint π (fun θ => garble K (Q θ))).pmf (θ, z)|
        = π.pmf θ * |(garble K (P θ)).pmf z - (garble K (Q θ)).pmf z| := by
      intro z
      simp only [FinDist.pmf_eq_coe, joint_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ π θ from π.nonneg θ)]
    have hθ' : ∀ y : Y,
        |(joint π P).pmf (θ, y) - (joint π Q).pmf (θ, y)|
        = π.pmf θ * |(P θ).pmf y - (Q θ).pmf y| := by
      intro y
      simp only [FinDist.pmf_eq_coe, joint_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ π θ from π.nonneg θ)]
    rw [Finset.sum_congr rfl (fun z _ => hθ z), ← Finset.mul_sum,
      Finset.sum_congr rfl (fun y _ => hθ' y), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (π.nonneg θ)
    have h := tv_garble_le K (P θ) (Q θ)
    unfold tv at h
    simp only [← FinDist.pmf_eq_coe] at h
    linarith
  simp only [FinDist.pmf_eq_coe] at hsum
  unfold tv
  linarith

/-- Joint total variation at a prior is exactly the prior-weighted average of
the per-state total variations: the prior is common to both experiments, so it
factors out of every coordinate difference. -/
theorem tv_joint_eq_sum (π : FinDist Θ) (P Q : Θ → FinDist Y) :
    tv (joint π P) (joint π Q) = ∑ θ, π θ * tv (P θ) (Q θ) := by
  unfold tv
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hθ : (∑ y, |(joint π P) (θ, y) - (joint π Q) (θ, y)|)
      = π θ * ∑ y, |(P θ) y - (Q θ) y| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [joint_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ π θ from π.nonneg θ)]
  rw [hθ]
  ring

/-- **Prior-joint score-regret recovery.** Per-state certificates
`c * TV(P θ, Q θ) ^ 2 ≤ Δ θ` at a positive constant `c` compose at any prior
`π` to a joint-law bound with the prior-weighted regret budget:
`TV(joint π P, joint π Q) ≤ √((∑ θ, π θ * Δ θ) / c)`. The budget is the
prior average of the per-state budgets, not their maximum: joint TV is the
prior average of per-state TVs (`tv_joint_eq_sum`), and Jensen
(Cauchy–Schwarz) bounds the square of that average by the average of squares.
States outside the prior's support cost nothing; a certificate at one state
alone does not suffice (`tv_joint_single_state_certificate_insufficient`). -/
theorem tv_joint_le_sqrt_of_regret {c : ℝ} (hc : 0 < c) (π : FinDist Θ)
    (P Q : Θ → FinDist Y) (Δ : Θ → ℝ)
    (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ θ) :
    tv (joint π P) (joint π Q) ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c) := by
  refine tv_le_sqrt_of_regret hc ?_
  rw [tv_joint_eq_sum]
  have hJ : (∑ θ, π θ * tv (P θ) (Q θ)) ^ 2
      ≤ ∑ θ, π θ * (tv (P θ) (Q θ)) ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun θ => π θ * tv (P θ) (Q θ)) (f := fun θ => π θ)
      (g := fun θ => π θ * (tv (P θ) (Q θ)) ^ 2)
      (fun θ _ => π.nonneg θ)
      (fun θ _ => mul_nonneg (π.nonneg θ) (sq_nonneg _))
      (fun θ _ => le_of_eq (by ring))
    have hπ1 : (∑ θ, π θ) = 1 := π.sum_one
    rwa [hπ1, one_mul] at hcs
  calc c * (∑ θ, π θ * tv (P θ) (Q θ)) ^ 2
      ≤ c * ∑ θ, π θ * (tv (P θ) (Q θ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hJ hc.le
    _ = ∑ θ, π θ * (c * (tv (P θ) (Q θ)) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ => by ring
    _ ≤ ∑ θ, π θ * Δ θ :=
        Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left (h θ) (π.nonneg θ)

/-- Uniform-budget form: one regret bound `Δ` valid at every state gives
`TV(joint π P, joint π Q) ≤ √(Δ / c)` at every prior. The weighted form
`tv_joint_le_sqrt_of_regret` is sharper when the budgets vary by state. -/
theorem tv_joint_le_sqrt_of_regret_uniform {c Δ : ℝ} (hc : 0 < c)
    (π : FinDist Θ) (P Q : Θ → FinDist Y)
    (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ) :
    tv (joint π P) (joint π Q) ≤ Real.sqrt (Δ / c) := by
  refine (tv_joint_le_sqrt_of_regret hc π P Q (fun _ => Δ) h).trans
    (le_of_eq ?_)
  have hsum : (∑ θ, π θ * Δ) = Δ := by
    have hπ1 : (∑ θ, π θ) = 1 := π.sum_one
    rw [← Finset.sum_mul, hπ1, one_mul]
  rw [hsum]

/-- Every `[0, 1]` payoff on state and signal loses at most the prior-joint
recovery bound `√((∑ θ, π θ * Δ θ) / c)` under per-state score-regret
certificates: garbling loss at the prior certifies recovery for every bounded
payoff problem, not only signal-only ones. -/
theorem abs_expect_joint_sub_le_sqrt_of_regret {c : ℝ} (hc : 0 < c)
    (π : FinDist Θ) (P Q : Θ → FinDist Y) (Δ : Θ → ℝ)
    (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ θ)
    (f : Θ × Y → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    |(∑ x, (joint π P) x * f x) - ∑ x, (joint π Q) x * f x|
      ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c) :=
  (abs_expect_sub_le_tv _ _ f hf₀ hf₁).trans
    (tv_joint_le_sqrt_of_regret hc π P Q Δ h)

/-- **Composition with Blackwell garbling.** The prior-joint recovery bound
survives garbling both experiments through one state-independent kernel:
score-regret recovery and the Blackwell order compose, with the same
prior-weighted budget. -/
theorem tv_joint_garbling_le_sqrt_of_regret {c : ℝ} (hc : 0 < c)
    (π : FinDist Θ) (P Q : Θ → FinDist Y) (K : Y → FinDist Z) (Δ : Θ → ℝ)
    (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ Δ θ) :
    tv (joint π (fun θ => garble K (P θ)))
        (joint π (fun θ => garble K (Q θ)))
      ≤ Real.sqrt ((∑ θ, π θ * Δ θ) / c) :=
  (tv_joint_garbling_le π P Q K).trans
    (tv_joint_le_sqrt_of_regret hc π P Q Δ h)

/-- Boundary: zero per-state regret at a positive constant forces exact
joint recovery at every prior. -/
theorem tv_joint_eq_zero_of_regret_le_zero {c : ℝ} (hc : 0 < c)
    (π : FinDist Θ) (P Q : Θ → FinDist Y)
    (h : ∀ θ, c * (tv (P θ) (Q θ)) ^ 2 ≤ 0) :
    tv (joint π P) (joint π Q) = 0 := by
  have hle := tv_joint_le_sqrt_of_regret hc π P Q (fun _ => 0) h
  simp only [mul_zero, Finset.sum_const_zero, zero_div, Real.sqrt_zero] at hle
  exact le_antisymm hle (tv_nonneg _ _)

/-- **Falsifier: a single-state certificate does not suffice.** The experiments
agree exactly at state `true` (zero regret there at every constant), yet at the
prior concentrated on `false`, where they are opposite point masses, the joint
laws have `TV = 1`. The prior-weighted budget in
`tv_joint_le_sqrt_of_regret` is therefore essential: every state in the
prior's support must carry a certificate. -/
theorem tv_joint_single_state_certificate_insufficient :
    ∃ (π : FinDist Bool) (P Q : Bool → FinDist Bool),
      (∀ c : ℝ, c * (tv (P true) (Q true)) ^ 2 ≤ 0)
        ∧ tv (joint π P) (joint π Q) = 1 := by
  refine ⟨FinDist.pure false, fun θ => FinDist.pure θ,
    fun _ => FinDist.pure true, ?_, ?_⟩
  · intro c
    simp [tv_self]
  · rw [tv_joint_eq_sum, Fintype.sum_bool]
    have htv : tv (FinDist.pure false) (FinDist.pure true) = 1 := by
      unfold tv
      rw [Fintype.sum_bool]
      norm_num
    simp [htv]

end Experiment

section LogRegretDPI

/-- **Log-sum inequality, finite form.** For nonnegative `a b` with the support
condition `b i = 0 → a i = 0`,
`(∑ i, a i) * log ((∑ i, a i) / (∑ i, b i)) ≤ ∑ i, a i * log (a i / b i)`.
Proof: `log x ≥ 1 - x⁻¹` at `x = (a i / b i) / (A / B)` gives the per-term bound
`a i * log (A / B) ≤ a i * log (a i / b i) - a i + A * b i / B`, and the
correction terms sum to zero. Equality holds iff `a` is proportional to `b`
(`logSum_eq_iff` in `MathEconLib.Probability.FinDist.LogRegretEquality`). -/
theorem logSum_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsupp : ∀ i, b i = 0 → a i = 0) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i))
      ≤ ∑ i, a i * Real.log (a i / b i) := by
  set A := ∑ i, a i with hA
  set B := ∑ i, b i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hai : ∀ i, a i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (fun i _ => ha i)).mp hAeq.symm
      exact fun i => h i (Finset.mem_univ i)
    simp [hai, ← hAeq]
  · have hBpos : 0 < B := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => hb i : (0 : ℝ) ≤ B)
        with hBeq | hBpos
      · exfalso
        have hbi : ∀ i, b i = 0 := by
          have h := (Finset.sum_eq_zero_iff_of_nonneg
            (s := Finset.univ) (fun i _ => hb i)).mp hBeq.symm
          exact fun i => h i (Finset.mem_univ i)
        have : A = 0 :=
          Finset.sum_eq_zero fun i _ => hsupp i (hbi i)
        linarith
      · exact hBpos
    have hterm : ∀ i, a i * Real.log (A / B)
        ≤ a i * Real.log (a i / b i) - a i + A * b i / B := by
      intro i
      rcases eq_or_lt_of_le (ha i) with hai | haipos
      · rw [← hai]
        simp [div_nonneg (mul_nonneg hA0 (hb i)) hBpos.le]
      · have hbipos : 0 < b i := by
          rcases eq_or_lt_of_le (hb i) with hbi | hbipos
          · rw [hsupp i hbi.symm] at haipos
            exact absurd haipos (lt_irrefl 0)
          · exact hbipos
        have hx : (0 : ℝ) < (a i / b i) / (A / B) :=
          div_pos (div_pos haipos hbipos) (div_pos hApos hBpos)
        have hlog := Real.one_sub_inv_le_log_of_pos hx
        rw [Real.log_div (div_ne_zero haipos.ne' hbipos.ne')
          (div_ne_zero hApos.ne' hBpos.ne')] at hlog
        have hinv : a i * ((a i / b i) / (A / B))⁻¹ = A * b i / B := by
          field_simp
        have hmul := mul_le_mul_of_nonneg_left hlog haipos.le
        rw [mul_sub, mul_one, hinv, mul_sub] at hmul
        linarith
    calc A * Real.log (A / B)
        = ∑ i, a i * Real.log (A / B) := by
          rw [← Finset.sum_mul]
      _ ≤ ∑ i, (a i * Real.log (a i / b i) - a i + A * b i / B) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i, a i * Real.log (a i / b i) := by
          have hcorr : ∑ i, A * b i / B = A := by
            rw [← Finset.sum_div, ← Finset.mul_sum, ← hB]
            field_simp
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hA, hcorr]
          ring

/-- Garbling preserves the support condition: if `ν` vanishes wherever `μ`
does not, the same holds after any kernel. -/
theorem garble_support (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) (z : Z) :
    garble K ν z = 0 → garble K μ z = 0 := by
  intro hz
  rw [garble_apply] at hz ⊢
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (show (0 : ℝ) ≤ ν y from ν.nonneg y)
      (show (0 : ℝ) ≤ K y z from (K y).nonneg z))] at hz
  refine Finset.sum_eq_zero fun y _ => ?_
  have hy := hz y (Finset.mem_univ y)
  rcases mul_eq_zero.mp hy with hν | hK
  · rw [hsupp y hν, zero_mul]
  · rw [hK, mul_zero]

/-- **Data processing for log regret.** Garbling both laws through the same
state-independent kernel cannot increase log regret (the finite KL
divergence), under the support condition. This is the classical log-sum
inequality applied at each coarse signal; contrast
`brierRegret_not_contracts`, where merging coordinates can increase Brier
regret. The support hypothesis is essential for this definition
(`logRegret_garble_support_necessary`): without it the `log 0 = 0` convention
undercharges mass where `ν` vanishes, and garbling can expose the debt. -/
theorem logRegret_garble_le (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) ≤ logRegret μ ν := by
  have hterm : ∀ y z, (μ y * K y z) * Real.log ((μ y * K y z) / (ν y * K y z))
      = K y z * (μ y * Real.log (μ y / ν y)) := by
    intro y z
    by_cases hK : K y z = 0
    · simp [hK]
    · by_cases hμ : μ y = 0
      · simp [hμ]
      · have hν : ν y ≠ 0 := fun h => hμ (hsupp y h)
        rw [mul_div_mul_right _ _ hK]
        ring
  calc logRegret (garble K μ) (garble K ν)
      = ∑ z, (∑ y, μ y * K y z)
          * Real.log ((∑ y, μ y * K y z) / (∑ y, ν y * K y z)) := rfl
    _ ≤ ∑ z, ∑ y, (μ y * K y z)
          * Real.log ((μ y * K y z) / (ν y * K y z)) := by
        refine Finset.sum_le_sum fun z _ => logSum_le _ _
          (fun y => mul_nonneg (show (0 : ℝ) ≤ μ y from μ.nonneg y)
            (show (0 : ℝ) ≤ K y z from (K y).nonneg z))
          (fun y => mul_nonneg (show (0 : ℝ) ≤ ν y from ν.nonneg y)
            (show (0 : ℝ) ≤ K y z from (K y).nonneg z))
          (fun y hy => by
            rcases mul_eq_zero.mp hy with hν | hK
            · rw [hsupp y hν, zero_mul]
            · rw [hK, mul_zero])
    _ = ∑ y, ∑ z, K y z * (μ y * Real.log (μ y / ν y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => hterm y z
    _ = logRegret μ ν := by
        unfold logRegret
        refine Finset.sum_congr rfl fun y _ => ?_
        have hK1 : (∑ z, K y z) = 1 := (K y).sum_one
        rw [← Finset.sum_mul, hK1, one_mul]

/-- The log-regret budget itself transfers through garbling: a fine-law budget
`logRegret μ ν ≤ Δ` certifies the same budget for the coarse laws. For Brier
regret this is false (`brierRegret_not_contracts`); only the TV consequence
transfers there. -/
theorem logRegret_garble_le_of_le {Δ : ℝ} (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) (hΔ : logRegret μ ν ≤ Δ) :
    logRegret (garble K μ) (garble K ν) ≤ Δ :=
  (logRegret_garble_le K μ ν hsupp).trans hΔ

/-- Dimension-free recovery after garbling, certified on the coarse laws:
fine log regret at most `Δ` bounds coarse total variation by `√(Δ / 2)`, via
data processing for log regret (`logRegret_garble_le`) and Pinsker on the
garbled pair. The same bound follows from `tv_garble_le` and Pinsker on the
fine pair; this route additionally certifies the coarse log-regret budget
itself (`logRegret_garble_le_of_le`). -/
theorem tv_garble_le_sqrt_of_logRegret {Δ : ℝ} (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) (hΔ : logRegret μ ν ≤ Δ) :
    tv (garble K μ) (garble K ν) ≤ Real.sqrt (Δ / 2) :=
  tv_le_sqrt_logRegret_div_two _ _ (garble_support K μ ν hsupp)
    (logRegret_garble_le_of_le K μ ν hsupp hΔ)

/-- Boundary: a constant kernel collapses log regret to zero — both coarse
laws equal the kernel's law. Under support the fine log regret is nonnegative
(`logRegret_nonneg_of_support`), so this is the extreme of contraction,
matching `tv_garble_const_collapse`. -/
theorem logRegret_garble_const (ν₀ : FinDist Z) (μ ν : FinDist Y) :
    logRegret (garble (fun _ => ν₀) μ) (garble (fun _ => ν₀) ν) = 0 := by
  rw [garble_const, garble_const, logRegret_self]

/-- Boundary: the identity kernel attains equality in data processing for log
regret, so the contraction constant `1` is sharp. -/
theorem logRegret_garble_pure [DecidableEq Y] (μ ν : FinDist Y) :
    logRegret (garble FinDist.pure μ) (garble FinDist.pure ν)
      = logRegret μ ν := by
  rw [garble_pure, garble_pure]

/-- **Falsifier: the support hypothesis in `logRegret_garble_le` cannot be
dropped.** With `μ` uniform on `Bool`, `ν = pure true`, the `log 0 = 0`
convention charges nothing for the mass `μ` puts on `false`, so
`logRegret μ ν = (1 / 2) * log (1 / 2) < 0`. A constant kernel merges both
laws to the same point mass, whose log regret is `0`: garbling strictly
increases log regret. The support condition is exactly what makes
`logRegret` the KL divergence rather than an undercharge. -/
theorem logRegret_garble_support_necessary :
    ∃ (K : Bool → FinDist Bool) (μ ν : FinDist Bool),
      (¬ ∀ y, ν y = 0 → μ y = 0)
        ∧ logRegret μ ν < logRegret (garble K μ) (garble K ν) := by
  let μ : FinDist Bool :=
    ⟨fun _ => 1 / 2, by
      constructor
      · intro b
        norm_num
      · rw [Fintype.sum_bool]
        norm_num⟩
  refine ⟨fun _ => FinDist.pure true, μ, FinDist.pure true, ?_, ?_⟩
  · intro hsupp
    have h := hsupp false (by simp)
    have hμf : μ false = 1 / 2 := rfl
    rw [hμf] at h
    norm_num at h
  · rw [logRegret_garble_const]
    have hμ : ∀ b, μ b = 1 / 2 := fun _ => rfl
    have hval : logRegret μ (FinDist.pure true) = (1 / 2) * Real.log (1 / 2) := by
      unfold logRegret
      rw [Fintype.sum_bool]
      simp [hμ]
    rw [hval]
    have hlog : Real.log (1 / 2 : ℝ) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith

end LogRegretDPI

end MathEconLib.Probability.GarblingKernel
