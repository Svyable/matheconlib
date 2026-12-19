/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.LogRegretEquality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutual information of an experiment and its data processing

An experiment `P : Θ → FinDist Y` at a prior `π : FinDist Θ` induces the joint
law `joint π P` of state and signal and the signal marginal
`signalMarginal π P = ∑ θ, π θ • P θ`. Its **mutual information** is the log
regret (finite KL divergence) of the joint law against the product of its
marginals. This file proves that garbling the signal cannot raise mutual
information, and characterizes exactly when nothing is lost.

## Main statements

* `logRegret_joint_eq_sum` (chain rule, **no hypotheses**): at a common prior,
  `logRegret (joint π P) (joint π Q) = ∑ θ, π θ * logRegret (P θ) (Q θ)`, the
  log-score analogue of `tv_joint_eq_sum`.
* `mutualInfo_eq_sum`: mutual information is the prior average of the log regret
  of each state's signal law against the signal marginal.
* `mutualInfo_nonneg`, `mutualInfo_garble_le` (data processing, **no
  hypotheses**): garbling the signal through any state-independent kernel cannot
  raise mutual information, at any prior. `IsGarblingOf.mutualInfo_le` is the
  same statement in Blackwell's order.
* `mutualInfo_garble_eq_iff` (exact equality case, **no hypotheses**): garbling
  preserves mutual information iff `PosteriorPreserved π P K`: for every state
  `θ`, fine signal `y`, and coarse signal `z` that `y` can reach, the joint
  masses satisfy `π θ * P θ y * m_K z = π θ * garble K (P θ) z * m y`,
  where `m := signalMarginal π P` and `m_K := garble K m`. Wherever both
  marginal masses are positive, this says that the fine and coarse posteriors
  agree on overlapping signals. `mutualInfo_garble_lt_iff` is the strict form.
* `mutualInfo_garble_eq_iff_isGarblingOf` (Blackwell form): at a full-support
  prior, garbling preserves mutual information iff the fine experiment is in
  turn a garbling of the coarse one (the two are Blackwell-equivalent). The
  reverse kernel is the Bayes reverse channel, with
  `R z y = m y * K y z / m_K z` when `m_K z > 0` and `R z = m` otherwise.
  It recovers each charged state's signal law, not the realized fine signal.
  A full-support prior charges every state. The "if" direction needs no prior
  assumption.
* `mutualInfo_garble_eq_iff_prior_free`: consequently, whether a garbling loses
  information is the same at every full-support prior.

## Sharpness

* The equality case `mutualInfo_garble_eq_iff` carries no support or prior
  hypothesis: the prior factor `π θ` inside `PosteriorPreserved` switches off
  states outside the prior's support, and the support of each `P θ` inside the
  signal marginal is automatic for states the prior charges
  (`signalMarginal_support`).
* The full-support hypothesis in the Blackwell form cannot be dropped:
  `mutualInfo_garble_eq_iff_isGarblingOf_support_necessary` takes a degenerate
  prior at which the fully informative binary experiment and its constant
  garbling both carry zero information, yet the fine experiment is not a
  garbling of the coarse one (`not_isGarblingOf_state_dependent`).
* Boundaries: `mutualInfo_const` (an uninformative experiment carries zero
  information at every prior) and `mutualInfo_pure_prior` (no experiment carries
  information at a degenerate prior).

## Labels

Classical. Data processing for mutual information and its equality case iff
sufficiency are Kullback–Leibler (1951) and Cover–Thomas (2006, Sections 2.8–2.9)
in this finite setting; the Blackwell-equivalence reading is Blackwell (1953). No
novelty is claimed; the contribution is the exact finite Lean statement on the
`GarblingKernel` interface, including a counterexample to dropping full support
from the Blackwell equivalence.

## References

* Solomon Kullback, Richard A. Leibler (1951), *On Information and
  Sufficiency*, *Annals of Mathematical Statistics* **22**(1), 79–86.
  [DOI](https://doi.org/10.1214/aoms/1177729694).
* Thomas M. Cover, Joy A. Thomas (2006), *Elements of Information Theory*,
  2nd ed., Wiley, Theorem 2.8.1 (data processing) and Section 2.9 (sufficient
  statistics).
* David Blackwell (1953), *Equivalent Comparisons of Experiments*, *Annals of
  Mathematical Statistics* **24**(2), 265–272.
  [DOI](https://doi.org/10.1214/aoms/1177729032).
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.GarblingKernel

open MathEconLib.Probability.ScoreRegret

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

section ChainRule

/-- **Chain rule for log regret at a common prior.** The joint log regret of two
experiments at the same prior is the prior average of the per-state log regrets.
No support hypothesis: a state outside the prior's support contributes `0` on
both sides, and the prior factor cancels inside every logarithm it charges. -/
theorem logRegret_joint_eq_sum (π : FinDist Θ) (P Q : Θ → FinDist Y) :
    logRegret (joint π P) (joint π Q) = ∑ θ, π θ * logRegret (P θ) (Q θ) := by
  unfold logRegret
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [joint_apply]
  by_cases hπ : π θ = 0
  · simp [hπ]
  · rw [mul_div_mul_left _ _ hπ]
    ring

end ChainRule

section MutualInformation

/-- The signal marginal of experiment `P` at prior `π`: the prior mixture of the
state-wise signal laws, `y ↦ ∑ θ, π θ * P θ y`. -/
noncomputable def signalMarginal (π : FinDist Θ) (P : Θ → FinDist Y) : FinDist Y :=
  garble P π

@[simp] theorem signalMarginal_apply (π : FinDist Θ) (P : Θ → FinDist Y) (y : Y) :
    signalMarginal π P y = ∑ θ, π θ * P θ y :=
  rfl

/-- The signal marginal of a garbled experiment is the garbled signal marginal. -/
theorem signalMarginal_garble (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    signalMarginal π (fun θ => garble K (P θ)) = garble K (signalMarginal π P) :=
  (garble_garble P K π).symm

/-- Every state the prior charges has its signal law supported inside the signal
marginal. -/
theorem signalMarginal_support {π : FinDist Θ} {P : Θ → FinDist Y} {θ : Θ}
    (hπ : π θ ≠ 0) (y : Y) (hy : signalMarginal π P y = 0) : P θ y = 0 := by
  rw [signalMarginal_apply] at hy
  have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun θ' _ => mul_nonneg (show (0 : ℝ) ≤ π θ' from π.nonneg θ')
      (show (0 : ℝ) ≤ P θ' y from (P θ').nonneg y))).mp hy θ (Finset.mem_univ θ)
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hπ
  · exact h

/-- **Mutual information** of experiment `P` at prior `π`: the log regret (finite
KL divergence) of the joint law of state and signal against the product of its
marginals, `joint π (fun _ => signalMarginal π P)`. -/
noncomputable def mutualInfo (π : FinDist Θ) (P : Θ → FinDist Y) : ℝ :=
  logRegret (joint π P) (joint π (fun _ => signalMarginal π P))

/-- Mutual information is the prior average of each state's log regret against
the signal marginal. -/
theorem mutualInfo_eq_sum (π : FinDist Θ) (P : Θ → FinDist Y) :
    mutualInfo π P = ∑ θ, π θ * logRegret (P θ) (signalMarginal π P) :=
  logRegret_joint_eq_sum π P _

/-- Mutual information is nonnegative, with no hypotheses: the support condition
for each charged state is automatic (`signalMarginal_support`). -/
theorem mutualInfo_nonneg (π : FinDist Θ) (P : Θ → FinDist Y) :
    0 ≤ mutualInfo π P := by
  rw [mutualInfo_eq_sum]
  refine Finset.sum_nonneg fun θ _ => ?_
  by_cases hπ : π θ = 0
  · simp [hπ]
  · exact mul_nonneg (π.nonneg θ)
      (logRegret_nonneg_of_support _ _ (signalMarginal_support hπ))

/-- **Data processing for mutual information.** Garbling the signal through any
state-independent kernel cannot raise mutual information, at any prior. No
hypotheses. -/
theorem mutualInfo_garble_le (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) ≤ mutualInfo π P := by
  rw [mutualInfo_eq_sum, mutualInfo_eq_sum, signalMarginal_garble]
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hπ : π θ = 0
  · simp [hπ]
  · exact mul_le_mul_of_nonneg_left
      (logRegret_garble_le K _ _ (signalMarginal_support hπ)) (π.nonneg θ)

/-- Data processing in Blackwell's order: a garbling carries no more mutual
information than the experiment it garbles, at every prior. -/
theorem IsGarblingOf.mutualInfo_le {Q : Θ → FinDist Z} {P : Θ → FinDist Y}
    (h : IsGarblingOf Q P) (π : FinDist Θ) :
    mutualInfo π Q ≤ mutualInfo π P := by
  obtain ⟨K, hK⟩ := h
  have hQ : Q = fun θ => garble K (P θ) := funext hK
  rw [hQ]
  exact mutualInfo_garble_le π P K

/-- Boundary: an uninformative experiment carries zero mutual information at
every prior. -/
theorem mutualInfo_const (π : FinDist Θ) (ν : FinDist Y) :
    mutualInfo π (fun _ => ν) = 0 := by
  have hm : signalMarginal π (fun _ => ν) = ν := garble_const ν π
  rw [mutualInfo_eq_sum, hm]
  simp [logRegret_self]

/-- Boundary: at a degenerate prior no experiment carries mutual information. -/
theorem mutualInfo_pure_prior [DecidableEq Θ] (θ₀ : Θ) (P : Θ → FinDist Y) :
    mutualInfo (FinDist.pure θ₀) P = 0 := by
  have hm : signalMarginal (FinDist.pure θ₀) P = P θ₀ :=
    FinDist.finMixture_pure_left θ₀ P
  rw [mutualInfo_eq_sum, hm]
  refine Finset.sum_eq_zero fun θ _ => ?_
  by_cases hθ : θ = θ₀
  · subst hθ
    simp [logRegret_self]
  · simp [FinDist.pure_apply, Ne.symm hθ]

end MutualInformation

section Equality

/-- The coarse signal is **sufficient** for the state relative to the fine one:
for every state `θ`, fine signal `y`, and coarse signal `z` that `y` can reach,
`π θ * P θ y * m_K z = π θ * (K P θ) z * m y`, where `m` is the fine signal
marginal and `m_K` the coarse one. Dividing by `m y * m_K z` where positive, this
is `Pr(θ ∣ y) = Pr(θ ∣ z)`. The prior factor makes the condition vacuous at
states outside the prior's support. -/
def PosteriorPreserved (π : FinDist Θ) (P : Θ → FinDist Y) (K : Y → FinDist Z) :
    Prop :=
  ∀ θ y z, K y z ≠ 0 →
    π θ * P θ y * garble K (signalMarginal π P) z
      = π θ * garble K (P θ) z * signalMarginal π P y

/-- Sufficiency is the per-state likelihood-ratio condition of
`LogRegretEquality` against the signal marginal, at every state the prior
charges. -/
theorem posteriorPreserved_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    PosteriorPreserved π P K
      ↔ ∀ θ, π θ ≠ 0 → RatioPreserved K (P θ) (signalMarginal π P) := by
  constructor
  · intro h θ hπ y z hK
    have h1 := h θ y z hK
    rw [mul_assoc, mul_assoc] at h1
    exact mul_left_cancel₀ hπ h1
  · intro h θ y z hK
    by_cases hπ : π θ = 0
    · simp [hπ]
    · rw [mul_assoc, mul_assoc, h θ hπ y z hK]

/-- **Equality in data processing for mutual information, exactly.** Garbling
preserves mutual information iff the coarse signal is sufficient for the state.
No hypotheses on the prior, the experiment, or the kernel. -/
theorem mutualInfo_garble_eq_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
      ↔ PosteriorPreserved π P K := by
  rw [mutualInfo_eq_sum, mutualInfo_eq_sum, signalMarginal_garble,
    posteriorPreserved_iff]
  have hle : ∀ θ ∈ (Finset.univ : Finset Θ),
      π θ * logRegret (garble K (P θ)) (garble K (signalMarginal π P))
        ≤ π θ * logRegret (P θ) (signalMarginal π P) := by
    intro θ _
    by_cases hπ : π θ = 0
    · simp [hπ]
    · exact mul_le_mul_of_nonneg_left
        (logRegret_garble_le K _ _ (signalMarginal_support hπ)) (π.nonneg θ)
  constructor
  · intro h θ hπ
    have hθ := (Finset.sum_eq_sum_iff_of_le hle).mp h θ (Finset.mem_univ θ)
    exact (logRegret_garble_eq_iff K _ _ (signalMarginal_support hπ)).mp
      (mul_left_cancel₀ hπ hθ)
  · intro h
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hπ : π θ = 0
    · simp [hπ]
    · rw [logRegret_garble_eq_of_ratio K _ _ (h θ hπ)]

/-- Strict form: garbling strictly loses mutual information iff the coarse
signal is not sufficient for the state. -/
theorem mutualInfo_garble_lt_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) < mutualInfo π P
      ↔ ¬ PosteriorPreserved π P K := by
  rw [← mutualInfo_garble_eq_iff, lt_iff_le_and_ne]
  exact ⟨fun h => h.2, fun h => ⟨mutualInfo_garble_le π P K, h⟩⟩

/-- The Bayes reverse channel of kernel `K` against the fine signal marginal
`m = signalMarginal π P`: from coarse signal `z`, draw the fine signal `y` with
probability `m y * K y z / m_K z`. Where the coarse marginal vanishes the choice
is irrelevant; `m` itself is used. -/
noncomputable def bayesReverse (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) (z : Z) : FinDist Y := by
  classical
  exact if hz : garble K (signalMarginal π P) z = 0 then signalMarginal π P else
    ⟨fun y => signalMarginal π P y * K y z / garble K (signalMarginal π P) z,
      fun y => div_nonneg
        (mul_nonneg (show (0 : ℝ) ≤ signalMarginal π P y from
          (signalMarginal π P).nonneg y) (show (0 : ℝ) ≤ K y z from (K y).nonneg z))
        (show (0 : ℝ) ≤ garble K (signalMarginal π P) z from
          (garble K (signalMarginal π P)).nonneg z), by
      rw [← Finset.sum_div]
      exact div_self hz⟩

/-- Under sufficiency, the Bayes reverse channel undoes the garbling at every
state the prior charges. -/
theorem garble_bayesReverse {π : FinDist Θ} {P : Θ → FinDist Y}
    {K : Y → FinDist Z} (h : PosteriorPreserved π P K) {θ : Θ} (hπ : π θ ≠ 0) :
    garble (bayesReverse π P K) (garble K (P θ)) = P θ := by
  classical
  set m := signalMarginal π P with hm
  have hratio := (posteriorPreserved_iff π P K).mp h θ hπ
  have hsupp : ∀ y, m y = 0 → P θ y = 0 := signalMarginal_support hπ
  have key : ∀ y z, garble K (P θ) z * bayesReverse π P K z y = P θ y * K y z := by
    intro y z
    by_cases hz : garble K m z = 0
    · have hPz : garble K (P θ) z = 0 := garble_support K (P θ) m hsupp z hz
      have hy0 : m y * K y z = 0 := by
        rw [garble_apply] at hz
        exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun y' _ => mul_nonneg (show (0 : ℝ) ≤ m y' from m.nonneg y')
            (show (0 : ℝ) ≤ K y' z from (K y').nonneg z))).mp hz y
            (Finset.mem_univ y)
      rw [hPz, zero_mul]
      rcases mul_eq_zero.mp hy0 with h0 | h0
      · rw [hsupp y h0, zero_mul]
      · rw [h0, mul_zero]
    · have hR : bayesReverse π P K z y = m y * K y z / garble K m z := by
        have hz' : garble K (signalMarginal π P) z ≠ 0 := by rwa [← hm]
        simp only [bayesReverse, hm, hz', ↓reduceDIte]
        rfl
      rw [hR]
      by_cases hK : K y z = 0
      · rw [hK]
        simp
      · have hr := hratio y z hK
        rw [← hm] at hr
        rw [← mul_div_assoc, div_eq_iff hz]
        linear_combination (-(K y z)) * hr
  apply FinDist.ext
  intro y
  change ∑ z, garble K (P θ) z * bayesReverse π P K z y = P θ y
  rw [Finset.sum_congr rfl fun z _ => key y z, ← Finset.mul_sum,
    show (∑ z, K y z) = 1 from (K y).sum_one, mul_one]

/-- **Blackwell form of the equality case.** At a full-support prior, garbling
preserves mutual information iff the fine experiment is in turn a garbling of
the coarse one: the two experiments are Blackwell-equivalent. The "if"
direction holds at every prior; the full-support hypothesis is needed for the
"only if" direction
(`mutualInfo_garble_eq_iff_isGarblingOf_support_necessary`). -/
theorem mutualInfo_garble_eq_iff_isGarblingOf {π : FinDist Θ}
    (hπ : ∀ θ, π θ ≠ 0) (P : Θ → FinDist Y) (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
      ↔ IsGarblingOf P (fun θ => garble K (P θ)) := by
  constructor
  · intro h
    have hsuff := (mutualInfo_garble_eq_iff π P K).mp h
    exact ⟨bayesReverse π P K, fun θ => (garble_bayesReverse hsuff (hπ θ)).symm⟩
  · intro h
    exact le_antisymm (mutualInfo_garble_le π P K) (h.mutualInfo_le π)

/-- The "if" direction of the Blackwell form needs no prior assumption: a
garbling that can be undone loses no mutual information at any prior. -/
theorem mutualInfo_garble_eq_of_isGarblingOf (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) (h : IsGarblingOf P (fun θ => garble K (P θ))) :
    mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P :=
  le_antisymm (mutualInfo_garble_le π P K) (h.mutualInfo_le π)

/-- **Prior-freeness.** Whether a garbling loses mutual information does not
depend on the full-support prior at which it is measured. -/
theorem mutualInfo_garble_eq_iff_prior_free {π π' : FinDist Θ}
    (hπ : ∀ θ, π θ ≠ 0) (hπ' : ∀ θ, π' θ ≠ 0) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) = mutualInfo π P
      ↔ mutualInfo π' (fun θ => garble K (P θ)) = mutualInfo π' P := by
  rw [mutualInfo_garble_eq_iff_isGarblingOf hπ, mutualInfo_garble_eq_iff_isGarblingOf hπ']

/-- **The full-support hypothesis cannot be dropped.** At the degenerate prior
on `true`, the fully informative binary experiment and its constant garbling both
carry zero mutual information, yet the fine experiment is not a garbling of the
coarse one. -/
theorem mutualInfo_garble_eq_iff_isGarblingOf_support_necessary :
    mutualInfo (FinDist.pure true)
        (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ))
        = mutualInfo (FinDist.pure true) (fun θ : Bool => FinDist.pure θ)
      ∧ ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
          (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ)) := by
  refine ⟨by rw [mutualInfo_pure_prior, mutualInfo_pure_prior], ?_⟩
  have hc : (fun θ : Bool => garble (fun _ : Bool => FinDist.pure ()) (FinDist.pure θ))
      = fun _ : Bool => FinDist.pure () :=
    funext fun θ => garble_const _ _
  rw [hc]
  exact not_isGarblingOf_state_dependent

end Equality

end MathEconLib.Probability.GarblingKernel
