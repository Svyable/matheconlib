/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.GarblingKernel
public import MathEconLib.Probability.FinDist.ObservableMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blackwell's theorem for finite experiments: both directions

A finite experiment `P : Θ → FinDist Y` reports a signal `y` whose law depends on
the state `θ`. A decision maker with prior `π`, actions `A` and payoff
`u : Θ → A → ℝ` sees the signal and then acts; the **decision value** of `P` is
the ex-ante payoff of the best response to each signal,

    decisionValue π P u = ∑ y, max_a ∑ θ, π θ * P θ y * u θ a.

`GarblingKernel.IsGarblingOf Q P` says a single state-independent kernel pushes
every `P θ` to `Q θ`. Blackwell's theorem says that, for a prior with full
support, this holds exactly when `Q` is worth at most `P` in every finite
decision problem.

## Main statements

* `decisionValue_le_of_isGarblingOf` (sufficiency): a garbling never raises the
  decision value, for every prior (no support condition), action set and payoff.
* `exists_kernel_weighted_eq_of_forall_decisionValue_le` (converse, weighted
  form): if `Q` is worth at most `P` for every payoff with actions `Z`, then one
  kernel `K` reproduces the joint law, `π θ * Q θ z = π θ * garble K (P θ) z`.
  No support condition is needed for this form.
* `isGarblingOf_of_forall_decisionValue_le` (**converse Blackwell**): with a
  full-support prior the joint equality cancels to `IsGarblingOf Q P`.
* `isGarblingOf_iff_forall_decisionValue_le`: the finite Blackwell equivalence.
  Only one action set (the coarse signals `Z`) and one full-support prior are
  needed on the dominance side.
* `decisionValue_le_of_forall_decisionValue_le`: dominance at one full-support
  prior implies dominance at every prior and for every action set.
* `exists_decisionValue_lt_of_not_isGarblingOf`: if `Q` is not a garbling of
  `P`, some decision problem strictly prefers `Q`.
* `not_isGarblingOf_of_zero_mass_prior` (falsifier): the full-support
  hypothesis cannot be dropped from the converse. With all prior mass on one
  state, a fully revealing experiment and an uninformative one have equal value
  in every decision problem, yet the revealing one is not a garbling.

## Proof of the converse

Index a finite dictionary by deterministic decoders `f : Y → Z`, with
coordinates `(θ, z)`: the decoder `f` contributes the vector
`d_f (θ, z) = ∑ y, [f y = z] π θ P θ y`, and the target is the joint law
`q (θ, z) = π θ Q θ z`. A weight vector `w` is a payoff `u θ z = w (θ, z)`, and

    w ⬝ q = (payoff of reporting the Q-signal) ≤ value of Q ≤ value of P
          = w ⬝ d_f

for the decoder `f` that best-responds to `P`. So every linear support
inequality is satisfied, and the finite separation theorem
`FiniteMixture.isMixture_iff_forall_exists_dot_ge` (geometric Hahn–Banach on a
convex hull of finitely many points) writes `q` as a mixture of the `d_f` with
weights `μ : FinDist (Y → Z)`. The kernel `K y = ∑_f μ f · δ_{f y}` then
reproduces `q`. This is the separating-hyperplane proof of Blackwell (1953),
routed through the library's existing support characterization, in the form
given by Crémer (1982).

## Labels

Classical theorem; no novelty is claimed. An independent Lean formalization of the
finite converse exists in Robert Kirkby's `LeanEconomics/DynamicProgramming`
(`ValueOfInformation/Converse.lean`, `blackwell_converse`); this file is written
from scratch on MathEconLib's `FinDist` carrier and `GarblingKernel.IsGarblingOf`,
reuses `ObservableMixture` for the separation step, and adds the weighted form, the
single-prior iff and the zero-mass falsifier.

## References

* David Blackwell (1951), *Comparison of Experiments*, Proceedings of the Second
  Berkeley Symposium on Mathematical Statistics and Probability, 93–102.
* David Blackwell (1953), *Equivalent Comparisons of Experiments*, *Annals of
  Mathematical Statistics* **24**(2), 265–272.
  [DOI](https://doi.org/10.1214/aoms/1177729032).
* Jacques Crémer (1982), *A Simple Proof of Blackwell's "Comparison of
  Experiments" Theorem*, *Journal of Economic Theory* **27**(2), 439–443.
  [DOI](https://doi.org/10.1016/0022-0531(82)90040-0).
* Erik Torgersen (1991), *Comparison of Statistical Experiments*, Cambridge
  University Press.
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability
open MathEconLib.Probability.GarblingKernel

namespace MathEconLib.Decision.BlackwellOrder

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A]

omit [Fintype A] in
/-- The ex-ante payoff of taking action `a` jointly with signal `y`:
`∑ θ, π θ * P θ y * u θ a`. Dividing by the signal probability would give the
posterior payoff; keeping the joint weight avoids null signals. -/
noncomputable def signalPayoff (π : FinDist Θ) (P : Θ → FinDist Y) (u : Θ → A → ℝ)
    (y : Y) (a : A) : ℝ :=
  ∑ θ, π θ * P θ y * u θ a

omit [Fintype A] in
/-- The ex-ante payoff of a deterministic decision rule `f : Y → A`. -/
noncomputable def ruleValue (π : FinDist Θ) (P : Θ → FinDist Y) (u : Θ → A → ℝ)
    (f : Y → A) : ℝ :=
  ∑ y, signalPayoff π P u y (f y)

/-- The **decision value** of experiment `P`: the ex-ante payoff of the best
response to each signal. -/
noncomputable def decisionValue [Nonempty A] (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Θ → A → ℝ) : ℝ :=
  ∑ y, Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y)

omit [Fintype A] in
/-- The ex-ante payoff of a rule is linear in the payoff evaluated along the rule. -/
theorem ruleValue_eq_sum (π : FinDist Θ) (P : Θ → FinDist Y) (u : Θ → A → ℝ)
    (f : Y → A) :
    ruleValue π P u f = ∑ y, ∑ θ, π θ * P θ y * u θ (f y) :=
  rfl

/-- Every deterministic rule is worth at most the decision value. -/
theorem ruleValue_le_decisionValue [Nonempty A] (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Θ → A → ℝ) (f : Y → A) :
    ruleValue π P u f ≤ decisionValue π P u :=
  Finset.sum_le_sum fun y _ => Finset.le_sup' _ (Finset.mem_univ (f y))

/-- The decision value is attained by a deterministic best-response rule. -/
theorem exists_ruleValue_eq_decisionValue [Nonempty A] (π : FinDist Θ)
    (P : Θ → FinDist Y) (u : Θ → A → ℝ) :
    ∃ f : Y → A, ruleValue π P u f = decisionValue π P u := by
  have h : ∀ y, ∃ a, Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y)
      = signalPayoff π P u y a := fun y => by
    obtain ⟨a, _, ha⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (signalPayoff π P u y)
    exact ⟨a, ha⟩
  choose f hf using h
  exact ⟨f, Finset.sum_congr rfl fun y _ => (hf y).symm⟩

/-- A rule that best-responds at every signal attains the decision value. -/
theorem decisionValue_eq_ruleValue [Nonempty A] (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Θ → A → ℝ) (f : Y → A)
    (hf : ∀ y a, signalPayoff π P u y a ≤ signalPayoff π P u y (f y)) :
    decisionValue π P u = ruleValue π P u f :=
  le_antisymm
    (Finset.sum_le_sum fun y _ => Finset.sup'_le _ _ fun a _ => hf y a)
    (ruleValue_le_decisionValue π P u f)

omit [Fintype A] in
/-- Under a garbling, each coarse signal payoff is the kernel average of the fine
signal payoffs. -/
theorem signalPayoff_garble (π : FinDist Θ) (P : Θ → FinDist Y) (K : Y → FinDist Z)
    (u : Θ → A → ℝ) (z : Z) (a : A) :
    signalPayoff π (fun θ => garble K (P θ)) u z a
      = ∑ y, K y z * signalPayoff π P u y a := by
  simp only [signalPayoff, garble_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun θ _ => by ring

/-- **Blackwell sufficiency.** A garbling is never worth more than the
experiment it garbles, for every prior, every nonempty finite action set and
every payoff. No support condition on the prior is needed. -/
theorem decisionValue_le_of_isGarblingOf [Nonempty A] (π : FinDist Θ)
    {P : Θ → FinDist Y} {Q : Θ → FinDist Z} (h : IsGarblingOf Q P)
    (u : Θ → A → ℝ) :
    decisionValue π Q u ≤ decisionValue π P u := by
  obtain ⟨K, hK⟩ := h
  have hQ : Q = fun θ => garble K (P θ) := funext hK
  subst hQ
  have key : ∀ z, Finset.univ.sup' Finset.univ_nonempty
      (signalPayoff π (fun θ => garble K (P θ)) u z)
        ≤ ∑ y, K y z * Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y) := by
    intro z
    refine Finset.sup'_le _ _ fun a _ => ?_
    rw [signalPayoff_garble]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ a)) ((K y).nonneg z)
  calc decisionValue π (fun θ => garble K (P θ)) u
      ≤ ∑ z, ∑ y, K y z * Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y) :=
        Finset.sum_le_sum fun z _ => key z
    _ = ∑ y, (∑ z, K y z) * Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = decisionValue π P u := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : ∑ z, K y z = 1 := (K y).sum_one
        rw [h1, one_mul]

section Converse

open MathEconLib.Probability.FiniteMixture

omit [Fintype Z] in
/-- The joint-law vector of a deterministic decoder `f : Y → Z`: its coordinate
`(θ, z)` is the probability that the state is `θ` and `f` decodes the signal to
`z`. -/
noncomputable def decoderVector (π : FinDist Θ) (P : Θ → FinDist Y) [DecidableEq Z]
    (f : Y → Z) (x : Θ × Z) : ℝ :=
  ∑ y, if f y = x.2 then π x.1 * P x.1 y else 0

/-- Pairing a weight vector with a decoder vector is the ex-ante payoff of the
decoder as a decision rule, with payoff `u θ z = w (θ, z)`. -/
theorem dotProduct_decoderVector [DecidableEq Z] (π : FinDist Θ)
    (P : Θ → FinDist Y) (f : Y → Z) (w : Θ × Z → ℝ) :
    dotProduct w (decoderVector π P f) = ruleValue π P (fun θ z => w (θ, z)) f := by
  have hθ : ∀ θ, ∑ z, ∑ y, (if f y = z then w (θ, z) * (π θ * P θ y) else 0)
      = ∑ y, π θ * P θ y * w (θ, f y) := by
    intro θ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring
  simp only [dotProduct, decoderVector, ruleValue, signalPayoff, Fintype.sum_prod_type,
    Finset.mul_sum, mul_ite, mul_zero]
  calc _ = ∑ θ, ∑ y, π θ * P θ y * w (θ, f y) := Finset.sum_congr rfl fun θ _ => hθ θ
    _ = _ := Finset.sum_comm

/-- Pairing a weight vector with the joint law of `Q` is the ex-ante payoff of
reporting the `Q`-signal itself as the action. -/
theorem dotProduct_joint (π : FinDist Θ) (Q : Θ → FinDist Z) (w : Θ × Z → ℝ) :
    dotProduct w (fun x : Θ × Z => π x.1 * Q x.1 x.2)
      = ruleValue π Q (fun θ z => w (θ, z)) id := by
  simp only [dotProduct, ruleValue, signalPayoff, Fintype.sum_prod_type, id_eq]
  calc _ = ∑ z, ∑ θ, w (θ, z) * (π θ * Q θ z) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun θ _ => by ring

/-- **Converse Blackwell, weighted form.** If `Q` is worth at most `P` for every
payoff whose actions are the coarse signals `Z`, then a single kernel reproduces
the joint law of state and coarse signal. No support condition on the prior is
needed; on states of prior mass zero the equation says nothing. -/
theorem exists_kernel_weighted_eq_of_forall_decisionValue_le [Nonempty Z]
    (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ u : Θ → Z → ℝ, decisionValue π Q u ≤ decisionValue π P u) :
    ∃ K : Y → FinDist Z, ∀ θ z, π θ * Q θ z = π θ * garble K (P θ) z := by
  classical
  have hmix : IsMixture (decoderVector π P) (fun x : Θ × Z => π x.1 * Q x.1 x.2) := by
    rw [isMixture_iff_forall_exists_dot_ge]
    intro w
    obtain ⟨f, hf⟩ := exists_ruleValue_eq_decisionValue π P (fun θ z => w (θ, z))
    refine ⟨f, ?_⟩
    rw [dotProduct_joint, dotProduct_decoderVector, hf]
    exact (ruleValue_le_decisionValue π Q _ id).trans (h _)
  obtain ⟨μ, hμ⟩ := hmix
  refine ⟨fun y => FinDist.finMixture μ (fun f => FinDist.pure (f y)), fun θ z => ?_⟩
  have hK : ∀ y, (FinDist.finMixture μ (fun f => FinDist.pure (f y)) : FinDist Z) z
      = ∑ f, μ f * (if f y = z then 1 else 0) := fun y => rfl
  calc π θ * Q θ z = ∑ f, μ f * decoderVector π P f (θ, z) := hμ (θ, z)
    _ = ∑ y, ∑ f, μ f * (if f y = z then π θ * P θ y else 0) := by
        simp only [decoderVector, Finset.mul_sum]
        exact Finset.sum_comm
    _ = π θ * ∑ y, P θ y * ∑ f, μ f * (if f y = z then 1 else 0) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    _ = π θ * garble (fun y => FinDist.finMixture μ (fun f => FinDist.pure (f y))) (P θ) z := by
        simp only [garble_apply, hK]

/-- **Converse Blackwell.** For a prior with full support, if `Q` is worth at
most `P` for every payoff whose actions are the coarse signals `Z`, then `Q` is a
garbling of `P`. -/
theorem isGarblingOf_of_forall_decisionValue_le [Nonempty Z]
    (π : FinDist Θ) (hπ : ∀ θ, 0 < π θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ u : Θ → Z → ℝ, decisionValue π Q u ≤ decisionValue π P u) :
    IsGarblingOf Q P := by
  obtain ⟨K, hK⟩ := exists_kernel_weighted_eq_of_forall_decisionValue_le π P Q h
  exact ⟨K, fun θ => FinDist.ext _ _ fun z => mul_left_cancel₀ (hπ θ).ne' (hK θ z)⟩

/-- A prior and an experiment with signals `Z` force `Z` to be nonempty. -/
theorem nonempty_of_experiment (π : FinDist Θ) (Q : Θ → FinDist Z) :
    Nonempty Z := by
  obtain ⟨θ, _⟩ := π.exists_pmf_pos
  obtain ⟨z, _⟩ := (Q θ).exists_pmf_pos
  exact ⟨z⟩

universe uZ

/-- **Finite Blackwell theorem.** For a prior with full support, `Q` is a
garbling of `P` exactly when `Q` is worth at most `P` in every finite decision
problem. -/
theorem isGarblingOf_iff_forall_decisionValue_le {Z : Type uZ} [Fintype Z]
    (π : FinDist Θ) (hπ : ∀ θ, 0 < π θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    IsGarblingOf Q P ↔
      ∀ (A : Type uZ) [Fintype A] [Nonempty A] (u : Θ → A → ℝ),
        decisionValue π Q u ≤ decisionValue π P u := by
  constructor
  · intro h A _ _ u
    exact decisionValue_le_of_isGarblingOf π h u
  · intro h
    haveI : Nonempty Z := nonempty_of_experiment π Q
    exact isGarblingOf_of_forall_decisionValue_le π hπ P Q fun u => h Z u

/-- **Prior independence.** Dominance at one full-support prior, for payoffs with
actions `Z`, implies dominance at every prior and for every finite action set. -/
theorem decisionValue_le_of_forall_decisionValue_le [Nonempty Z] [Nonempty A]
    (π : FinDist Θ) (hπ : ∀ θ, 0 < π θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ u : Θ → Z → ℝ, decisionValue π Q u ≤ decisionValue π P u)
    (ρ : FinDist Θ) (u : Θ → A → ℝ) :
    decisionValue ρ Q u ≤ decisionValue ρ P u :=
  decisionValue_le_of_isGarblingOf ρ (isGarblingOf_of_forall_decisionValue_le π hπ P Q h) u

/-- **Strict separation.** If `Q` is not a garbling of `P`, then at any
full-support prior some decision problem, with actions `Z`, strictly prefers
`Q`. -/
theorem exists_decisionValue_lt_of_not_isGarblingOf [Nonempty Z]
    (π : FinDist Θ) (hπ : ∀ θ, 0 < π θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ¬ IsGarblingOf Q P) :
    ∃ u : Θ → Z → ℝ, decisionValue π P u < decisionValue π Q u := by
  by_contra hne
  push_neg at hne
  exact h (isGarblingOf_of_forall_decisionValue_le π hπ P Q hne)

/-- **Falsifier: full support cannot be dropped.** Put all prior mass on
`false`. The fully revealing experiment `θ ↦ δ_θ` and the uninformative
experiment are worth the same in every decision problem, yet the revealing
experiment is not a garbling of the uninformative one. Only the weighted form
`exists_kernel_weighted_eq_of_forall_decisionValue_le` survives. -/
theorem not_isGarblingOf_of_zero_mass_prior :
    (∀ (A : Type) [Fintype A] [Nonempty A] (u : Bool → A → ℝ),
        decisionValue (FinDist.pure false) (fun θ : Bool => FinDist.pure θ) u
          = decisionValue (FinDist.pure false) (fun _ : Bool => FinDist.pure ()) u)
      ∧ ¬ IsGarblingOf (fun θ : Bool => FinDist.pure θ)
          (fun _ : Bool => FinDist.pure ()) := by
  refine ⟨fun A _ _ u => ?_, not_isGarblingOf_state_dependent⟩
  have hR : ∀ z : Bool,
      signalPayoff (FinDist.pure false) (fun θ : Bool => FinDist.pure θ) u z
        = fun a => if z = false then u false a else 0 := by
    intro z
    funext a
    cases z <;> simp [signalPayoff]
  have hU : ∀ y : Unit,
      signalPayoff (FinDist.pure false) (fun _ : Bool => FinDist.pure ()) u y
        = fun a => u false a := by
    intro y
    funext a
    cases y
    simp [signalPayoff]
  unfold decisionValue
  simp only [hR, hU]
  simp [Finset.sup'_const]

end Converse

end MathEconLib.Decision.BlackwellOrder
