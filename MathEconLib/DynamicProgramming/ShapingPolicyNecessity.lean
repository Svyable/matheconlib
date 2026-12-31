/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ShapingNecessity
import Mathlib.Tactic.Linarith

/-!
# Policy necessity of potential-based shaping at departure-state discount

`ShapingNecessity` characterizes potential-based shaping by an exact
*value shift*: `F` is a `β(s)`-potential difference if and only if one
fixed `Φ` shifts the value of every reward vector under every kernel by
exactly `Φ`.  That module named the remaining gap exactly: the stronger
*optimal-policy-only* necessity of Ng–Harada–Russell — if shaping by `F`
preserves the optimal policies, then `F` is a potential difference —
was left open, blocked on manufacturing value comparisons out of argmax
agreement.  This module closes that gap with the two-action gadget, and
identifies the *weakest* testing hypothesis that suffices.

## The gadget

Fix a source state `s` and a target state `t`.  Consider the two
deterministic test kernels

* the *stay* kernel `dirac s s` (the identity kernel: every state
  self-loops), and
* the *jump* kernel `dirac s t` (from `s` it jumps to `t`; every other
  state self-loops),

at *zero* base reward.  Originally both kernels — indeed every kernel —
have value `0` (`StochasticKernel.valueOf_zero`), so every policy is
optimal and tie preservation has content only under shaping.  The
hypothesis used here is full tie preservation restricted to this test
family at the source state (`TestTiePreserved`): for every ordered pair
`(s, t)`, each of the two test kernels is optimal at `s` against the
other under shaping, i.e. their shaped values at `s` agree.  Both
inequalities are load-bearing: requiring only that one selected policy
remain optimal (a common selected optimum) yields only a one-sided
bound and does not force the pointwise identity.

The stay kernel's shaped value is computed in closed form:
`W u = F u u / (1 - β u)`, since its Bellman equation at `u` is
`V u = F u u + β u * V u`.  Set `Φ = -W` (`stayPotential`).  The jump
kernel's shaped value at `s` is `F s t + β s * W t` (its value at `t`
is `W t`, by the same self-loop computation), so the tie at `s` reads

`F s t + β s * W t = W s`,

which rearranges to `F s t = β s * Φ t - Φ s`: `F` is the potential
difference of `Φ = -W`.  The two boundary cases are consistency checks
of the same formula, recorded as corollaries: at `t = s` it reduces to
`(1 - β s) * W s = F s s` (`stayPotential_self_apply`),
and at `β s = 0` it forces `F s t = F s s`
(`StochasticKernel.potentialDifference_apply_of_beta_eq_zero`).

Conversely, if `F` is a potential difference of some `Φ`, then at zero
base reward *every* kernel's shaped value is exactly `-Φ`
(`StochasticKernel.valueOf_shapingMean_eq_neg_of_isPotentialDifference`),
so tie preservation holds universally, not merely on the test family.
The headline is therefore the exact equivalence
`StochasticKernel.isPotentialDifference_iff_test_tie_preserved`:
existence of a potential is equivalent to tie preservation on the
two-kernel test family alone.  The unrestricted hypothesis — every
kernel all-state optimal under shaping — implies the test-family
hypothesis (`StochasticKernel.test_tie_preserved_of_allStateShapingOptimal`)
and is strictly stronger than needed.

## What this does not say

Necessity is *not* true for a fixed problem: the test module records a
two-state problem at `β = 1 / 2` with the nonpotential shaping
`F 0 1 = 1`, `F = 0` elsewhere, where the stay policy (reward `0`)
remains optimal against the switch policy (reward `-2`) after shaping,
because the shaped switch value `(-8 / 3, -10 / 3)` stays below the
stay value `0`.  Universal quantification over rewards and kernels —
here, over the test family at zero reward — is load-bearing.

## References

* Andrew Y. Ng, Daishi Harada and Stuart Russell (1999), *Policy invariance
  under reward transformations: theory and application to reward shaping*,
  ICML 1999.  Classical necessity/sufficiency pattern for potential-based
  shaping at constant discount; no novelty or priority claim is made here.
* `MathEconLib.DynamicProgramming.ShapingNecessity`: the value-shift
  characterization, the `StochasticKernel` / `valueOf` / `dirac` API, and
  the statement of the gap this module closes.

## Tags

Bellman equation, reward shaping, potential-based shaping, necessity,
variable discount, policy invariance, optimal policy
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open NNReal
open scoped Topology

/-- The potential extracted from the stay values: the negative of the
self-loop shaped value `W s = F s s / (1 - β s)`. -/
noncomputable def stayPotential {S : Type*} (β : S → ℝ≥0)
    (F : S → S → ℝ) : S → ℝ :=
  fun s => -(F s s / (1 - (β s : ℝ)))

variable {S : Type*} [Fintype S]

/-- Tie preservation on the deterministic test family at zero base
reward: for every ordered pair `(s, t)`, the stay kernel `dirac s s`
and the jump kernel `dirac s t` have equal shaped values at the source
state `s`, stated as the two optimality inequalities — each test
policy is optimal at `s` against the other.  This is the weakest form
of the tie-preservation hypothesis that the gadget consumes: zero base
rewards, comparisons only within the two-kernel family, only at the
source state. -/
def TestTiePreserved [DecidableEq S] (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) (F : S → S → ℝ) : Prop :=
  ∀ s t, (StochasticKernel.dirac s s).valueOf β hb hb1
        ((StochasticKernel.dirac s s).shapingMean F) s ≤
      (StochasticKernel.dirac s t).valueOf β hb hb1
        ((StochasticKernel.dirac s t).shapingMean F) s ∧
    (StochasticKernel.dirac s t).valueOf β hb hb1
        ((StochasticKernel.dirac s t).shapingMean F) s ≤
      (StochasticKernel.dirac s s).valueOf β hb hb1
        ((StochasticKernel.dirac s s).shapingMean F) s

/-- A kernel is *all-state optimal under shaping* at zero base reward
when no kernel achieves a larger shaped value at any state.  At zero
base reward every kernel's unshaped value is `0`
(`StochasticKernel.valueOf_zero`), so every kernel is originally
optimal, and this is the unrestricted form of the hypothesis "every
original optimal policy remains optimal under shaping". -/
def StochasticKernel.AllStateShapingOptimal (P : StochasticKernel S)
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) : Prop :=
  ∀ Q : StochasticKernel S, ∀ u, Q.valueOf β hb hb1 (Q.shapingMean F) u ≤
    P.valueOf β hb hb1 (P.shapingMean F) u

/-- The stay-value identity in raw form: `(1 - β s)` times the
self-loop shaped value `F s s / (1 - β s)` is the self-loop payment
`F s s` itself. -/
theorem one_sub_beta_mul_div_self {S : Type*} {β : S → ℝ≥0}
    (hβ : ∀ s, (β s : ℝ) < 1) (F : S → S → ℝ) (s : S) :
    (1 - (β s : ℝ)) * (F s s / (1 - (β s : ℝ))) = F s s := by
  have hne : (1 : ℝ) - (β s : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (hβ s)).symm
  rw [mul_comm (1 - (β s : ℝ)) (F s s / (1 - (β s : ℝ))),
    div_mul_cancel₀ _ hne]

namespace StochasticKernel

variable (P : StochasticKernel S)

/-- At zero base reward every kernel has value zero: all policies tie
before shaping. -/
theorem valueOf_zero (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b)
    (hb1 : b < 1) :
    P.valueOf β hb hb1 (0 : S → ℝ) = 0 := by
  symm
  apply P.eq_valueOf β hb hb1
  funext s
  rw [P.evalMap_apply]
  simp [expect_apply]

/-- The expectation under a Dirac kernel at an arbitrary departure
state: it is the target value at the source state and the self value
elsewhere. -/
theorem expect_dirac [DecidableEq S] (s₀ s'₀ : S) (v : S → ℝ) (u : S) :
    (dirac s₀ s'₀).expect v u = if u = s₀ then v s'₀ else v u := by
  by_cases hu : u = s₀
  · rw [hu, ite_eq_left rfl]
    exact expect_dirac_apply s₀ s'₀ v
  · rw [ite_eq_right hu, expect_apply]
    have hterm : ∀ s' : S, (dirac s₀ s'₀).prob u s' * v s' =
        if s' = u then v s' else 0 := by
      intro s'
      by_cases hs' : s' = u <;> simp [dirac, hu, hs']
    rw [Finset.sum_congr rfl (fun s' _ => hterm s'), Finset.sum_ite_eq']
    simp

/-- The shaping mean of a Dirac kernel at an arbitrary departure
state. -/
theorem shapingMean_dirac [DecidableEq S] (s₀ s'₀ : S) (F : S → S → ℝ)
    (u : S) :
    (dirac s₀ s'₀).shapingMean F u =
      if u = s₀ then F s₀ s'₀ else F u u := by
  change (dirac s₀ s'₀).expect (F u) u =
    if u = s₀ then F s₀ s'₀ else F u u
  rw [expect_dirac]
  split_ifs with hu
  · exact congrArg (fun x => F x s'₀) hu
  · rfl

/-- The stay kernel's shaping mean at any state is the self-loop
payment. -/
theorem shapingMean_dirac_self [DecidableEq S] (s₀ : S) (F : S → S → ℝ)
    (u : S) :
    (dirac s₀ s₀).shapingMean F u = F u u := by
  rw [shapingMean_dirac]
  split_ifs with hu
  · exact congrArg (fun x => F x x) hu.symm
  · rfl

/-- The stay kernel's expectation at any state is the value at that
state. -/
theorem expect_dirac_self [DecidableEq S] (s₀ : S) (v : S → ℝ)
    (u : S) :
    (dirac s₀ s₀).expect v u = v u := by
  rw [expect_dirac]
  split_ifs with hu
  · exact congrArg v hu.symm
  · rfl

/-- The stay kernel's shaped value at zero base reward, evaluated at
any state: the self-loop payment grossed up by the departure-state
discount, `F u u / (1 - β u)`. -/
theorem valueOf_dirac_self_apply [DecidableEq S] (β : S → ℝ≥0)
    {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1) (F : S → S → ℝ)
    (s₀ u : S) :
    (dirac s₀ s₀).valueOf β hb hb1 ((dirac s₀ s₀).shapingMean F) u =
      F u u / (1 - (β u : ℝ)) := by
  have hβ : (β u : ℝ) < 1 :=
    lt_of_le_of_lt (by exact_mod_cast hb u) (by exact_mod_cast hb1)
  have hV := congrFun ((dirac s₀ s₀).evalMap_valueOf β hb hb1
    ((dirac s₀ s₀).shapingMean F)) u
  rw [(dirac s₀ s₀).evalMap_apply, shapingMean_dirac_self,
    expect_dirac_self] at hV
  have h1 : (1 - (β u : ℝ)) * ((dirac s₀ s₀).valueOf β hb hb1
        ((dirac s₀ s₀).shapingMean F) u) = F u u := by linarith [hV]
  exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hβ).symm)
    (h1.trans (one_sub_beta_mul_div_self (fun s =>
      lt_of_le_of_lt (by exact_mod_cast hb s) (by exact_mod_cast hb1)) F u).symm)

/-- The jump kernel's shaped value at zero base reward, evaluated at
its source state: the jump payment plus the discounted stay value at
the target. -/
theorem valueOf_dirac_jump_apply [DecidableEq S] (β : S → ℝ≥0)
    {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1) (F : S → S → ℝ)
    {s t : S} (hst : t ≠ s) :
    (dirac s t).valueOf β hb hb1 ((dirac s t).shapingMean F) s =
      F s t + (β s : ℝ) * (F t t / (1 - (β t : ℝ))) := by
  have hβ : ∀ u, (β u : ℝ) < 1 := fun u =>
    lt_of_le_of_lt (by exact_mod_cast hb u) (by exact_mod_cast hb1)
  have hVt : (dirac s t).valueOf β hb hb1 ((dirac s t).shapingMean F) t =
      F t t / (1 - (β t : ℝ)) := by
    have hV := congrFun ((dirac s t).evalMap_valueOf β hb hb1
      ((dirac s t).shapingMean F)) t
    rw [(dirac s t).evalMap_apply, shapingMean_dirac, ite_eq_right hst,
      expect_dirac, ite_eq_right hst] at hV
    have h1 : (1 - (β t : ℝ)) * ((dirac s t).valueOf β hb hb1
          ((dirac s t).shapingMean F) t) = F t t := by linarith [hV]
    exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt (hβ t)).symm)
      (h1.trans (one_sub_beta_mul_div_self hβ F t).symm)
  have hV := congrFun ((dirac s t).evalMap_valueOf β hb hb1
    ((dirac s t).shapingMean F)) s
  rw [(dirac s t).evalMap_apply, shapingMean_dirac_apply,
    expect_dirac_apply] at hV
  rw [hVt] at hV
  exact hV.symm

/-- All-state optimality of the two test kernels under shaping
implies tie preservation on the test family: the unrestricted
hypothesis is stronger than the gadget needs. -/
theorem test_tie_preserved_of_allStateShapingOptimal [DecidableEq S]
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ)
    (hstay : ∀ s, (dirac s s).AllStateShapingOptimal β hb hb1 F)
    (hjump : ∀ s t, (dirac s t).AllStateShapingOptimal β hb hb1 F) :
    TestTiePreserved β hb hb1 F := by
  intro s t
  exact ⟨hjump s t (dirac s s) s, hstay s (dirac s t) s⟩

/-- **Policy necessity, gadget form.**  If tie preservation holds on
the deterministic test family at zero base reward — for every ordered
pair `(s, t)`, the stay and jump kernels have equal shaped values at
`s` — then `F` is the potential difference of the stay potential
`Φ = -W`, `W u = F u u / (1 - β u)`.  This discharges the obligation
`policy_agreement_forces_value_shift` named in `ShapingNecessity`:
agreement of the test policies' shaped values manufactures the exact
value identity the Dirac extraction consumes. -/
theorem isPotentialDifference_of_test_tie_preserved [DecidableEq S]
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (h : TestTiePreserved β hb hb1 F) :
    IsPotentialDifference β (stayPotential β F) F := by
  intro s t
  obtain ⟨h1, h2⟩ := h s t
  rcases eq_or_ne s t with rfl | hst
  · -- The `t = s` consistency check: `(1 - β s) * W s = F s s`.
    have hβ : ∀ u, (β u : ℝ) < 1 := fun u =>
      lt_of_le_of_lt (by exact_mod_cast hb u) (by exact_mod_cast hb1)
    have hW := one_sub_beta_mul_div_self hβ F s
    change F s s = (β s : ℝ) * (-(F s s / (1 - (β s : ℝ)))) -
      (-(F s s / (1 - (β s : ℝ))))
    linarith [hW]
  · rw [valueOf_dirac_self_apply β hb hb1 F s s,
      valueOf_dirac_jump_apply β hb hb1 F (Ne.symm hst)] at h1 h2
    have heq : F s t + (β s : ℝ) * (F t t / (1 - (β t : ℝ))) =
        F s s / (1 - (β s : ℝ)) := le_antisymm h2 h1
    change F s t = (β s : ℝ) * (-(F t t / (1 - (β t : ℝ)))) -
      (-(F s s / (1 - (β s : ℝ))))
    linarith [heq]

/-- The `β s = 0` case of the necessity conclusion: with no discount
charged on leaving `s`, tie preservation forces every payment out of
`s` to equal the self-loop payment. -/
theorem potentialDifference_apply_of_beta_eq_zero [DecidableEq S]
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (h : TestTiePreserved β hb hb1 F) {s : S}
    (hβ : β s = 0) (t : S) :
    F s t = F s s := by
  have hF := isPotentialDifference_of_test_tie_preserved β hb hb1 F h s t
  have hβ' : (β s : ℝ) = 0 := by
    rw [hβ]
    rfl
  have hF' : F s t = (β s : ℝ) * (-(F t t / (1 - (β t : ℝ)))) -
      (-(F s s / (1 - (β s : ℝ)))) := hF
  rw [hβ'] at hF'
  simpa using hF'

/-- Converse direction: if `F` is a potential difference, then at zero
base reward *every* kernel's shaped value is exactly `-Φ`, by the
value-shift characterization of `ShapingNecessity` and
`valueOf_zero`. -/
theorem valueOf_shapingMean_eq_neg_of_isPotentialDifference
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    {Φ : S → ℝ} {F : S → S → ℝ} (hF : IsPotentialDifference β Φ F)
    (Q : StochasticKernel S) :
    Q.valueOf β hb hb1 (Q.shapingMean F) = -Φ := by
  have h := Q.valueOf_shaped_eq_sub β hb hb1 hF (0 : S → ℝ)
  rw [Q.valueOf_zero β hb hb1] at h
  have hfun : (fun s => (0 : S → ℝ) s + Q.shapingMean F s) =
      Q.shapingMean F := by
    funext s
    simp
  rw [hfun] at h
  simpa using h

/-- A potential difference preserves ties universally at zero base
reward, hence in particular on the test family. -/
theorem test_tie_preserved_of_isPotentialDifference [DecidableEq S]
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) (hΦ : ∃ Φ, IsPotentialDifference β Φ F) :
    TestTiePreserved β hb hb1 F := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  intro s t
  have e1 := valueOf_shapingMean_eq_neg_of_isPotentialDifference β hb hb1
    hΦ (dirac s s)
  have e2 := valueOf_shapingMean_eq_neg_of_isPotentialDifference β hb hb1
    hΦ (dirac s t)
  have heq : (dirac s s).valueOf β hb hb1 ((dirac s s).shapingMean F) s =
      (dirac s t).valueOf β hb hb1 ((dirac s t).shapingMean F) s := by
    rw [e1, e2]
  exact ⟨le_of_eq heq, le_of_eq heq.symm⟩

/-- **Policy-invariance characterization of potential-based shaping.**
At departure-state discount `β` (uniformly bounded below `1`), a
shaping function admits a potential if and only if tie preservation
holds on the deterministic two-kernel test family at zero base reward:
the stay and jump kernels have equal shaped values at every source
state. -/
theorem isPotentialDifference_iff_test_tie_preserved [DecidableEq S]
    (β : S → ℝ≥0) {b : ℝ≥0} (hb : ∀ s, β s ≤ b) (hb1 : b < 1)
    (F : S → S → ℝ) :
    (∃ Φ, IsPotentialDifference β Φ F) ↔ TestTiePreserved β hb hb1 F :=
  ⟨fun hΦ => test_tie_preserved_of_isPotentialDifference β hb hb1 F hΦ,
   fun h => ⟨stayPotential β F,
     isPotentialDifference_of_test_tie_preserved β hb hb1 F h⟩⟩

end StochasticKernel

/-- The `t = s` case of the potential formula for the stay potential
is an unconditional consistency check: it is exactly the stay-value
identity `(1 - β s) * W s = F s s`. -/
theorem stayPotential_self_apply {S : Type*} (β : S → ℝ≥0) {b : ℝ≥0}
    (hb : ∀ s, β s ≤ b) (hb1 : b < 1) (F : S → S → ℝ) (s : S) :
    (β s : ℝ) * stayPotential β F s - stayPotential β F s = F s s := by
  have hβ : ∀ u, (β u : ℝ) < 1 := fun u =>
    lt_of_le_of_lt (by exact_mod_cast hb u) (by exact_mod_cast hb1)
  have hW := one_sub_beta_mul_div_self hβ F s
  change (β s : ℝ) * (-(F s s / (1 - (β s : ℝ)))) -
    (-(F s s / (1 - (β s : ℝ)))) = F s s
  linarith [hW]

end MathEconLib.DynamicProgramming
