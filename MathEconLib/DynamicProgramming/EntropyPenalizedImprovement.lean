/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.EntropyPenalizedControl
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite premium off support and Gibbs policy improvement

Two consequences of the distortion premium of
`MathEconLib.DynamicProgramming.EntropyPenalizedControl`.

First, the premium extends to `ℝ≥0∞` without a support hypothesis, using the support-safe
`FinDist.klDiv`. For a supported distortion it is the real excess `J_q - V`; if a distortion's row
charges an outcome its reference row does not, the premium is `⊤` at every state that reaches that
row along the distortion's own rows (for `β > 0`).

Second, evaluating the Gibbs row of the current table is a monotone policy improvement: from any
robust supersolution the iterates decrease to the robust value, geometrically at rate `β`.

## Main definitions

* `transportE`, `gibbsGapE`: Extended transport and the extended Gibbs gap.
* `distortionPremium`: The premium as an `ℝ≥0∞` series.
* `gibbsPolicyIteration`: Evaluate the Gibbs row of the current table, repeatedly.

## Main statements

* `distortionPremium_eq_ofReal`: For a supported distortion the extended premium is `J_q - V`.
* `distortionPremium_eq_top`: Off support, the premium is infinite on every state that
  reaches the offending row.
* `gibbs_improvement`, `gibbsPolicyIteration_spec`, `norm_gibbsPolicyIteration_sub_le`:
  Monotone policy improvement with geometric convergence.

## References

* L. P. Hansen and T. J. Sargent, *Robustness*, Princeton University Press, 2008.
* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960 (policy iteration).

## Tags

robust control, KL divergence, Gibbs, policy improvement, policy iteration
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Decision NNReal Filter
open scoped ENNReal

namespace MathEconLib.DynamicProgramming.EntropyPenalizedControl

open RectangularRobustEvaluation

variable {S : Type*} [Fintype S]

private theorem end_mul_apply' {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f g : Module.End ℝ M) (x : M) : (f * g) x = f (g x) := rfl

variable (P : S → FinDist S) (r : S → ℝ) {γ : ℝ} (β : ℝ≥0)

/-! ### The extended premium: infinite off support -/

/-- Extended transport of nonnegative extended tables. -/
def transportE (q : S → FinDist S) (f : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal ((q s).pmf a) * f a

/-- The extended Gibbs gap, `KL(qₛ ‖ q*ₛ) / γ` in `ℝ≥0∞`; it is `⊤` exactly off support. -/
def gibbsGapE (P q : S → FinDist S) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ≥0∞ :=
  FinDist.klDiv (q s) (gibbsRow P γ v s) / ENNReal.ofReal γ

/-- **The distortion premium**, in `ℝ≥0∞`: the discounted Gibbs gap transported along the paths
of the distortion's own rows. No support hypothesis is needed to state it. -/
def distortionPremium (P q : S → FinDist S) (γ : ℝ) (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ≥0∞ :=
  ∑' t : ℕ, (β : ℝ≥0∞) ^ (t + 1) * (transportE q)^[t] (gibbsGapE P q γ v) s

theorem gibbsGapE_eq_ofReal (hγ : 0 < γ) (q : S → FinDist S) (hq : IsSupported P q)
    (v : S → ℝ) (s : S) : gibbsGapE P q γ v s = ENNReal.ofReal (gibbsGap P q hq γ v s) := by
  rw [gibbsGapE, gibbsGap, ENNReal.ofReal_div_of_pos hγ]
  congr 1
  exact FinDist.klDiv_eq_ofReal _

/-- Off support, the extended Gibbs gap is infinite. -/
theorem gibbsGapE_eq_top (q : S → FinDist S) (v : S → ℝ) {s : S}
    (hs : ¬ (q s).support ⊆ (P s).support) : gibbsGapE P q γ v s = ⊤ := by
  have hs' : ¬ (q s).support ⊆ (gibbsRow P γ v s).support := by
    rwa [gibbsRow, FinDist.support_tilt]
  rw [gibbsGapE, FinDist.klDiv_of_not_support_subset hs']
  exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top

theorem iterate_transportE_ofReal (q : S → FinDist S) (n : ℕ) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) (s : S) :
    (transportE q)^[n] (fun u ↦ ENNReal.ofReal (w u)) s =
      ENNReal.ofReal ((transport q ^ n) w s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', end_mul_apply', transport_apply,
      FinDist.expect_eq_sum, transportE]
    simp_rw [ih]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      smul_nonneg ((q s).nonneg a) (transport_pow_nonneg q n hw a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_eq_mul, ENNReal.ofReal_mul ((q s).nonneg a)]

/-- For a supported distortion, the extended premium at the robust value is the real premium
`J_q - V`. -/
theorem distortionPremium_eq_ofReal (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    distortionPremium P q γ β (robustValue P r β hγ hβ) s =
      ENNReal.ofReal (distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s) := by
  set V := robustValue P r β hγ hβ
  set g := gibbsGap P q hq γ V
  have hg : ∀ u, 0 ≤ g u := gibbsGap_nonneg P hγ q hq V
  have hgE : gibbsGapE P q γ V = fun u ↦ ENNReal.ofReal (g u) :=
    funext (gibbsGapE_eq_ofReal P hγ q hq V)
  have hterm : ∀ t : ℕ, (β : ℝ≥0∞) ^ (t + 1) * (transportE q)^[t] (gibbsGapE P q γ V) s =
      ENNReal.ofReal ((β : ℝ) ^ (t + 1) * (transport q ^ t) g s) := by
    intro t
    rw [hgE, iterate_transportE_ofReal q t hg s, ENNReal.ofReal_mul (pow_nonneg β.coe_nonneg _),
      ENNReal.ofReal_pow β.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [distortionPremium, tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun t ↦ mul_nonneg (pow_nonneg β.coe_nonneg _) (transport_pow_nonneg q t hg s))
    (summable_transport_series β hβ q g s), distortionValue_sub_eq_tsum P r β hγ hβ q hq s]

/-- If the distortion reaches the state `s₀` from `s` along rows of positive mass, and `f s₀`
is infinite, some transported iterate of `f` is infinite at `s`. -/
theorem exists_iterate_transportE_eq_top (q : S → FinDist S) {f : S → ℝ≥0∞} {s s₀ : S}
    (hreach : Relation.ReflTransGen (fun a b ↦ 0 < (q a).pmf b) s s₀) (htop : f s₀ = ⊤) :
    ∃ t : ℕ, (transportE q)^[t] f s = ⊤ := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, htop⟩
  | head hac _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    rw [Function.iterate_succ_apply', transportE, ENNReal.sum_eq_top]
    exact ⟨_, Finset.mem_univ _, by rw [ht]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hac).ne'⟩

/-- **Off-support distortions cost infinity.** For `β > 0`, if the distortion reaches a state
whose row charges an outcome the reference row does not, the premium is `⊤`, for every table. -/
theorem distortionPremium_eq_top (hβ0 : 0 < β) (q : S → FinDist S) (v : S → ℝ)
    {s s₀ : S} (hreach : Relation.ReflTransGen (fun a b ↦ 0 < (q a).pmf b) s s₀)
    (hs₀ : ¬ (q s₀).support ⊆ (P s₀).support) :
    distortionPremium P q γ β v s = ⊤ := by
  obtain ⟨t, ht⟩ := exists_iterate_transportE_eq_top q hreach (gibbsGapE_eq_top P q v hs₀)
  refine tsum_eq_top_of_eq_top ⟨t, ?_⟩
  rw [ht]
  exact ENNReal.mul_top (pow_ne_zero _ (by exact_mod_cast hβ0.ne'))

/-- In particular an unsupported row is infinitely costly at its own state. -/
theorem distortionPremium_eq_top_self (hβ0 : 0 < β) (q : S → FinDist S)
    (v : S → ℝ) {s : S} (hs : ¬ (q s).support ⊆ (P s).support) :
    distortionPremium P q γ β v s = ⊤ :=
  distortionPremium_eq_top P β hβ0 q v Relation.ReflTransGen.refl hs

/-! ### Policy improvement -/

/-- **Monotone policy improvement.** From a robust supersolution `v`, evaluating the Gibbs row of
`v` lands between the robust value and one multiplier update, and is again a supersolution. -/
theorem gibbs_improvement (hγ : 0 < γ) (hβ : β < 1) {v : S → ℝ}
    (hv : ∀ s, robustStep P r γ β v s ≤ v s) (s : S) :
    robustValue P r β hγ hβ s ≤
        distortionValue P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β hβ s ∧
      distortionValue P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β hβ s ≤
        robustStep P r γ β v s ∧
      robustStep P r γ β
          (distortionValue P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β hβ) s ≤
        distortionValue P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β hβ s :=
  improvement_sandwich (robustStep P r γ β) (gibbsRow P γ v)
    (penalizedReward P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β) β.coe_nonneg
    (by exact_mod_cast hβ) (robustStep_le_rowStep P r β hγ _ _)
    (fun s ↦ congrFun (robustStep_robustValue P r β hγ hβ) s)
    (rowStep_rowValue β _ _ hβ) (rowStep_gibbsRow_eq_robustStep P r β hγ v) hv s

/-- Entropy-penalized policy iteration: evaluate the Gibbs row of the current table. -/
def gibbsPolicyIteration (P : S → FinDist S) (r : S → ℝ) (γ : ℝ) (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) : ℕ → S → ℝ
  | 0 => v
  | n + 1 => distortionValue P (gibbsRow P γ (gibbsPolicyIteration P r γ β hβ v n))
      (gibbsRow_isSupported P γ _) r γ β hβ

/-- From a supersolution, policy iteration stays above the robust value, stays a supersolution,
and decreases monotonically. -/
theorem gibbsPolicyIteration_spec (hγ : 0 < γ) (hβ : β < 1) {v : S → ℝ}
    (hv : ∀ s, robustStep P r γ β v s ≤ v s) (n : ℕ) :
    (∀ s, robustStep P r γ β (gibbsPolicyIteration P r γ β hβ v n) s ≤
        gibbsPolicyIteration P r γ β hβ v n s) ∧
      ∀ s, robustValue P r β hγ hβ s ≤ gibbsPolicyIteration P r γ β hβ v (n + 1) s ∧
        gibbsPolicyIteration P r γ β hβ v (n + 1) s ≤ gibbsPolicyIteration P r γ β hβ v n s := by
  induction n with
  | zero =>
    refine ⟨hv, fun s ↦ ?_⟩
    have h := gibbs_improvement P r β hγ hβ hv s
    exact ⟨h.1, h.2.1.trans (hv s)⟩
  | succ n ih =>
    have hsup : ∀ s, robustStep P r γ β (gibbsPolicyIteration P r γ β hβ v (n + 1)) s ≤
        gibbsPolicyIteration P r γ β hβ v (n + 1) s := fun s ↦
      (gibbs_improvement P r β hγ hβ ih.1 s).2.2
    refine ⟨hsup, fun s ↦ ?_⟩
    have h := gibbs_improvement P r β hγ hβ hsup s
    exact ⟨h.1, h.2.1.trans (hsup s)⟩

/-- Policy iteration converges geometrically to the robust value. -/
theorem norm_gibbsPolicyIteration_sub_le (hγ : 0 < γ) (hβ : β < 1) {v : S → ℝ}
    (hv : ∀ s, robustStep P r γ β v s ≤ v s) (n : ℕ) :
    ‖gibbsPolicyIteration P r γ β hβ v n - robustValue P r β hγ hβ‖ ≤
      (β : ℝ) ^ n * ‖v - robustValue P r β hγ hβ‖ := by
  set V := robustValue P r β hγ hβ
  induction n with
  | zero => simp [gibbsPolicyIteration]
  | succ n ih =>
    have hstep : ‖gibbsPolicyIteration P r γ β hβ v (n + 1) - V‖ ≤
        (β : ℝ) * ‖gibbsPolicyIteration P r γ β hβ v n - V‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
      intro s
      have hsup := (gibbsPolicyIteration_spec P r β hγ hβ hv n).1
      have himp := gibbs_improvement P r β hγ hβ hsup s
      have hlip := abs_robustStep_sub_le P r β hγ (gibbsPolicyIteration P r γ β hβ v n) V s
      rw [congrFun (robustStep_robustValue P r β hγ hβ) s] at hlip
      have hlo : 0 ≤ gibbsPolicyIteration P r γ β hβ v (n + 1) s - V s := by
        change 0 ≤ distortionValue P _ _ r γ β hβ s - V s
        linarith [himp.1]
      have hhi : gibbsPolicyIteration P r γ β hβ v (n + 1) s - V s ≤
          robustStep P r γ β (gibbsPolicyIteration P r γ β hβ v n) s - V s := by
        change distortionValue P _ _ r γ β hβ s - V s ≤ _
        linarith [himp.2.1]
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hlo]
      exact hhi.trans ((le_abs_self _).trans hlip)
    calc ‖gibbsPolicyIteration P r γ β hβ v (n + 1) - V‖
        ≤ (β : ℝ) * ‖gibbsPolicyIteration P r γ β hβ v n - V‖ := hstep
      _ ≤ (β : ℝ) * ((β : ℝ) ^ n * ‖v - V‖) := mul_le_mul_of_nonneg_left ih β.coe_nonneg
      _ = (β : ℝ) ^ (n + 1) * ‖v - V‖ := by ring

end MathEconLib.DynamicProgramming.EntropyPenalizedControl
