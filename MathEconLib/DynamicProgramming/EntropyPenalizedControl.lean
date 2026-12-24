/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.EntropicCertaintyEquivalent
public import MathEconLib.DynamicProgramming.RectangularRobustEvaluation
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy-penalized Bellman control and the distortion premium

A decision maker with reference transition rows `P s` fears misspecification and evaluates a
reward stream by the multiplier (entropy-penalized) Bellman recursion

`V s = r s + β · min_q { E_q V + KL(q ‖ P s) / γ }`,

in which an adversarial nature distorts tomorrow's row and pays `KL / γ` for doing so. The inner
minimum is the entropic certainty equivalent `C_γ(P s, V)` of
`MathEconLib.Decision.EntropicCertaintyEquivalent`, and it is attained at the Gibbs row
`q*ₛ = (P s).tilt (fun a ↦ -γ * V a)`.

This file composes three ingredients that were developed separately: the multiplier operator
built on the entropic certainty equivalent and the support-safe KL divergence, the row
evaluation and comparison certificates of
`MathEconLib.DynamicProgramming.RectangularRobustEvaluation`, and a Neumann-series performance
difference argument for a fixed transition row, proved once at row level and then instantiated.

## The distortion premium

Fix any distortion `q`, a transition row for every state, and evaluate it honestly: charge its
own entropy `KL(qₛ ‖ P s) / γ` on the next-period row and solve the linear recursion. Its value
`J_q` exceeds the robust value `V`, and the excess is exactly

`J_q s - V s = ∑ₜ β^(t+1) · (Q^t g) s`,  `g s = KL(qₛ ‖ q*ₛ) / γ`,

where `Q` is the transport operator of `q` itself. We call this excess the *distortion premium*:
the discounted relative entropy of the rows actually used from the Gibbs rows, transported along
the paths those rows generate. The exponent `t + 1` comes from charging the penalty on the
distortion of the next-period row. If `q` charges an outcome its reference row does not, the
premium is `+∞` at every state that reaches that row (for `β > 0`), reflecting
`FinDist.klDiv = ⊤` off support.

## Main definitions

* `robustStep`: The multiplier Bellman operator `r + β · C_γ(P ·, v)`.
* `robustValue`: Its unique fixed point.
* `gibbsRow`: The Gibbs row of a table, the minimizing distortion.
* `penalizedReward`, `distortionValue`: Honest evaluation of a supported distortion.
* `transport`: The linear transport operator of a row system.
* `gibbsGap`: The per-state relative entropy `KL(qₛ ‖ q*ₛ) / γ`.
* `distortionPremium`: The premium as an `ℝ≥0∞` series, infinite off support.
* `gibbsPolicyIteration`: Evaluate the Gibbs row of the current table, repeatedly.

## Main statements

* `robustStep_contractingWith`: The multiplier operator is a `β`-contraction.
* `penalized_objective_eq`: The one-period Gibbs decomposition of the penalized objective.
* `rowStep_gibbsRow_eq_robustStep`: The Gibbs row attains the multiplier operator.
* `distortionValue_gibbsRow`: Evaluating the Gibbs row of `V` returns `V`.
* `hasSum_rowValue_sub`: Row performance difference, `J_q - v = ∑ₜ βᵗ Qᵗ (T_q v - v)`.
* `hasSum_distortionValue_sub`: The exact distortion-premium identity, its instance at `V`.
* `distortionPremium_eq_ofReal`: For a supported distortion the extended premium is `J_q - V`.
* `distortionPremium_eq_top`: Off support, the premium is infinite on every state that
  reaches the offending row.
* `distortionValue_eq_robustValue_iff`: For `β > 0`, zero premium everywhere holds exactly at the
  Gibbs row of `V`.
* `distortionValue_sub_le`, `le_distortionValue_sub`: Two-sided entropy-cost certificate.
* `gibbs_improvement`, `gibbsPolicyIteration_spec`, `norm_gibbsPolicyIteration_sub_le`:
  Monotone policy improvement with geometric convergence.

## References

* L. P. Hansen and T. J. Sargent, *Robustness*, Princeton University Press, 2008, Ch. 2–3
  (multiplier preferences and the exponential-tilt worst case).
* P. Whittle, *Risk-Sensitive Optimal Control*, Wiley, 1990.
* E. Todorov, "Linearly-solvable Markov decision problems", *NeurIPS* 2006.
* S. M. Kakade and J. Langford, "Approximately optimal approximate reinforcement learning",
  *ICML* 2002 (the performance-difference form).

The theorems are classical in content; the file records a verified composition of existing
library interfaces, not a new economic result.

## Tags

robust control, multiplier preferences, entropy, KL divergence, Gibbs, soft Bellman, policy
improvement, performance difference
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Decision NNReal Filter
open scoped ENNReal

namespace MathEconLib.DynamicProgramming.EntropyPenalizedControl

open RectangularRobustEvaluation

variable {S : Type*} [Fintype S]

/-! ### Two facts about the entropic certainty equivalent -/

/-- For `γ > 0`, the entropic certainty equivalent is monotone in the payoff vector. -/
theorem entropicCE_mono {γ : ℝ} (hγ : 0 < γ) (d : FinDist S) {x y : S → ℝ}
    (h : ∀ a, x a ≤ y a) : entropicCE γ d x ≤ entropicCE γ d y := by
  have hle := entropicCE_le_variational hγ (FinDist.support_tilt_subset d (fun a ↦ -γ * y a)) x
  have hexp := FinDist.expect_mono (d.tilt fun a ↦ -γ * y a) x y h
  rw [entropicCE_eq_tilt_objective hγ d y]
  linarith

/-- For `γ > 0`, the entropic certainty equivalent is `1`-Lipschitz in the sup norm. -/
theorem abs_entropicCE_sub_le {γ : ℝ} (hγ : 0 < γ) (d : FinDist S) (x y : S → ℝ) :
    |entropicCE γ d x - entropicCE γ d y| ≤ ‖x - y‖ := by
  have hpt (a : S) : |x a - y a| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) a
  have hxy : entropicCE γ d x ≤ entropicCE γ d y + ‖x - y‖ := by
    rw [← entropicCE_add_const hγ.ne' d y ‖x - y‖]
    exact entropicCE_mono hγ d fun a ↦ by linarith [(abs_le.mp (hpt a)).2]
  have hyx : entropicCE γ d y ≤ entropicCE γ d x + ‖x - y‖ := by
    rw [← entropicCE_add_const hγ.ne' d x ‖x - y‖]
    exact entropicCE_mono hγ d fun a ↦ by linarith [(abs_le.mp (hpt a)).1]
  rw [abs_le]
  constructor <;> linarith

/-! ### The multiplier Bellman operator -/

/-- The multiplier (entropy-penalized) Bellman operator `r s + β · C_γ(P s, v)`. By the
Donsker–Varadhan identity `C_γ(P s, v) = min_q E_q v + KL(q ‖ P s) / γ`. -/
def robustStep (P : S → FinDist S) (r : S → ℝ) (γ : ℝ) (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ :=
  r s + (β : ℝ) * entropicCE γ (P s) v

variable (P : S → FinDist S) (r : S → ℝ) {γ : ℝ} (β : ℝ≥0)

/-- The multiplier operator is monotone. -/
theorem robustStep_mono (hγ : 0 < γ) {v w : S → ℝ} (h : ∀ s, v s ≤ w s) (s : S) :
    robustStep P r γ β v s ≤ robustStep P r γ β w s := by
  unfold robustStep
  have := mul_le_mul_of_nonneg_left (entropicCE_mono hγ (P s) h) β.coe_nonneg
  linarith

/-- Pointwise Lipschitz bound with constant `β`. -/
theorem abs_robustStep_sub_le (hγ : 0 < γ) (v w : S → ℝ) (s : S) :
    |robustStep P r γ β v s - robustStep P r γ β w s| ≤ (β : ℝ) * ‖v - w‖ := by
  have hdiff : robustStep P r γ β v s - robustStep P r γ β w s =
      (β : ℝ) * (entropicCE γ (P s) v - entropicCE γ (P s) w) := by
    unfold robustStep
    ring
  rw [hdiff, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_entropicCE_sub_le hγ (P s) v w) β.coe_nonneg

/-- Sup-norm Lipschitz bound with constant `β`. -/
theorem norm_robustStep_sub_le (hγ : 0 < γ) (v w : S → ℝ) :
    ‖robustStep P r γ β v - robustStep P r γ β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Real.norm_eq_abs]
  exact abs_robustStep_sub_le P r β hγ v w s

/-- The multiplier operator is a contraction for a discount below one. -/
theorem robustStep_contractingWith (hγ : 0 < γ) (hβ : β < 1) :
    ContractingWith β (robustStep P r γ β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using norm_robustStep_sub_le P r β hγ v w⟩

/-- The robust value: the unique fixed point of the multiplier operator. -/
def robustValue (hγ : 0 < γ) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (robustStep P r γ β) (robustStep_contractingWith P r β hγ hβ)

theorem robustStep_robustValue (hγ : 0 < γ) (hβ : β < 1) :
    robustStep P r γ β (robustValue P r β hγ hβ) = robustValue P r β hγ hβ :=
  (robustStep_contractingWith P r β hγ hβ).fixedPoint_isFixedPt

theorem eq_robustValue (hγ : 0 < γ) (hβ : β < 1) {v : S → ℝ}
    (hv : robustStep P r γ β v = v) : v = robustValue P r β hγ hβ :=
  (robustStep_contractingWith P r β hγ hβ).fixedPoint_unique hv

/-! ### Row evaluation -/

/-- A fixed-row update is a pointwise `β`-Lipschitz map. -/
theorem abs_rowStep_sub_le (q : S → FinDist S) (ρ : S → ℝ) (v w : S → ℝ) (s : S) :
    |rowStep q ρ (β : ℝ) v s - rowStep q ρ (β : ℝ) w s| ≤ (β : ℝ) * ‖v - w‖ := by
  have h := FinDist.abs_expect_sub_le_of_forall (q s) v w (C := ‖v - w‖)
    (fun a ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) a)
  have hdiff : rowStep q ρ (β : ℝ) v s - rowStep q ρ (β : ℝ) w s =
      (β : ℝ) * ((q s).expect v - (q s).expect w) := by
    unfold rowStep
    ring
  rw [hdiff, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left h β.coe_nonneg

/-- A fixed-row update contracts for a discount below one. -/
theorem rowStep_contractingWith (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) :
    ContractingWith β (rowStep q ρ (β : ℝ)) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    rw [dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
    intro s
    rw [Real.norm_eq_abs]
    exact abs_rowStep_sub_le β q ρ v w s⟩

/-- The exact discounted value of the fixed rows `q` with rewards `ρ`. -/
def rowValue (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (rowStep q ρ (β : ℝ)) (rowStep_contractingWith β q ρ hβ)

theorem rowStep_rowValue (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) (s : S) :
    rowStep q ρ (β : ℝ) (rowValue β q ρ hβ) s = rowValue β q ρ hβ s :=
  congrFun (rowStep_contractingWith β q ρ hβ).fixedPoint_isFixedPt s

theorem eq_rowValue (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) {v : S → ℝ}
    (hv : rowStep q ρ (β : ℝ) v = v) : v = rowValue β q ρ hβ :=
  (rowStep_contractingWith β q ρ hβ).fixedPoint_unique hv

/-! ### Gibbs rows and supported distortions -/

/-- The Gibbs row of the table `v`: the reference row exponentially tilted by `-γ v`. -/
def gibbsRow (P : S → FinDist S) (γ : ℝ) (v : S → ℝ) (s : S) : FinDist S :=
  (P s).tilt fun a ↦ -γ * v a

/-- A distortion is supported when each of its rows is absolutely continuous with respect to the
reference row. Exactly these distortions have finite entropy cost. -/
def IsSupported (P q : S → FinDist S) : Prop :=
  ∀ s, (q s).support ⊆ (P s).support

theorem gibbsRow_isSupported (γ : ℝ) (v : S → ℝ) : IsSupported P (gibbsRow P γ v) :=
  fun s ↦ FinDist.support_tilt_subset (P s) _

/-- Honest reward of a supported distortion: the flow reward plus the discounted entropy charged
on the next-period row. -/
def penalizedReward (q : S → FinDist S) (hq : IsSupported P q) (r : S → ℝ) (γ : ℝ) (β : ℝ≥0)
    (s : S) : ℝ :=
  r s + (β : ℝ) * (FinDist.klDivReal (q s) (P s) (hq s) / γ)

/-- The exact discounted value of a supported distortion, entropy included. -/
def distortionValue (q : S → FinDist S) (hq : IsSupported P q) (r : S → ℝ) (γ : ℝ) (β : ℝ≥0)
    (hβ : β < 1) : S → ℝ :=
  rowValue β q (penalizedReward P q hq r γ β) hβ

/-- The per-state Gibbs gap `KL(qₛ ‖ q*ₛ) / γ` of a supported distortion against the Gibbs rows of
the table `v`. -/
def gibbsGap (q : S → FinDist S) (hq : IsSupported P q) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  FinDist.klDivReal (q s) (gibbsRow P γ v s) (FinDist.support_subset_tilt (hq s) _) / γ

theorem gibbsGap_nonneg (hγ : 0 < γ) (q : S → FinDist S) (hq : IsSupported P q) (v : S → ℝ)
    (s : S) : 0 ≤ gibbsGap P q hq γ v s :=
  div_nonneg (FinDist.klDivReal_nonneg _ _ _) hγ.le

/-- The Gibbs gap vanishes exactly at the Gibbs row. -/
theorem gibbsGap_eq_zero_iff (hγ : 0 < γ) (q : S → FinDist S) (hq : IsSupported P q)
    (v : S → ℝ) (s : S) : gibbsGap P q hq γ v s = 0 ↔ q s = gibbsRow P γ v s := by
  unfold gibbsGap
  rw [div_eq_zero_iff, or_iff_left hγ.ne']
  exact FinDist.klDivReal_eq_zero_iff _ _ _

/-- **One-period Gibbs decomposition.** For every posterior supported on the prior, the
penalized objective is the entropic certainty equivalent plus the scaled divergence from the
Gibbs optimizer. -/
theorem penalized_objective_eq (hγ : 0 < γ) {q d : FinDist S} (hq : q.support ⊆ d.support)
    (v : S → ℝ) :
    q.expect v + FinDist.klDivReal q d hq / γ =
      entropicCE γ d v +
        FinDist.klDivReal q (d.tilt fun a ↦ -γ * v a) (FinDist.support_subset_tilt hq _) / γ := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have htilt := FinDist.klDivReal_tilt hq (fun a ↦ -γ * v a)
  have hexpect : q.expect (fun a ↦ -γ * v a) = -γ * q.expect v := by
    simp [FinDist.expect, Finset.mul_sum, mul_left_comm, smul_eq_mul]
  have hCE : γ * entropicCE γ d v = -Real.log (d.expect fun a ↦ Real.exp (-γ * v a)) := by
    rw [entropicCE, mul_div_cancel₀ _ hγ0]
  refine mul_left_cancel₀ hγ0 ?_
  rw [mul_add, mul_add, mul_div_cancel₀ _ hγ0, mul_div_cancel₀ _ hγ0, hCE, htilt, hexpect]
  ring

/-- Evaluating any supported distortion for one period overshoots the multiplier operator by
exactly the discounted Gibbs gap. -/
theorem rowStep_sub_robustStep (hγ : 0 < γ) (q : S → FinDist S) (hq : IsSupported P q)
    (v : S → ℝ) (s : S) :
    rowStep q (penalizedReward P q hq r γ β) (β : ℝ) v s - robustStep P r γ β v s =
      (β : ℝ) * gibbsGap P q hq γ v s := by
  have h := penalized_objective_eq hγ (hq s) v
  unfold rowStep penalizedReward robustStep gibbsGap gibbsRow
  linear_combination (β : ℝ) * h

/-- Every supported distortion dominates the multiplier operator. -/
theorem robustStep_le_rowStep (hγ : 0 < γ) (q : S → FinDist S) (hq : IsSupported P q)
    (v : S → ℝ) (s : S) :
    robustStep P r γ β v s ≤ rowStep q (penalizedReward P q hq r γ β) (β : ℝ) v s := by
  have h := rowStep_sub_robustStep P r β hγ q hq v s
  have := mul_nonneg β.coe_nonneg (gibbsGap_nonneg P hγ q hq v s)
  linarith

/-- **Attainment.** The Gibbs row of `v` attains the multiplier operator at `v`. -/
theorem rowStep_gibbsRow_eq_robustStep (hγ : 0 < γ) (v : S → ℝ) (s : S) :
    rowStep (gibbsRow P γ v) (penalizedReward P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) r γ β)
      (β : ℝ) v s = robustStep P r γ β v s := by
  have h := rowStep_sub_robustStep P r β hγ (gibbsRow P γ v) (gibbsRow_isSupported P γ v) v s
  have h0 : gibbsGap P (gibbsRow P γ v) (gibbsRow_isSupported P γ v) γ v s = 0 :=
    (gibbsGap_eq_zero_iff P hγ _ _ v s).2 rfl
  rw [h0, mul_zero] at h
  linarith

/-- Evaluating the Gibbs row of the robust value returns the robust value. -/
theorem distortionValue_gibbsRow (hγ : 0 < γ) (hβ : β < 1) :
    distortionValue P (gibbsRow P γ (robustValue P r β hγ hβ))
      (gibbsRow_isSupported P γ _) r γ β hβ = robustValue P r β hγ hβ := by
  symm
  apply eq_rowValue
  funext s
  rw [rowStep_gibbsRow_eq_robustStep P r β hγ, robustStep_robustValue]

/-- Every supported distortion is worth at least the robust value (#166's upper certificate). -/
theorem robustValue_le_distortionValue (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    robustValue P r β hγ hβ s ≤ distortionValue P q hq r γ β hβ s :=
  evaluation_upper (robustStep P r γ β) q (penalizedReward P q hq r γ β) β.coe_nonneg hβ
    (robustStep_le_rowStep P r β hγ q hq)
    (fun s ↦ congrFun (robustStep_robustValue P r β hγ hβ) s)
    (rowStep_rowValue β q _ hβ) s

/-- The one-step gap transport of #166 with the Gibbs gap as defect. -/
theorem distortionValue_sub_eq (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s =
      (β : ℝ) * ((q s).expect (distortionValue P q hq r γ β hβ - robustValue P r β hγ hβ) +
        gibbsGap P q hq γ (robustValue P r β hγ hβ) s) := by
  refine evaluation_gap_transport q (penalizedReward P q hq r γ β) (β : ℝ)
    (rowStep_rowValue β q _ hβ) (fun t ↦ ?_) s
  have h := rowStep_sub_robustStep P r β hγ q hq (robustValue P r β hγ hβ) t
  rw [congrFun (robustStep_robustValue P r β hγ hβ) t] at h
  exact h

/-! ### Transport and the exact distortion-premium identity -/

/-- The transport operator of a row system: `(Q w) s = E_{q s} w`. -/
def transport (q : S → FinDist S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun w s := (q s).expect w
  map_add' u w := funext fun s ↦ FinDist.expect_add (q s) u w
  map_smul' c w := funext fun s ↦ FinDist.expect_smul (q s) c w

private theorem end_mul_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f g : Module.End ℝ M) (w : M) :
    (f * g) w = f (g w) :=
  rfl

theorem transport_apply (q : S → FinDist S) (w : S → ℝ) (s : S) :
    transport q w s = (q s).expect w :=
  rfl

/-- Transport is nonexpansive in the sup norm. -/
theorem norm_transport_le (q : S → FinDist S) (w : S → ℝ) : ‖transport q w‖ ≤ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
  intro s
  rw [Real.norm_eq_abs, transport_apply]
  have h := FinDist.abs_expect_sub_le_of_forall (q s) w (fun _ ↦ 0) (C := ‖w‖)
    (fun a ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm w a)
  simpa [FinDist.expect_const] using h

theorem norm_transport_pow_le (q : S → FinDist S) (n : ℕ) (w : S → ℝ) :
    ‖(transport q ^ n) w‖ ≤ ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', end_mul_apply]
    exact (norm_transport_le q _).trans ih

theorem abs_transport_pow_apply_le (q : S → FinDist S) (n : ℕ) (w : S → ℝ) (s : S) :
    |(transport q ^ n) w s| ≤ ‖w‖ :=
  le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ s) (norm_transport_pow_le q n w)

/-- Transport preserves nonnegativity. -/
theorem transport_pow_nonneg (q : S → FinDist S) (n : ℕ) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (s : S) : 0 ≤ (transport q ^ n) w s := by
  induction n generalizing s with
  | zero => simpa using hw s
  | succ n ih =>
    rw [pow_succ', end_mul_apply, transport_apply]
    exact FinDist.expect_nonneg _ _ ih

theorem summable_transport_series (hβ : β < 1) (q : S → FinDist S) (w : S → ℝ) (s : S) :
    Summable fun t : ℕ ↦ (β : ℝ) ^ (t + 1) * (transport q ^ t) w s := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ ‖w‖ * (β : ℝ) ^ (t + 1)) ?_ ?_
  · exact ((summable_geometric_of_lt_one β.coe_nonneg (by exact_mod_cast hβ)).mul_left
      ((β : ℝ) * ‖w‖)).congr fun t ↦ by ring
  · intro t
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg β.coe_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_transport_pow_apply_le q t w s)
      (pow_nonneg β.coe_nonneg _)

/-- Summability of the undelayed transported series. -/
theorem summable_transport_series_zero (hβ : β < 1) (q : S → FinDist S) (w : S → ℝ) (s : S) :
    Summable fun t : ℕ ↦ (β : ℝ) ^ t * (transport q ^ t) w s := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ ‖w‖ * (β : ℝ) ^ t) ?_ ?_
  · exact (summable_geometric_of_lt_one β.coe_nonneg (by exact_mod_cast hβ)).mul_left ‖w‖
  · intro t
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg β.coe_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_transport_pow_apply_le q t w s)
      (pow_nonneg β.coe_nonneg _)

/-- Finite unrolling of the row performance-difference recursion. -/
theorem rowValue_sub_eq_partial (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) (v : S → ℝ)
    (n : ℕ) (s : S) :
    rowValue β q ρ hβ s - v s =
      ∑ t ∈ Finset.range n, (β : ℝ) ^ t *
          (transport q ^ t) (fun u ↦ rowStep q ρ (β : ℝ) v u - v u) s +
        (β : ℝ) ^ n * (transport q ^ n) (rowValue β q ρ hβ - v) s := by
  set D := rowValue β q ρ hβ - v with hDdef
  set δ : S → ℝ := fun u ↦ rowStep q ρ (β : ℝ) v u - v u
  have hD : D = (β : ℝ) • transport q D + δ := by
    funext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, transport_apply, D, δ, Pi.sub_apply]
    have hJ := rowStep_rowValue β q ρ hβ t
    have hlin := congrFun (map_sub (transport q) (rowValue β q ρ hβ) v) t
    simp only [transport_apply, Pi.sub_apply] at hlin
    simp only [rowStep] at hJ ⊢
    rw [hlin]
    linarith
  induction n with
  | zero => simp [hDdef]
  | succ n ih =>
    have hstep : (transport q ^ n) D s =
        (β : ℝ) * (transport q ^ (n + 1)) D s + (transport q ^ n) δ s := by
      conv_lhs => rw [hD]
      rw [map_add, map_smul, pow_succ, end_mul_apply]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [ih, Finset.sum_range_succ, hstep, pow_succ]
    ring

/-- **Row performance difference.** For any table `v`, the value of a row system exceeds `v` by
the one-step residual `T_q v - v` transported along the rows:
`J_q s - v s = ∑ₜ βᵗ · (Qᵗ (T_q v - v)) s`. This is the row-level form of the performance
difference identity; the distortion premium below is its instance at the robust value. -/
theorem hasSum_rowValue_sub (q : S → FinDist S) (ρ : S → ℝ) (hβ : β < 1) (v : S → ℝ) (s : S) :
    HasSum (fun t : ℕ ↦ (β : ℝ) ^ t *
        (transport q ^ t) (fun u ↦ rowStep q ρ (β : ℝ) v u - v u) s)
      (rowValue β q ρ hβ s - v s) := by
  set D := rowValue β q ρ hβ - v
  apply (Summable.hasSum_iff_tendsto_nat (summable_transport_series_zero β hβ q _ s)).mpr
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hrem : Tendsto (fun n : ℕ ↦ (β : ℝ) ^ n * (transport q ^ n) D s) atTop (nhds 0) := by
    have hgeo : Tendsto (fun n : ℕ ↦ (β : ℝ) ^ n * ‖D‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one β.coe_nonneg hβ1).mul_const ‖D‖
    refine squeeze_zero_norm (fun n ↦ ?_) hgeo
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg β.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_transport_pow_apply_le q n D s)
      (pow_nonneg β.coe_nonneg _)
  have hpartial : (fun n : ℕ ↦ ∑ t ∈ Finset.range n, (β : ℝ) ^ t *
      (transport q ^ t) (fun u ↦ rowStep q ρ (β : ℝ) v u - v u) s) =
      fun n : ℕ ↦ D s - (β : ℝ) ^ n * (transport q ^ n) D s := by
    funext n
    have h := rowValue_sub_eq_partial β q ρ hβ v n s
    simp only [D, Pi.sub_apply] at h ⊢
    linarith
  rw [hpartial]
  simpa [D] using (tendsto_const_nhds (x := D s)).sub hrem

/-- **The exact distortion-premium identity.** The value of a supported distortion exceeds the
robust value by the discounted Gibbs gap, transported along the distortion's own rows:

`J_q s - V s = ∑ₜ β^(t+1) · (Q^t (KL(q ‖ q*) / γ)) s`. -/
theorem hasSum_distortionValue_sub (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    HasSum (fun t : ℕ ↦ (β : ℝ) ^ (t + 1) *
        (transport q ^ t) (gibbsGap P q hq γ (robustValue P r β hγ hβ)) s)
      (distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s) := by
  set V := robustValue P r β hγ hβ
  set g := gibbsGap P q hq γ V
  have h := hasSum_rowValue_sub β q (penalizedReward P q hq r γ β) hβ V s
  have hδ : (fun u ↦ rowStep q (penalizedReward P q hq r γ β) (β : ℝ) V u - V u) =
      (β : ℝ) • g := by
    funext u
    have hu := rowStep_sub_robustStep P r β hγ q hq V u
    rw [congrFun (robustStep_robustValue P r β hγ hβ) u] at hu
    simpa only [Pi.smul_apply, smul_eq_mul] using hu
  rw [hδ] at h
  convert h using 1
  · funext t
    rw [map_smul, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring
  · rfl

theorem distortionValue_sub_eq_tsum (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s =
      ∑' t : ℕ, (β : ℝ) ^ (t + 1) *
        (transport q ^ t) (gibbsGap P q hq γ (robustValue P r β hγ hβ)) s :=
  (hasSum_distortionValue_sub P r β hγ hβ q hq s).tsum_eq.symm

/-! ### Two-sided entropy-cost certificate -/

/-- Lower certificate: the premium is at least the discounted gap of the first row. -/
theorem le_distortionValue_sub (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) (s : S) :
    (β : ℝ) * gibbsGap P q hq γ (robustValue P r β hγ hβ) s ≤
      distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s := by
  rw [distortionValue_sub_eq P r β hγ hβ q hq s]
  have hnn : 0 ≤ (q s).expect (distortionValue P q hq r γ β hβ - robustValue P r β hγ hβ) :=
    FinDist.expect_nonneg _ _ fun t ↦
      sub_nonneg.mpr (robustValue_le_distortionValue P r β hγ hβ q hq t)
  have := mul_nonneg β.coe_nonneg hnn
  nlinarith

/-- Upper certificate: a uniform bound `M` on the Gibbs gap bounds the premium by
`β M / (1 - β)` (#166's comparison principle). -/
theorem distortionValue_sub_le (hγ : 0 < γ) (hβ : β < 1) (q : S → FinDist S)
    (hq : IsSupported P q) {M : ℝ} (hM : ∀ s, gibbsGap P q hq γ (robustValue P r β hγ hβ) s ≤ M)
    (s : S) :
    distortionValue P q hq r γ β hβ s - robustValue P r β hγ hβ s ≤
      (β : ℝ) * M / (1 - (β : ℝ)) := by
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ1
  set c := (β : ℝ) * M / (1 - (β : ℝ)) with hc
  have hcfix : (β : ℝ) * M + (β : ℝ) * c = c := by
    rw [hc]
    field_simp
    ring
  set V := robustValue P r β hγ hβ
  have hsuper : ∀ t, rowStep q (penalizedReward P q hq r γ β) (β : ℝ) (fun u ↦ V u + c) t ≤
      V t + c := by
    intro t
    have hshift : rowStep q (penalizedReward P q hq r γ β) (β : ℝ) (fun u ↦ V u + c) t =
        rowStep q (penalizedReward P q hq r γ β) (β : ℝ) V t + (β : ℝ) * c := by
      unfold rowStep
      have : (q t).expect (fun u ↦ V u + c) = (q t).expect V + c := by
        rw [show (fun u ↦ V u + c) = fun u ↦ c + V u from funext fun u ↦ add_comm _ _,
          FinDist.expect_const_add]
        ring
      rw [this]
      ring
    have hgap := rowStep_sub_robustStep P r β hγ q hq V t
    rw [congrFun (robustStep_robustValue P r β hγ hβ) t] at hgap
    have hb := mul_le_mul_of_nonneg_left (hM t) β.coe_nonneg
    rw [hshift]
    linarith
  have hcmp := rowStep_comparison q (penalizedReward P q hq r γ β) β.coe_nonneg hβ1
    (fun t ↦ (rowStep_rowValue β q _ hβ t).symm.le) hsuper s
  change distortionValue P q hq r γ β hβ s ≤ V s + c at hcmp
  linarith

/-- For `β > 0`, a supported distortion achieves the robust value at every state exactly when
it is the Gibbs row of the robust value. -/
theorem distortionValue_eq_robustValue_iff (hγ : 0 < γ) (hβ : β < 1) (hβ0 : 0 < β)
    (q : S → FinDist S) (hq : IsSupported P q) :
    distortionValue P q hq r γ β hβ = robustValue P r β hγ hβ ↔
      q = gibbsRow P γ (robustValue P r β hγ hβ) := by
  constructor
  · intro h
    funext s
    have hgap := distortionValue_sub_eq P r β hγ hβ q hq s
    rw [h, sub_self, sub_self] at hgap
    have he : (q s).expect (0 : S → ℝ) = 0 := FinDist.expect_const (q s) 0
    rw [he, zero_add] at hgap
    have hβr : (β : ℝ) ≠ 0 := by exact_mod_cast hβ0.ne'
    have h0 : gibbsGap P q hq γ (robustValue P r β hγ hβ) s = 0 := by
      have := (mul_eq_zero.mp hgap.symm).resolve_left hβr
      simpa using this
    exact (gibbsGap_eq_zero_iff P hγ q hq _ s).1 h0
  · rintro rfl
    exact distortionValue_gibbsRow P r β hγ hβ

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
    rw [Function.iterate_succ_apply', pow_succ', end_mul_apply, transport_apply,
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
