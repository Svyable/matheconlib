/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
public import MathEconLib.GameTheory.Strategic.StochasticContinuation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Discounted values of finite zero-sum stochastic games

The per-state finite minimax value defines the Shapley operator. It contracts in
the sup norm by the discount factor and has a unique fixed point. A stationary
saddle profile certifies the infinite discounted value against time- and
state-dependent independent mixtures. No space of complete histories is introduced.

One-step certificates with error ε give payoff error at most ε / (1 - β).
The scalar loss bound is sharp for constant per-period error.

Reference: Lloyd S. Shapley, *Stochastic Games*, PNAS 39 (1953), 1095–1100.
https://doi.org/10.1073/pnas.39.10.1095
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.ShapleyTrace

/-- Iteration of the one-step reward inequality. The input sequence can come
from arbitrary history-dependent opponents; this algebra needs no policy type. -/
theorem finite_horizon_certificate (β : ℝ) (hβ : 0 ≤ β) (r W : ℕ → ℝ)
    (h : ∀ t, W t ≤ r t + β * W (t + 1)) (n : ℕ) :
    W 0 ≤ (∑ t ∈ Finset.range n, β ^ t * r t) + β ^ n * W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hn := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hβ n)
    linarith only [ih, hn, mul_add (β ^ n) (r n) (β * W (n + 1)),
      mul_assoc (β ^ n) β (W (n + 1))]

/-- The upper guarantee is the dual certificate, with no separate induction. -/
theorem finite_horizon_upper (β : ℝ) (hβ : 0 ≤ β) (r W : ℕ → ℝ)
    (h : ∀ t, r t + β * W (t + 1) ≤ W t) (n : ℕ) :
    (∑ t ∈ Finset.range n, β ^ t * r t) + β ^ n * W n ≤ W 0 := by
  have h' : ∀ t, -W t ≤ -r t + β * -W (t + 1) := by
    intro t
    rw [mul_neg]
    linarith only [h t]
  have q := finite_horizon_certificate β hβ (fun t => -r t) (fun t => -W t) h' n
  simp only [mul_neg, Finset.sum_neg_distrib] at q
  linarith only [q]


open Filter Topology

/-- Along any bounded expected-value trace, one-step certificates give an
infinite-horizon payoff guarantee. No restriction to stationary opponent traces. -/
theorem infinite_horizon_certificate (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (r W : ℕ → ℝ) {C D : ℝ} (hr : ∀ t, |r t| ≤ C) (hW : ∀ t, |W t| ≤ D)
    (h : ∀ t, W t ≤ r t + β * W (t + 1)) :
    W 0 ≤ ∑' t, β ^ t * r t := by
  have hp : Tendsto (fun t : ℕ => β ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ₁
  have hg : Summable (fun t : ℕ => β ^ t * C) :=
    (hasSum_geometric_of_lt_one hβ hβ₁).summable.mul_right C
  have hf : Summable (fun t : ℕ => β ^ t * r t) := by
    apply Summable.of_norm_bounded hg
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ t)]
    exact mul_le_mul_of_nonneg_left (hr t) (pow_nonneg hβ t)
  have htail : Tendsto (fun t : ℕ => β ^ t * W t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t : ℕ => β ^ t * D) (fun t => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ t)]
      exact mul_le_mul_of_nonneg_left (hW t) (pow_nonneg hβ t)
    · simpa only [zero_mul] using hp.mul_const D
  have hlim : Tendsto
      (fun n : ℕ => (∑ t ∈ Finset.range n, β ^ t * r t) + β ^ n * W n)
      atTop (𝓝 (∑' t, β ^ t * r t)) := by
    simpa only [add_zero] using hf.hasSum.tendsto_sum_nat.add htail
  exact ge_of_tendsto' hlim (finite_horizon_certificate β hβ r W h)

/-- Dual infinite-horizon certificate from the other player's step bound. -/
theorem infinite_horizon_upper (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (r W : ℕ → ℝ) {C D : ℝ} (hr : ∀ t, |r t| ≤ C) (hW : ∀ t, |W t| ≤ D)
    (h : ∀ t, r t + β * W (t + 1) ≤ W t) :
    (∑' t, β ^ t * r t) ≤ W 0 := by
  have h' : ∀ t, -W t ≤ -r t + β * -W (t + 1) := by
    intro t
    rw [mul_neg]
    linarith only [h t]
  have q := infinite_horizon_certificate β hβ hβ₁ (fun t => -r t) (fun t => -W t)
    (fun t => by simpa only [abs_neg] using hr t)
    (fun t => by simpa only [abs_neg] using hW t) h'
  simp only [mul_neg, tsum_neg] at q
  linarith only [q]


/-- An error at most `ε` in each lower step costs at most `ε / (1 - β)` in total. -/
theorem discounted_error_lower (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (r W : ℕ → ℝ) {C D ε : ℝ} (hr : ∀ t, |r t| ≤ C) (hW : ∀ t, |W t| ≤ D)
    (h : ∀ t, W t ≤ r t + β * W (t + 1) + ε) :
    W 0 - ε / (1 - β) ≤ ∑' t, β ^ t * r t := by
  let b := ε / (1 - β)
  have hb : (1 - β) * b = ε := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (by linarith : 1 - β ≠ 0)]
  apply infinite_horizon_certificate β hβ hβ₁ r (fun t => W t - b) hr
    (D := D + |b|)
  · intro t
    refine (abs_sub _ _).trans ?_; linarith only [hW t]
  · intro t
    rw [mul_sub]
    nlinarith only [h t, hb]

/-- The upper error guarantee is obtained by sign reversal. -/
theorem discounted_error_upper (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (r W : ℕ → ℝ) {C D ε : ℝ} (hr : ∀ t, |r t| ≤ C) (hW : ∀ t, |W t| ≤ D)
    (h : ∀ t, r t + β * W (t + 1) ≤ W t + ε) :
    (∑' t, β ^ t * r t) ≤ W 0 + ε / (1 - β) := by
  have h' : ∀ t, -W t ≤ -r t + β * -W (t + 1) + ε := by
    intro t
    rw [mul_neg]
    linarith only [h t]
  have z := discounted_error_lower β hβ hβ₁ (fun t => -r t) (fun t => -W t)
    (fun t => by simpa only [abs_neg] using hr t)
    (fun t => by simpa only [abs_neg] using hW t) h'
  simp only [mul_neg, tsum_neg] at z
  linarith only [z]

/-- Constant per-period error attains the amplification factor. -/
theorem discounted_error_sharp (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1) (ε : ℝ) :
    (∑' t : ℕ, β ^ t * ε) = ε / (1 - β) := by
  simpa only [div_eq_mul_inv, mul_comm ε] using
    ((hasSum_geometric_of_lt_one hβ hβ₁).mul_right ε).tsum_eq

#print axioms discounted_error_sharp
#print axioms discounted_error_lower
#print axioms discounted_error_upper
#print axioms infinite_horizon_certificate
#print axioms infinite_horizon_upper
end MathEconLib.GameTheory.ShapleyTrace


namespace MathEconLib.GameTheory.StrategicGame
open MathEconLib.Probability
open scoped BigOperators

variable {S : Type*} [Fintype S] {A : S → Fin 2 → Type*}
variable [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (r : ∀ s, (∀ i, A s i) → ℝ)

/-- The finite zero-sum stage game with discounted continuation payoff. -/
def continuationGame (β : NNReal) (v : S → ℝ) (s : S) :
    StrategicGame (Fin 2) (A s) ℝ where
  payoff i a := if i = 0 then r s a + (β : ℝ) * (P s a).expect v
    else -(r s a + (β : ℝ) * (P s a).expect v)

/-- The common minimax value of the discounted one-step game at each state. -/
def shapley (β : NNReal) (v : S → ℝ) (s : S) : ℝ :=
  ⨆ σ : FiniteMixedStrategy (A s), ⨅ τ : FinDist (A s 1),
    (continuationGame P r β v s).finiteExpectedPayoff 0 (Function.update σ 1 τ)

variable [∀ s i, Nonempty (A s i)]

/-- Uniform continuation perturbations remain discounted after minimax. -/
theorem norm_shapley_sub_le (β : NNReal) (u v : S → ℝ) :
    ‖shapley P r β u - shapley P r β v‖ ≤ (β : ℝ) * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold shapley
  apply (continuationGame P r β u s).abs_iSup_iInf_finiteExpectedPayoff_sub_le_of_forall
    (continuationGame P r β v s)
  intro a
  change |(r s a + (β : ℝ) * (P s a).expect u) -
    (r s a + (β : ℝ) * (P s a).expect v)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  apply (P s a).abs_expect_sub_le_of_forall
  intro t
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) t

theorem shapley_contractingWith (β : NNReal) (hβ : β < 1) :
    ContractingWith β (shapley P r β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [dist_eq_norm] using norm_shapley_sub_le P r β u v⟩

/-- Existence and uniqueness of the discounted recursive value. -/
theorem existsUnique_shapley_fixed (β : NNReal) (hβ : β < 1) :
    ∃! v : S → ℝ, shapley P r β v = v := by
  let hc := shapley_contractingWith P r β hβ
  exact ⟨ContractingWith.fixedPoint (shapley P r β) hc, hc.fixedPoint_isFixedPt,
    fun _ hv => hc.fixedPoint_unique hv⟩

/-- An approximate recursive value has a certified sup-norm error bound. -/
theorem norm_sub_shapleyFixedPoint_le (β : NNReal) (hβ : β < 1) (v : S → ℝ) :
    ‖v - ContractingWith.fixedPoint (shapley P r β) (shapley_contractingWith P r β hβ)‖ ≤
      ‖v - shapley P r β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm] using (shapley_contractingWith P r β hβ).dist_fixedPoint_le v

/-- A recursive fixed point admits a stationary profile of one-step saddle certificates. -/
theorem exists_stationary_shapley_saddle (β : NNReal)
    {v : S → ℝ} (hv : shapley P r β v = v) :
    ∃ σ : ∀ s, FiniteMixedStrategy (A s), ∀ s,
      (∀ τ : FinDist (A s 0),
        (continuationGame P r β v s).finiteExpectedPayoff 0 (Function.update (σ s) 0 τ) ≤ v s) ∧
      ∀ τ : FinDist (A s 1),
        v s ≤ (continuationGame P r β v s).finiteExpectedPayoff 0 (Function.update (σ s) 1 τ) := by
  classical
  let G := continuationGame P r β v
  choose σ h0 h1 using fun s => (G s).exists_saddlePoint_finiteExpectedPayoff
  refine ⟨σ, fun s => ?_⟩
  have hval : v s = (G s).finiteExpectedPayoff 0 (σ s) := by
    rw [← congrFun hv s]
    exact (G s).iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint (h0 s) (h1 s)
  rw [hval]
  exact ⟨h0 s, h1 s⟩

#print axioms norm_shapley_sub_le
#print axioms existsUnique_shapley_fixed
#print axioms norm_sub_shapleyFixedPoint_le
#print axioms exists_stationary_shapley_saddle

end MathEconLib.GameTheory.StrategicGame

namespace MathEconLib.GameTheory.StrategicGame
open MathEconLib.Probability
open scoped BigOperators

variable {S : Type*} [Fintype S] {A : S → Fin 2 → Type*}
variable [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (r : ∀ s, (∀ i, A s i) → ℝ)

def playLaw (σ : ℕ → ∀ s, FiniteMixedStrategy (A s)) (μ : FinDist S) :
    ℕ → FinDist S
  | 0 => μ
  | n+1 => FinDist.finMixture (playLaw σ μ n) (mixedTransitionRow P (σ n))

def playReward (σ : ℕ → ∀ s, FiniteMixedStrategy (A s)) (t : ℕ) (s : S) : ℝ :=
  (FinDist.productD (σ t s)).expect (r s)

def discountedPayoff (β : NNReal) (σ : ℕ → ∀ s, FiniteMixedStrategy (A s))
    (μ : FinDist S) : ℝ :=
  ∑' t, (β : ℝ)^t * (playLaw P σ μ t).expect (playReward r σ t)

private theorem expect_abs_le {ι : Type*} [Fintype ι] (d : FinDist ι) (f : ι → ℝ)
    {C : ℝ} (h : ∀ x, |f x| ≤ C) : |d.expect f| ≤ C := by
  have he := d.abs_expect_sub_le_of_forall f (fun _ => 0) (C := C) (fun x => by
    simpa only [sub_zero] using h x)
  simpa only [FinDist.expect_const, sub_zero] using he

private theorem expected_stage_identity (β : NNReal)
    (σ : ℕ → ∀ s, FiniteMixedStrategy (A s)) (μ : FinDist S) (v : S → ℝ) (t : ℕ) :
    (playLaw P σ μ t).expect
        (fun s => (continuationGame P r β v s).finiteExpectedPayoff 0 (σ t s)) =
      (playLaw P σ μ t).expect (playReward r σ t) +
        (β : ℝ) * (playLaw P σ μ (t+1)).expect v := by
  simp only [playLaw, FinDist.expect_finMixture]
  have hg (s : S) :
      (continuationGame P r β v s).finiteExpectedPayoff 0 (σ t s) =
        playReward r σ t s + (β : ℝ) * (mixedTransitionRow P (σ t) s).expect v := by
    apply finiteExpectedPayoff_eq_discountedContinuation P (σ t) r
    rfl
  simp only [hg]
  change (playLaw P σ μ t).expect
      (playReward r σ t + (β : ℝ) • (fun s => (mixedTransitionRow P (σ t) s).expect v)) =
    _
  rw [FinDist.expect_add, FinDist.expect_smul]
  rfl

theorem discountedPayoff_lower (β : NNReal) (hβ : β < 1)
    (σ : ℕ → ∀ s, FiniteMixedStrategy (A s)) (μ : FinDist S)
    (v : S → ℝ) {C ε : ℝ} (hr : ∀ s a, |r s a| ≤ C)
    (h : ∀ t s, v s ≤
      (continuationGame P r β v s).finiteExpectedPayoff 0 (σ t s) + ε) :
    μ.expect v - ε / (1 - (β : ℝ)) ≤ discountedPayoff P r β σ μ := by
  apply MathEconLib.GameTheory.ShapleyTrace.discounted_error_lower (β : ℝ) β.coe_nonneg
    (by exact_mod_cast hβ)
    (fun t => (playLaw P σ μ t).expect (playReward r σ t))
    (fun t => (playLaw P σ μ t).expect v) (C := C) (D := ‖v‖) (ε := ε)
  · intro t
    exact expect_abs_le _ _ (fun s => expect_abs_le _ _ (hr s))
  · intro t
    exact expect_abs_le _ v (fun s => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s)
  · intro t
    have he := (playLaw P σ μ t).expect_mono v _ (h t)
    change (playLaw P σ μ t).expect v ≤
      (playLaw P σ μ t).expect
        ((fun s => (continuationGame P r β v s).finiteExpectedPayoff 0 (σ t s)) +
          (fun _ => ε)) at he
    rw [FinDist.expect_add, FinDist.expect_const, expected_stage_identity] at he
    exact he

theorem discountedPayoff_upper (β : NNReal) (hβ : β < 1)
    (σ : ℕ → ∀ s, FiniteMixedStrategy (A s)) (μ : FinDist S)
    (v : S → ℝ) {C ε : ℝ} (hr : ∀ s a, |r s a| ≤ C)
    (h : ∀ t s,
      (continuationGame P r β v s).finiteExpectedPayoff 0 (σ t s) ≤ v s + ε) :
    discountedPayoff P r β σ μ ≤ μ.expect v + ε / (1 - (β : ℝ)) := by
  apply MathEconLib.GameTheory.ShapleyTrace.discounted_error_upper (β : ℝ) β.coe_nonneg
    (by exact_mod_cast hβ)
    (fun t => (playLaw P σ μ t).expect (playReward r σ t))
    (fun t => (playLaw P σ μ t).expect v) (C := C) (D := ‖v‖) (ε := ε)
  · intro t
    exact expect_abs_le _ _ (fun s => expect_abs_le _ _ (hr s))
  · intro t
    exact expect_abs_le _ v (fun s => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s)
  · intro t
    have he := (playLaw P σ μ t).expect_mono _ (v + fun _ => ε) (h t)
    rw [FinDist.expect_add, FinDist.expect_const, expected_stage_identity] at he
    exact he

variable [∀ s i, Nonempty (A s i)]

/-- A value certified by stationary strategies against every time- and state-dependent opponent. -/
def HasStationaryValue (β : NNReal) (v : S → ℝ) : Prop :=
  ∃ σ : ∀ s, FiniteMixedStrategy (A s), ∀ μ : FinDist S,
    (∀ τ : ℕ → ∀ s, FinDist (A s 0),
      discountedPayoff P r β (fun t s => Function.update (σ s) 0 (τ t s)) μ ≤ μ.expect v) ∧
    ∀ τ : ℕ → ∀ s, FinDist (A s 1),
      μ.expect v ≤ discountedPayoff P r β (fun t s => Function.update (σ s) 1 (τ t s)) μ

/-- The unique recursive value is certified by stationary strategies. -/
theorem existsUnique_shapley_certified_value (β : NNReal) (hβ : β < 1) :
    ∃! v : S → ℝ, shapley P r β v = v ∧ HasStationaryValue P r β v := by
  classical
  let f : (Σ s, (∀ i, A s i)) → ℝ := fun x => |r x.1 x.2|
  have hr (s : S) (a : ∀ i, A s i) : |r s a| ≤ ∑ x, f x :=
    Finset.single_le_sum (f := f) (fun x _ => abs_nonneg (r x.1 x.2))
      (Finset.mem_univ (⟨s, a⟩ : Σ s, (∀ i, A s i)))
  obtain ⟨v, hv, hu⟩ := existsUnique_shapley_fixed P r β hβ
  obtain ⟨σ, hσ⟩ := exists_stationary_shapley_saddle P r β hv
  refine ⟨v, ⟨hv, σ, fun μ => ⟨?_, ?_⟩⟩, fun w hw => hu w hw.1⟩
  · intro τ
    simpa only [zero_div, add_zero] using
      discountedPayoff_upper P r β hβ (fun t s => Function.update (σ s) 0 (τ t s)) μ
        v (ε := 0) hr (fun t s => by simpa only [add_zero] using (hσ s).1 (τ t s))
  · intro τ
    simpa only [zero_div, sub_zero] using
      discountedPayoff_lower P r β hβ (fun t s => Function.update (σ s) 1 (τ t s)) μ
        v (ε := 0) hr (fun t s => by simpa only [add_zero] using (hσ s).2 (τ t s))

/-- The payoff guarantees alone determine the value. The statement does not
assume the recursive fixed-point equation. -/
theorem existsUnique_discountedGameValue (β : NNReal) (hβ : β < 1) :
    ∃! v : S → ℝ, HasStationaryValue P r β v := by
  classical
  obtain ⟨v, hv, _⟩ := existsUnique_shapley_certified_value P r β hβ
  refine ⟨v, hv.2, fun w hw => ?_⟩
  obtain ⟨σ, hσ⟩ := hv.2
  obtain ⟨τ, hτ⟩ := hw
  have cross (x y : ∀ s, FiniteMixedStrategy (A s)) :
      (fun (_ : ℕ) s => Function.update (x s) 1 (y s 1)) =
        (fun (_ : ℕ) s => Function.update (y s) 0 (x s 0)) := by
    funext t s i
    fin_cases i <;> simp
  funext s
  let μ := FinDist.pure s
  have hvUp := (hσ μ).1 (fun _ s => τ s 0)
  have hwLo := (hτ μ).2 (fun _ s => σ s 1)
  have hwUp := (hτ μ).1 (fun _ s => σ s 0)
  have hvLo := (hσ μ).2 (fun _ s => τ s 1)
  rw [← cross τ σ] at hvUp
  rw [← cross σ τ] at hwUp
  simpa only [μ, FinDist.expect_pure] using
    le_antisymm (hwLo.trans hvUp) (hvLo.trans hwUp)

#print axioms existsUnique_discountedGameValue
#print axioms discountedPayoff_lower
#print axioms discountedPayoff_upper
#print axioms existsUnique_shapley_certified_value
end MathEconLib.GameTheory.StrategicGame
