/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A discrete-time Solow economy and the Golden Rule

Capital and output are measured per unit of effective labor. With production
function `f`, saving share `s`, depreciation `δ` and gross effective-labor growth
factor `Γ > 0`, the capital update is
`((1 - δ) * k + s * f k) / Γ`. At a fixed point, investment covers depreciation
and dilution: `s * f k = (Γ - 1 + δ) * k`. Consumption is therefore output
less this net break-even investment. The coefficient `Γ - 1 + δ` need not be
positive when effective labor shrinks. These identities are algebraic and do
not require concavity or monotonicity of production. The economic domain is
`k ≥ 0`, `0 ≤ s ≤ 1`, `0 < δ ≤ 1`, and nonnegative output. The identities
use only `Γ > 0`; preservation of nonnegative capital has its own hypotheses.

For the specialization `f = Real.sqrt`, `Γ = 1`, the feasible fixed points
are zero and the selected branch `kStar s δ = (s / δ)^2`. They coincide when
saving is zero. For positive saving the latter is the unique positive fixed
point, but zero remains absorbing. On the selected branch, capital is strictly
increasing in nonnegative saving, while consumption is maximized uniquely at
saving share one half. The Golden Rule inequalities hold for all nonnegative
saving shares, in particular the economically admissible interval `[0, 1]`.

The resource-constraint extension constructs consumption-improving paths from
an assumed lower stock supporting higher steady consumption. It permits
negative gross investment (conversion of installed capital into consumption)
unless a separate nonnegative-investment condition is imposed. It does not
assert that every such path is implementable by a saving share in `[0, 1]`.
With strictly positive break-even investment and a derivative below that
coefficient, a sufficiently small reduction instead gives an improving
path with nonnegative gross investment at every date.

This example does not claim general existence of a positive steady state,
convergence, or optimality along transition paths.

## References

Robert M. Solow (1956), *A Contribution to the Theory of Economic Growth*,
*Quarterly Journal of Economics* **70**(1), 65–94.
[DOI: 10.2307/1884513](https://doi.org/10.2307/1884513).
The update adapts the model to discrete time.

Edmund S. Phelps (1961), *The Golden Rule of Accumulation: A Fable for Growthmen*,
*American Economic Review* **51**(4), 638–643.
[Stable link](https://www.jstor.org/stable/1812790).
The Golden Rule here is restricted to the square-root specialization.
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.Solow

open Filter Set
open scoped Topology

/-- Capital per unit of effective labor in the next period. -/
noncomputable def step (f : ℝ → ℝ) (s δ Γ k : ℝ) : ℝ :=
  ((1 - δ) * k + s * f k) / Γ

/-- Consumption per unit of effective labor. -/
noncomputable def consumption (f : ℝ → ℝ) (s k : ℝ) : ℝ :=
  (1 - s) * f k

/-- Nonnegative capital is preserved when the current output and saving are
nonnegative, depreciation is at most one and gross growth is positive. -/
theorem step_nonneg (f : ℝ → ℝ) (s δ Γ k : ℝ)
    (hs : 0 ≤ s) (hδ : δ ≤ 1) (hΓ : 0 < Γ)
    (hk : 0 ≤ k) (hf : 0 ≤ f k) :
    0 ≤ step f s δ Γ k :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hδ) hk)
    (mul_nonneg hs hf)) hΓ.le

/-- Zero is absorbing whenever production at zero is zero. -/
theorem isFixedPt_zero (f : ℝ → ℝ) (s δ Γ : ℝ) (hf : f 0 = 0) :
    Function.IsFixedPt (step f s δ Γ) 0 := by
  change step f s δ Γ 0 = 0
  simp [step, hf]

/-- A fixed point is exactly a capital stock at which saving covers depreciation
and dilution. No production regularity is needed for the identity. -/
theorem isFixedPt_step_iff (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ) :
    Function.IsFixedPt (step f s δ Γ) k ↔ s * f k = (Γ - 1 + δ) * k := by
  change ((1 - δ) * k + s * f k) / Γ = k ↔ _
  rw [div_eq_iff (ne_of_gt hΓ)]
  constructor <;> intro h <;> linarith only [h]

/-- At a steady state, consumption equals output less required investment. -/
theorem consumption_eq_of_isFixedPt (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (h : Function.IsFixedPt (step f s δ Γ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k := by
  have hb := (isFixedPt_step_iff f s δ Γ k hΓ).mp h
  unfold consumption
  linarith only [hb]

/-- Consumption consistent with the resource constraint when moving from
capital `k` to next-period capital `k'`. Production is gross of depreciation,
as in `step`. Unlike the constant-saving update, this resource constraint
alone permits negative gross investment, i.e. conversion of installed capital
into consumption. -/
noncomputable def transitionConsumption (f : ℝ → ℝ) (δ Γ k k' : ℝ) : ℝ :=
  (1 - δ) * k + f k - Γ * k'

/-- The resource constraint gives output less break-even investment when
capital is held constant. -/
theorem transitionConsumption_self (f : ℝ → ℝ) (δ Γ k : ℝ) :
    transitionConsumption f δ Γ k k = f k - (Γ - 1 + δ) * k := by
  unfold transitionConsumption
  ring

/-- Consumption does not exceed current gross output exactly when gross
investment is nonnegative. Combined with nonnegative consumption, this
rules out capital conversion and bounds investment by output. -/
theorem transitionConsumption_le_output_iff (f : ℝ → ℝ) (δ Γ k k' : ℝ) :
    transitionConsumption f δ Γ k k' ≤ f k ↔ (1 - δ) * k ≤ Γ * k' := by
  unfold transitionConsumption
  constructor <;> intro h <;> linarith only [h]

/-- At a constant-saving fixed point, both consumption formulas agree. -/
theorem transitionConsumption_eq_consumption_of_isFixedPt
    (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (hf : Function.IsFixedPt (step f s δ Γ) k) :
    transitionConsumption f δ Γ k k = consumption f s k := by
  rw [transitionConsumption_self, consumption_eq_of_isFixedPt f s δ Γ k hΓ hf]

/-- Relative to holding current capital constant, a one-time reduction
releases exactly gross effective-labor growth times the capital reduction. -/
theorem transitionConsumption_eq_steady_add_release
    (f : ℝ → ℝ) (δ Γ k k' : ℝ) :
    transitionConsumption f δ Γ k k' =
      transitionConsumption f δ Γ k k + Γ * (k - k') := by
  unfold transitionConsumption
  ring

/-- If a smaller nonnegative capital stock supports strictly higher constant
consumption, there exists a feasible consumption-improving path from the
original stock. At date zero it releases capital; thereafter it holds the
smaller stock constant. The conclusion concerns consumption per unit of
effective labor, not welfare comparisons across overlapping generations.
Feasibility here means the resource equality and nonnegative capital and
consumption. Nonnegative gross investment is an additional restriction. -/
theorem exists_consumption_improving_path
    (f : ℝ → ℝ) (δ Γ k₀ k₁ : ℝ) (hΓ : 0 < Γ)
    (hk₁ : 0 ≤ k₁) (hk : k₁ < k₀)
    (hc₀ : 0 ≤ transitionConsumption f δ Γ k₀ k₀)
    (hc : transitionConsumption f δ Γ k₀ k₀ <
      transitionConsumption f δ Γ k₁ k₁) :
    ∃ K C : ℕ → ℝ,
      K 0 = k₀ ∧
      C 0 = transitionConsumption f δ Γ k₀ k₀ + Γ * (k₀ - k₁) ∧
      (∀ t : ℕ, K (t + 1) = k₁ ∧ C (t + 1) = transitionConsumption f δ Γ k₁ k₁) ∧
      ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧
        transitionConsumption f δ Γ k₀ k₀ < C t ∧
        Γ * K (t + 1) = (1 - δ) * K t + f (K t) - C t := by
  let K : ℕ → ℝ := fun
    | 0 => k₀
    | _ + 1 => k₁
  let C : ℕ → ℝ := fun t => transitionConsumption f δ Γ (K t) (K (t + 1))
  have hrelease := transitionConsumption_eq_steady_add_release f δ Γ k₀ k₁
  have hfirst : transitionConsumption f δ Γ k₀ k₀ <
      transitionConsumption f δ Γ k₀ k₁ := by
    have hp := mul_pos hΓ (sub_pos.mpr hk)
    linarith only [hrelease, hp]
  have hbudget (t : ℕ) :
      Γ * K (t + 1) = (1 - δ) * K t + f (K t) - C t := by
    change Γ * K (t + 1) = (1 - δ) * K t + f (K t) -
      transitionConsumption f δ Γ (K t) (K (t + 1))
    unfold transitionConsumption
    ring
  refine ⟨K, C, rfl, hrelease, ?_, ?_⟩
  · intro t
    exact ⟨rfl, rfl⟩
  · intro t
    cases t with
    | zero =>
      exact ⟨le_trans hk₁ hk.le, le_trans hc₀ hfirst.le, hfirst, hbudget 0⟩
    | succ t =>
      exact ⟨hk₁, le_trans hc₀ hc.le, hc, hbudget (t + 1)⟩

/-- If marginal gross production is below break-even investment at a positive
capital stock, a sufficiently small reduction raises constant consumption
while retaining strictly positive first-period gross investment. No global
concavity or continuity of the derivative is required. -/
theorem exists_lower_capital_of_hasDerivAt_lt
    (f : ℝ → ℝ) (δ Γ k d : ℝ) (hΓ : 0 < Γ)
    (hk : 0 < k) (hm : 0 < Γ - 1 + δ)
    (hd : HasDerivAt f d k) (hbelow : d < Γ - 1 + δ) :
    ∃ k' : ℝ, 0 < k' ∧ k' < k ∧ (1 - δ) * k < Γ * k' ∧
      transitionConsumption f δ Γ k k < transitionConsumption f δ Γ k' k' := by
  let b : ℝ := max 0 ((1 - δ) * k / Γ)
  have hb : b < k := by
    refine max_lt_iff.mpr ⟨hk, ?_⟩
    apply (div_lt_iff₀ hΓ).2
    have hp := mul_pos hm hk
    linarith only [hp]
  have hleft : ∀ᶠ x in 𝓝[Set.Iio k] k,
      slope f k x < Γ - 1 + δ :=
    (hd.hasDerivWithinAt (s := Set.Iio k)).limsup_slope_le'
      (lt_irrefl k) hbelow
  have habove : ∀ᶠ x in 𝓝[Set.Iio k] k, b < x :=
    (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ x in 𝓝[Set.Iio k] k,
      b < x ∧ x < k ∧ slope f k x < Γ - 1 + δ := by
    filter_upwards [habove, self_mem_nhdsWithin, hleft] with x hx hlt hs
    exact ⟨hx, hlt, hs⟩
  obtain ⟨k', hbk, hk'k, hslope⟩ := hnear.exists
  have hk' : 0 < k' := lt_of_le_of_lt (le_max_left _ _) hbk
  have hi : (1 - δ) * k < Γ * k' := by
    have hi' : (1 - δ) * k / Γ < k' :=
      lt_of_le_of_lt (le_max_right _ _) hbk
    have := (div_lt_iff₀ hΓ).1 hi'
    linarith only [this]
  rw [slope_def_field] at hslope
  have hdiff := (div_lt_iff_of_neg_right (sub_neg.mpr hk'k)).1 hslope
  refine ⟨k', hk', hk'k, hi, ?_⟩
  rw [transitionConsumption_self, transitionConsumption_self]
  linarith only [hdiff]

/-- A local marginal-productivity test for dynamic inefficiency with irreversible
installed capital: an explicit feasible improvement exists with nonnegative
gross investment at every date. Consumption is strictly greater than baseline
in every period, but no overlapping-generations welfare comparison is asserted. -/
theorem exists_consumption_improving_path_of_hasDerivAt_lt
    (f : ℝ → ℝ) (δ Γ k d : ℝ) (hΓ : 0 < Γ)
    (hk : 0 < k) (hm : 0 < Γ - 1 + δ)
    (hd : HasDerivAt f d k) (hbelow : d < Γ - 1 + δ)
    (hc : 0 ≤ transitionConsumption f δ Γ k k) :
    ∃ k' : ℝ, 0 < k' ∧ k' < k ∧
      ∃ K C : ℕ → ℝ,
        K 0 = k ∧ (∀ t : ℕ, K (t + 1) = k') ∧
        ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧
          transitionConsumption f δ Γ k k < C t ∧ C t ≤ f (K t) ∧
          Γ * K (t + 1) = (1 - δ) * K t + f (K t) - C t := by
  obtain ⟨k', hk', hk'k, hi, hbetter⟩ :=
    exists_lower_capital_of_hasDerivAt_lt f δ Γ k d hΓ hk hm hd hbelow
  obtain ⟨K, C, hK, _, htail, hfeas⟩ :=
    exists_consumption_improving_path f δ Γ k k' hΓ hk'.le hk'k hc hbetter
  refine ⟨k', hk', hk'k, K, C, hK, fun t => (htail t).1, ?_⟩
  intro t
  obtain ⟨hkn, hcn, hstrict, hbudget⟩ := hfeas t
  refine ⟨hkn, hcn, hstrict, ?_, hbudget⟩
  have hinv : (1 - δ) * K t ≤ Γ * K (t + 1) := by
    cases t with
    | zero =>
      rw [hK, (htail 0).1]
      exact hi.le
    | succ n =>
      change (1 - δ) * K (n + 1) ≤ Γ * K ((n + 1) + 1)
      rw [(htail n).1, (htail (n + 1)).1]
      have hp := mul_pos hm hk'
      linarith only [hp]
  linarith only [hbudget, hinv]

/-- The selected square-root steady-state branch at unit gross growth. -/
noncomputable def kStar (s δ : ℝ) : ℝ := (s / δ) ^ 2

/-- Consumption on the selected branch. -/
noncomputable def cStar (s δ : ℝ) : ℝ := consumption Real.sqrt s (kStar s δ)

/-- The square root of the selected capital stock is saving divided by depreciation. -/
theorem sqrt_kStar (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Real.sqrt (kStar s δ) = s / δ := by
  unfold kStar
  exact Real.sqrt_sq (div_nonneg hs hδ.le)

/-- All nonnegative fixed points of the square-root model at unit gross growth. -/
theorem sqrt_isFixedPt_iff (s δ k : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt s δ 1) k ↔ k = 0 ∨ k = kStar s δ := by
  rw [isFixedPt_step_iff Real.sqrt s δ 1 k (by norm_num)]
  constructor
  · intro h
    have hbal : s * Real.sqrt k = δ * k := by linarith only [h]
    have hsq := Real.sq_sqrt hk
    have hfac : Real.sqrt k * (s - δ * Real.sqrt k) = 0 := by
      calc
        Real.sqrt k * (s - δ * Real.sqrt k) =
            s * Real.sqrt k - δ * (Real.sqrt k) ^ 2 := by ring
        _ = 0 := by rw [hsq, hbal]; ring
    rcases mul_eq_zero.mp hfac with hz | hz
    · left
      simpa [hz] using hsq.symm
    · right
      have hr : Real.sqrt k = s / δ := by
        apply (eq_div_iff (ne_of_gt hδ)).2
        linarith only [hz]
      unfold kStar
      rw [← hr]
      exact hsq.symm
  · rintro (rfl | h)
    · simp
    · rw [h, sqrt_kStar s δ hs hδ]
      unfold kStar
      field_simp [ne_of_gt hδ]; ring

/-- The selected branch is feasible and is a fixed point. -/
theorem isFixedPt_kStar (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Function.IsFixedPt (step Real.sqrt s δ 1) (kStar s δ) :=
  (sqrt_isFixedPt_iff s δ (kStar s δ) hs hδ (sq_nonneg _)).2 (Or.inr rfl)

/-- When saving is positive, the selected branch is the unique positive fixed point. -/
theorem existsUnique_positive_fixedPt (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    ∃! k : ℝ, 0 < k ∧ Function.IsFixedPt (step Real.sqrt s δ 1) k := by
  refine ⟨kStar s δ, ⟨?_, isFixedPt_kStar s δ hs.le hδ⟩, ?_⟩
  · unfold kStar
    exact pow_pos (div_pos hs hδ) _
  · intro k hk
    rcases (sqrt_isFixedPt_iff s δ k hs.le hδ hk.1.le).1 hk.2 with hz | hz
    · exact (ne_of_gt hk.1 hz).elim
    · exact hz

/-- With zero saving the only feasible steady state is zero. -/
theorem zeroSaving_isFixedPt_iff (δ k : ℝ) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt 0 δ 1) k ↔ k = 0 := by
  rw [sqrt_isFixedPt_iff 0 δ k (by norm_num) hδ hk]
  simp [kStar]

/-- At fixed positive depreciation, higher nonnegative saving gives higher
capital on the selected branch. -/
theorem kStar_lt (s t δ : ℝ) (hs : 0 ≤ s) (hst : s < t) (hδ : 0 < δ) :
    kStar s δ < kStar t δ := by
  have ha : 0 ≤ s / δ := div_nonneg hs hδ.le
  have hab : s / δ < t / δ := (div_lt_div_iff_of_pos_right hδ).2 hst
  have hb : 0 < t / δ := lt_of_le_of_lt ha hab
  have hp := mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg hb ha)
  unfold kStar
  nlinarith only [hp]

/-- The selected branch has consumption equal to saving times the unsaved
share divided by depreciation. -/
theorem cStar_eq (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = s * (1 - s) / δ := by
  unfold cStar consumption
  rw [sqrt_kStar s δ hs hδ]
  ring

/-- The Golden Rule: one-half maximizes steady-state consumption on the selected
branch for nonnegative saving shares (in particular, shares in `[0, 1]`). -/
theorem cStar_le_goldenRule (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ ≤ cStar (1 / 2) δ := by
  rw [cStar_eq s δ hs hδ, cStar_eq (1 / 2) δ (by norm_num) hδ]
  apply (div_le_div_iff_of_pos_right hδ).2
  nlinarith only [sq_nonneg (s - 1 / 2)]

/-- The Golden Rule saving share is the unique maximizer on the selected branch. -/
theorem cStar_eq_goldenRule_iff (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = cStar (1 / 2) δ ↔ s = 1 / 2 := by
  constructor
  · intro h
    have h1 := (eq_div_iff (ne_of_gt hδ)).1 (cStar_eq s δ hs hδ)
    have h2 := (eq_div_iff (ne_of_gt hδ)).1
      (cStar_eq (1 / 2) δ (by norm_num) hδ)
    rw [h] at h1
    have hsq : (s - 1 / 2) ^ 2 = 0 := by nlinarith only [h1, h2]
    have hz : (s - 1 / 2) * (s - 1 / 2) = 0 := by simpa [pow_two] using hsq
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith only [hz]
  · rintro rfl
    rfl

/-- A worked comparison: increasing saving above the Golden Rule raises
steady-state capital while lowering consumption. -/
theorem higherSaving_comparison :
    kStar (1 / 2) (1 / 2) < kStar (3 / 4) (1 / 2) ∧
      cStar (3 / 4) (1 / 2) < cStar (1 / 2) (1 / 2) := by
  constructor
  · exact kStar_lt _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact lt_of_le_of_ne
      (cStar_le_goldenRule _ _ (by norm_num) (by norm_num))
      (fun h => (by norm_num : (3 / 4 : ℝ) ≠ 1 / 2)
        ((cStar_eq_goldenRule_iff _ _ (by norm_num) (by norm_num)).1 h))

end MathEconLib.Examples.Macroeconomics.Solow
