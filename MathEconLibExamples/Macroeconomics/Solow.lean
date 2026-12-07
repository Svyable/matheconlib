/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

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

A capital-space certificate also covers nonunit growth when net break-even
investment is positive: the scaled consumption loss is an exact square, so
the optimum dominates every nonnegative fixed point, including zero.
Here `kStar s m` and `cStar s m` reuse the algebraic unit-growth formulas
with `m = Γ - 1 + δ`, not a redefinition of the depreciation rate.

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

/-- Completing the square for scaled steady-state consumption under square-root
production. The identity itself holds without a sign assumption on `m`. -/
theorem sqrt_goldenRule_loss (m k : ℝ) (hk : 0 ≤ k) :
    m * (Real.sqrt k - m * k) =
      1 / 4 - (m * Real.sqrt k - 1 / 2) ^ 2 := by
  calc
    m * (Real.sqrt k - m * k) = m * Real.sqrt k - m ^ 2 * k := by ring
    _ = m * Real.sqrt k - m ^ 2 * (Real.sqrt k) ^ 2 := by rw [Real.sq_sqrt hk]
    _ = 1 / 4 - (m * Real.sqrt k - 1 / 2) ^ 2 := by ring

/-- At positive net break-even cost, the Golden Rule capital is attainable at
saving share one half, even when gross effective-labor growth is not one. -/
theorem isFixedPt_goldenRule_of_growth (δ Γ : ℝ) (hΓ : 0 < Γ)
    (hm : 0 < Γ - 1 + δ) :
    Function.IsFixedPt (step Real.sqrt (1 / 2) δ Γ)
      (kStar (1 / 2) (Γ - 1 + δ)) := by
  apply (isFixedPt_step_iff _ _ _ _ _ hΓ).2
  rw [sqrt_kStar _ _ (by norm_num) hm]
  unfold kStar
  have h : (1 / 2 : ℝ) / (Γ - 1 + δ) * (Γ - 1 + δ) = 1 / 2 :=
    div_mul_cancel₀ _ (ne_of_gt hm)
  calc
    1 / 2 * (1 / 2 / (Γ - 1 + δ)) =
        ((1 / 2 / (Γ - 1 + δ)) * (Γ - 1 + δ)) *
          (1 / 2 / (Γ - 1 + δ)) := by rw [h]
    _ = (Γ - 1 + δ) * (1 / 2 / (Γ - 1 + δ)) ^ 2 := by ring

/-- Golden Rule consumption is attained at the selected capital, and its
scaled loss at any nonnegative capital is an exact square. Here `m` is
`Γ - 1 + δ` in the Solow economy. -/
theorem sqrt_goldenRule_gap (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    m * (cStar (1 / 2) m - (Real.sqrt k - m * k)) =
      (m * Real.sqrt k - 1 / 2) ^ 2 := by
  have hc := (eq_div_iff (ne_of_gt hm)).mp
    (cStar_eq (1 / 2) m (by norm_num) hm)
  have hgap := sqrt_goldenRule_loss m k hk
  nlinarith only [hc, hgap]

/-- Every nonnegative fixed point, including the absorbing zero, has
consumption at most that attained by Golden Rule saving under the same
gross growth and depreciation. No positive-branch selection is assumed. -/
theorem consumption_le_goldenRule_of_isFixedPt (s δ Γ k : ℝ)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk : 0 ≤ k)
    (hf : Function.IsFixedPt (step Real.sqrt s δ Γ) k) :
    consumption Real.sqrt s k ≤
      consumption Real.sqrt (1 / 2) (kStar (1 / 2) (Γ - 1 + δ)) := by
  change consumption Real.sqrt s k ≤ cStar (1 / 2) (Γ - 1 + δ)
  rw [consumption_eq_of_isFixedPt _ _ _ _ _ hΓ hf]
  have hgap := sqrt_goldenRule_gap (Γ - 1 + δ) k hm hk
  apply sub_nonneg.mp
  by_contra! hn
  have hneg := mul_neg_of_pos_of_neg hm hn
  linarith only [hneg, hgap, sq_nonneg ((Γ - 1 + δ) * Real.sqrt k - 1 / 2)]

/-- Equality in the capital-space Golden Rule certificate uniquely identifies
the optimal stock, not merely its saving-share parameter. -/
theorem sqrt_goldenRule_eq_iff (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    Real.sqrt k - m * k = cStar (1 / 2) m ↔ k = kStar (1 / 2) m := by
  have hgap := sqrt_goldenRule_gap m k hm hk
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hgap
    have hz : (m * Real.sqrt k - 1 / 2) * (m * Real.sqrt k - 1 / 2) = 0 := by
      simpa [pow_two] using hgap.symm
    have hr : m * Real.sqrt k - 1 / 2 = 0 := by
      rcases mul_eq_zero.mp hz with hzero | hzero
      · exact hzero
      · exact hzero
    have hroot : Real.sqrt k = (1 / 2) / m := by
      apply (eq_div_iff (ne_of_gt hm)).2
      linarith only [hr]
    calc
      k = (Real.sqrt k) ^ 2 := (Real.sq_sqrt hk).symm
      _ = kStar (1 / 2) m := by simp only [kStar, hroot]
  · rintro rfl
    have hf := isFixedPt_kStar (1 / 2) m (by norm_num) hm
    have hc := consumption_eq_of_isFixedPt _ _ _ _ _ (by norm_num) hf
    change cStar (1 / 2) m =
      Real.sqrt (kStar (1 / 2) m) - (1 - 1 + m) * kStar (1 / 2) m at hc
    simpa using hc.symm

/-- At any nonnegative fixed point, Golden Rule consumption is attained
exactly at Golden Rule capital, under the actual growth and depreciation
parameters. In particular, the absorbing zero cannot tie this optimum. -/
theorem consumption_eq_goldenRule_iff_of_isFixedPt (s δ Γ k : ℝ)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk : 0 ≤ k)
    (hf : Function.IsFixedPt (step Real.sqrt s δ Γ) k) :
    consumption Real.sqrt s k =
      consumption Real.sqrt (1 / 2) (kStar (1 / 2) (Γ - 1 + δ)) ↔
      k = kStar (1 / 2) (Γ - 1 + δ) := by
  change consumption Real.sqrt s k = cStar (1 / 2) (Γ - 1 + δ) ↔ _
  rw [consumption_eq_of_isFixedPt _ _ _ _ _ hΓ hf]
  exact sqrt_goldenRule_eq_iff _ _ hm hk

end MathEconLib.Examples.Macroeconomics.Solow
