/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Solow example public-import pins and regression checks
-/

set_option linter.privateModule false

open MathEconLib.Examples.Macroeconomics.Solow
open scoped Topology

example (f : ℝ → ℝ) (s δ Γ k : ℝ)
    (hs : 0 ≤ s) (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hk : 0 ≤ k) (hf : 0 ≤ f k) :
    0 ≤ step f s δ Γ k :=
  step_nonneg f s δ Γ k hs hδ hΓ hk hf

example (f : ℝ → ℝ) (s δ Γ : ℝ) (hf : f 0 = 0) :
    Function.IsFixedPt (step f s δ Γ) 0 :=
  isFixedPt_zero f s δ Γ hf

example (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ) :
    Function.IsFixedPt (step f s δ Γ) k ↔ s * f k = (Γ - 1 + δ) * k :=
  isFixedPt_step_iff f s δ Γ k hΓ

example (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (h : Function.IsFixedPt (step f s δ Γ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k :=
  consumption_eq_of_isFixedPt f s δ Γ k hΓ h

example (s δ k : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt s δ 1) k ↔ k = 0 ∨ k = kStar s δ :=
  sqrt_isFixedPt_iff s δ k hs hδ hk

example (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    ∃! k : ℝ, 0 < k ∧ Function.IsFixedPt (step Real.sqrt s δ 1) k :=
  existsUnique_positive_fixedPt s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Function.IsFixedPt (step Real.sqrt s δ 1) (kStar s δ) :=
  isFixedPt_kStar s δ hs hδ

example (s t δ : ℝ) (hs : 0 ≤ s) (hst : s < t) (hδ : 0 < δ) :
    kStar s δ < kStar t δ :=
  kStar_lt s t δ hs hst hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = s * (1 - s) / δ :=
  cStar_eq s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ ≤ cStar (1 / 2) δ :=
  cStar_le_goldenRule s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = cStar (1 / 2) δ ↔ s = 1 / 2 :=
  cStar_eq_goldenRule_iff s δ hs hδ

-- The transition resource constraint agrees with the constant-saving model.
example (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (hf : Function.IsFixedPt (step f s δ Γ) k) :
    transitionConsumption f δ Γ k k = consumption f s k :=
  transitionConsumption_eq_consumption_of_isFixedPt f s δ Γ k hΓ hf

-- A nonunit-growth capital release: gross output is twice the square root,
-- depreciation is zero, and capital falls from nine to four. Consumption
-- rises from 3/2 to nine initially, then to two in every later period.
-- The first date requires conversion of installed capital (gross investment -3).
example :
    ∃ K C : ℕ → ℝ,
      K 0 = 9 ∧ C 0 = 9 ∧
      (∀ t : ℕ, K (t + 1) = 4 ∧ C (t + 1) = 2) ∧
      ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧ (3 / 2 : ℝ) < C t ∧
        (3 / 2 : ℝ) * K (t + 1) = K t + 2 * Real.sqrt (K t) - C t := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let f : ℝ → ℝ := fun k => 2 * Real.sqrt k
  have hbase : transitionConsumption f 0 (3 / 2) 9 9 = 3 / 2 := by
    norm_num [transitionConsumption, f, h9]
  have hnew : transitionConsumption f 0 (3 / 2) 4 4 = 2 := by
    norm_num [transitionConsumption, f, h4]
  have hc₀ : 0 ≤ transitionConsumption f 0 (3 / 2) 9 9 := by
    rw [hbase]
    norm_num
  have hc : transitionConsumption f 0 (3 / 2) 9 9 <
      transitionConsumption f 0 (3 / 2) 4 4 := by
    rw [hbase, hnew]
    norm_num
  obtain ⟨K, C, hK, hC, htail, hfeas⟩ :=
    exists_consumption_improving_path f 0 (3 / 2) 9 4
      (by norm_num) (by norm_num) (by norm_num) hc₀ hc
  refine ⟨K, C, hK, ?_, ?_, ?_⟩
  · rw [hC, hbase]
    norm_num
  · intro t
    simpa only [hnew] using htail t
  · intro t
    have ht := hfeas t
    rw [hbase] at ht
    simpa [f] using ht

-- A smaller reduction also works without converting installed capital into
-- consumption. Positive depreciation and nonunit growth preserve m = 1/2.
example :
    ∃ K C : ℕ → ℝ,
      K 0 = 9 ∧ C 0 = 79 / 16 ∧
      (∀ t : ℕ, K (t + 1) = 25 / 4 ∧ C (t + 1) = 15 / 8) ∧
      ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧ (3 / 2 : ℝ) < C t ∧
        (5 / 4 : ℝ) * K (t + 1) =
          (1 - 1 / 4) * K t + 2 * Real.sqrt (K t) - C t ∧
        C t ≤ 2 * Real.sqrt (K t) := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h25 : Real.sqrt (25 / 4) = 5 / 2 := by
    rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let f : ℝ → ℝ := fun k => 2 * Real.sqrt k
  have hbase : transitionConsumption f (1 / 4) (5 / 4) 9 9 = 3 / 2 := by
    norm_num [transitionConsumption, f, h9]
  have hnew : transitionConsumption f (1 / 4) (5 / 4) (25 / 4) (25 / 4) =
      15 / 8 := by
    norm_num [transitionConsumption, f, h25]
  have hc₀ : 0 ≤ transitionConsumption f (1 / 4) (5 / 4) 9 9 := by
    rw [hbase]
    norm_num
  have hc : transitionConsumption f (1 / 4) (5 / 4) 9 9 <
      transitionConsumption f (1 / 4) (5 / 4) (25 / 4) (25 / 4) := by
    rw [hbase, hnew]
    norm_num
  obtain ⟨K, C, hK, hC, htail, hfeas⟩ :=
    exists_consumption_improving_path f (1 / 4) (5 / 4) 9 (25 / 4)
      (by norm_num) (by norm_num) (by norm_num) hc₀ hc
  refine ⟨K, C, hK, ?_, ?_, ?_⟩
  · rw [hC, hbase]
    norm_num
  · intro t
    simpa only [hnew] using htail t
  · intro t
    obtain ⟨hk, hcn, hbetter, hbudget⟩ := hfeas t
    rw [hbase] at hbetter
    change (5 / 4 : ℝ) * K (t + 1) =
      (1 - 1 / 4) * K t + 2 * Real.sqrt (K t) - C t at hbudget
    refine ⟨hk, hcn, hbetter, hbudget, ?_⟩
    have hinv : (1 - 1 / 4 : ℝ) * K t ≤ (5 / 4 : ℝ) * K (t + 1) := by
      cases t with
      | zero =>
        rw [hK, (htail 0).1]
        norm_num
      | succ n =>
        rw [(htail n).1, (htail (n + 1)).1]
        norm_num
    linarith only [hbudget, hinv]

-- Nonunit growth and a production function other than the square root.
example : Function.IsFixedPt (step (fun _ => 4) (1 / 2) (1 / 2) (3 / 2)) 2 := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  norm_num

example : consumption (fun _ => 4) (1 / 2) 2 = 2 := by
  have h : Function.IsFixedPt (step (fun _ => 4) (1 / 2) (1 / 2) (3 / 2)) 2 := by
    apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
    norm_num
  rw [consumption_eq_of_isFixedPt _ _ _ _ _ (by norm_num) h]
  norm_num

-- Square-root output with nonunit growth: the steady state is `(s / (Γ - 1 + δ)) ^ 2`.
example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) (3 / 2)) (1 / 4) := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- With shrinking effective labor, the break-even coefficient can vanish.
-- At zero saving and Γ = 1 - δ every capital stock is then a fixed point.
example (f : ℝ → ℝ) (k : ℝ) :
    Function.IsFixedPt (step f 0 (1 / 2) (1 / 2)) k := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  norm_num

-- Zero survives even at a positive saving share.
example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) 1) 0 :=
  isFixedPt_zero _ _ _ _ Real.sqrt_zero

example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) 1) 1 := by
  have h := isFixedPt_kStar (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have he : kStar (1 / 2) (1 / 2) = 1 := by norm_num [kStar]
  rw [he] at h
  exact h

example (k : ℝ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt 0 (1 / 2) 1) k ↔ k = 0 :=
  zeroSaving_isFixedPt_iff _ _ (by norm_num) hk

example : cStar 0 (1 / 2) = 0 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

-- Full saving also gives zero consumption on the selected branch.
example : cStar 1 (1 / 2) = 0 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example : kStar (1 / 2) (1 / 2) = 1 := by norm_num [kStar]

example : kStar (3 / 4) (1 / 2) = 9 / 4 := by norm_num [kStar]

example : cStar (1 / 2) (1 / 2) = 1 / 2 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example : cStar (3 / 4) (1 / 2) = 3 / 8 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example :
    kStar (1 / 2) (1 / 2) < kStar (3 / 4) (1 / 2) ∧
      cStar (3 / 4) (1 / 2) < cStar (1 / 2) (1 / 2) :=
  higherSaving_comparison

-- The marginal-productivity condition itself is checked, not a supplied
-- consumption-improving stock. The theorem constructs the entire path.
example :
    ∃ K C : ℕ → ℝ, K 0 = 9 ∧
      ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧ (3 / 2 : ℝ) < C t ∧
        C t ≤ 2 * Real.sqrt (K t) ∧
        (5 / 4 : ℝ) * K (t + 1) =
          (1 - 1 / 4) * K t + 2 * Real.sqrt (K t) - C t := by
  let f : ℝ → ℝ := fun k => 2 * Real.sqrt k
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : HasDerivAt f (1 / 3) 9 := by
    have hs := (Real.hasDerivAt_sqrt (x := (9 : ℝ)) (by norm_num)).const_mul (2 : ℝ)
    norm_num [h9] at hs
    exact hs
  have hbase : transitionConsumption f (1 / 4) (5 / 4) 9 9 = 3 / 2 := by
    norm_num [transitionConsumption, f, h9]
  have hc : 0 ≤ transitionConsumption f (1 / 4) (5 / 4) 9 9 := by
    rw [hbase]
    norm_num
  obtain ⟨k', _, _, K, C, hK, _, hfeas⟩ :=
    exists_consumption_improving_path_of_hasDerivAt_lt f (1 / 4) (5 / 4) 9 (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) hd (by norm_num) hc
  refine ⟨K, C, hK, ?_⟩
  intro t
  have ht := hfeas t
  rw [hbase] at ht
  exact ht
-- Nonunit growth: Γ = 3/2, δ = 1/2, saving 1/2, steady capital 1/4.
-- Starting above steady capital, the uniform contraction factor is 2/3.
example :
    ∀ t : ℕ, (1 / 4 : ℝ) ≤ sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) 1 t ∧
      sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) 1 t ≤ 1 ∧
      |sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) 1 t - 1 / 4| ≤
        (2 / 3 : ℝ) ^ t * (3 / 4) := by
  have hk : kStar (1 / 2) (3 / 2 - 1 + 1 / 2) = 1 / 4 := by norm_num [kStar]
  have hr : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := sqrtCapitalPath_geometric_bound (1 / 2) (1 / 2) (3 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  rw [hk, min_eq_right (by norm_num), max_eq_left (by norm_num)] at h
  have hq : sqrtAdjustmentFactor (1 / 2) (1 / 2) (3 / 2) (1 / 4) (1 / 4) =
      2 / 3 := by norm_num [sqrtAdjustmentFactor, hr]
  rw [hq, show |(1 : ℝ) - 1 / 4| = 3 / 4 by norm_num] at h
  exact h.2.2

-- Convergence holds also for capital initially below the positive steady stock.
example : Filter.Tendsto (sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) (1 / 16))
    Filter.atTop (𝓝 (1 / 4 : ℝ)) := by
  have h := sqrtCapitalPath_tendsto (1 / 2) (1 / 2) (3 / 2) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : kStar (1 / 2) (3 / 2 - 1 + 1 / 2) = 1 / 4 := by norm_num [kStar]
  simpa only [hk] using h

-- The limiting adjustment rate is independent of the saving share.
example : Filter.Tendsto (fun t : ℕ => sqrtAdjustmentFactor (1 / 2) (1 / 2) (3 / 2)
    (sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) (1 / 16) t) (1 / 4))
    Filter.atTop (𝓝 (2 / 3 : ℝ)) := by
  have h := sqrtCapitalPath_factor_tendsto (1 / 2) (1 / 2) (3 / 2) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : kStar (1 / 2) (3 / 2 - 1 + 1 / 2) = 1 / 4 := by norm_num [kStar]
  rw [hk] at h
  norm_num at h ⊢
  exact h

-- The actual ratio of errors (not merely its continuous extension) converges.
example : Filter.Tendsto (fun t : ℕ =>
    (sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) 1 (t + 1) - 1 / 4) /
      (sqrtCapitalPath (1 / 2) (1 / 2) (3 / 2) 1 t - 1 / 4))
    Filter.atTop (𝓝 (2 / 3 : ℝ)) := by
  have hk : kStar (1 / 2) (3 / 2 - 1 + 1 / 2) = 1 / 4 := by norm_num [kStar]
  have hne : (1 : ℝ) ≠ kStar (1 / 2) (3 / 2 - 1 + 1 / 2) := by
    rw [hk]
    norm_num
  have h := sqrtCapitalPath_error_ratio_tendsto (1 / 2) (1 / 2) (3 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hne
  dsimp only at h
  rw [hk] at h
  norm_num at h ⊢
  exact h
