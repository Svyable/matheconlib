/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.AverageReward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Vanishing discount, bias span, and Blackwell stability

`AverageReward` records what a solution of `bellman M 1 w = w + g` determines.
This file connects that additive solution to the discounted values `V_β` of
`StochasticBellman.valueFunction`.

* `discounted_gain_approx`: `|(1 - β) V_β(s) - g| ≤ (1 - β) D` whenever `D`
  bounds the span of `w`. No mixing hypothesis is used.
* `discounted_bias_span`: under `RowBound M k`,
  `span(w - β V_β) ≤ (1 - β) D / (1 - β k)`. The proof applies
  `bridge_span` to the average-reward bias.
* `discounted_bias_approx` and `discounted_bias_tendsto`: the normalized
  discounted bias `V_β(s) - V_β(o)` converges uniformly to `w(s) - w(o)`.
* `greedy_discount_gap` and `policy_stable_on_interval`: an average-reward
  greedy action with a strictly positive gap `m` remains optimal for every
  discount above an explicit threshold. The threshold uses the actual
  chosen-versus-rival total variation and the certified bias-error bound,
  through `bridge_gap`.

Value convergence, policy stability on a certified interval, and exact
Blackwell optimality are distinct. The first needs only an additive solution.
The second is a sufficient test and can start later than the true switch.
The third is the existence of some neighbourhood of discount one on which a
policy is optimal; a positive average-reward margin supplies one such
neighbourhood, but the computed threshold need not be sharp.

## References

* David Blackwell (1962), *Discrete dynamic programming*, Ann. Math. Statist.
  33, 719–726. Discounted optimality near discount one.
* David Blackwell (1965), *Discounted dynamic programming*, Ann. Math. Statist.
  36, 226–235.
* Abraham Berman and Robert J. Plemmons (1994), or standard treatments in
  Puterman (1994), *Markov Decision Processes*, Chapter 8, and Bertsekas
  (2012), *Dynamic Programming and Optimal Control*, Vol. II, §5.1–§5.3.
  Laurent expansions and the vanishing-discount limit.
* The Abel comparison of discounted and average payoffs is classical; the
  sequence-level form in this library is the subject of #1050 and #1066 and is
  not reused here.

The gain and bias limits are classical. The contribution is a finite-state
Lean interface that reuses `Model`, `valueFunction`, `RowBound`, `bridge_span`
and `bridge_gap`, with quantitative constants sharp enough to certify a
discount interval.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal Filter
open scoped Topology

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A)

/-! ### Discounted scores against the undiscounted score -/

/-- Discounting the continuation subtracts `(1 - β)` times its expectation. -/
theorem score_eq_undiscounted_sub (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) :
    score M β v s a =
      score M 1 v s a - (1 - (β : ℝ)) * (M.row s a).expect v := by
  simp only [score, NNReal.coe_one, one_mul]
  ring

theorem tv_nonneg (p q : FinDist S) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-! ### Super- and subsolutions of the discounted equation -/

/-- A supersolution of the discounted Bellman equation lies above the value. -/
theorem valueFunction_le_of_bellman_le (β : ℝ≥0) (hβ : β < 1) {u : S → ℝ}
    (h : ∀ s, bellman M β u s ≤ u s) (s : S) :
    valueFunction M β hβ s ≤ u s := by
  have iter (n : ℕ) : ∀ t, (bellman M β)^[n] u t ≤ u t := by
    induction n with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply']
      exact (bellman_mono M β ih t).trans (h t)
  have ht := (contracts M β hβ).tendsto_iterate_fixedPoint u
  have hs : Tendsto (fun n : ℕ => (bellman M β)^[n] u s) atTop
      (𝓝 (valueFunction M β hβ s)) :=
    ((continuous_apply s).tendsto _).comp ht
  exact le_of_tendsto hs (Eventually.of_forall fun n => iter n s)

/-- A subsolution of the discounted Bellman equation lies below the value. -/
theorem le_valueFunction_of_le_bellman (β : ℝ≥0) (hβ : β < 1) {u : S → ℝ}
    (h : ∀ s, u s ≤ bellman M β u s) (s : S) :
    u s ≤ valueFunction M β hβ s := by
  have iter (n : ℕ) : ∀ t, u t ≤ (bellman M β)^[n] u t := by
    induction n with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply']
      exact (h t).trans (bellman_mono M β ih t)
  have ht := (contracts M β hβ).tendsto_iterate_fixedPoint u
  have hs : Tendsto (fun n : ℕ => (bellman M β)^[n] u s) atTop
      (𝓝 (valueFunction M β hβ s)) :=
    ((continuous_apply s).tendsto _).comp ht
  exact ge_of_tendsto hs (Eventually.of_forall fun n => iter n s)

/-! ### One-step residual of an average-reward bias -/

/-- Applying the discounted operator to an average-reward bias produces a
residual of size at most `(1 - β)` times the bias range. No mixing is used. -/
theorem bellman_bias_bounds [Nonempty S] (β : ℝ≥0) (hβ : (β : ℝ) ≤ 1)
    (w : S → ℝ) (g l u : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (s : S) :
    w s + g - (1 - (β : ℝ)) * u ≤ bellman M β w s ∧
      bellman M β w s ≤ w s + g - (1 - (β : ℝ)) * l := by
  have hβ0 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr hβ
  constructor
  · obtain ⟨a, ha, he⟩ := attained M 1 w s
    have hscore : score M 1 w s a = w s + g := he.symm.trans (sol s)
    have hexp : (M.row s a).expect w ≤ u :=
      (M.row s a).expect_mono w (fun _ => u) hu |>.trans_eq
        ((M.row s a).expect_const u)
    have hdisc := score_eq_undiscounted_sub M β w s a
    have hle := score_le_bellman M β w s ha
    have : w s + g - (1 - (β : ℝ)) * u ≤ score M β w s a := by
      rw [hdisc, hscore]
      nlinarith only [hexp, hβ0]
    exact this.trans hle
  · obtain ⟨a, ha, he⟩ := attained M β w s
    have hscore1 : score M 1 w s a ≤ w s + g := by
      have := score_le_bellman M 1 w s ha
      rwa [sol] at this
    have hexp : l ≤ (M.row s a).expect w :=
      ((M.row s a).expect_const l).symm.trans_le
        ((M.row s a).expect_mono (fun _ => l) w hl)
    have hdisc := score_eq_undiscounted_sub M β w s a
    rw [he, hdisc]
    nlinarith only [hscore1, hexp, hβ0]

/-! ### Uniform gain approximation -/

/-- **Uniform gain approximation.** If `w` solves the average-reward equation
and `l ≤ w ≤ u`, then `|(1 - β) V_β(s) - g| ≤ (1 - β) (u - l)`. Mixing is not
required. -/
theorem discounted_gain_approx [Nonempty S] (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g l u : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (s : S) :
    |(1 - (β : ℝ)) * valueFunction M β hβ s - g| ≤ (1 - (β : ℝ)) * (u - l) := by
  have hβ1 : (β : ℝ) < 1 := hβ
  have hpos : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ1
  have hβle : (β : ℝ) ≤ 1 := hβ1.le
  let cUp := -l + g / (1 - (β : ℝ))
  let cLo := -u + g / (1 - (β : ℝ))
  let uUp := fun i => cUp + w i
  let uLo := fun i => cLo + w i
  have hTw := bellman_bias_bounds M β hβle w g l u sol hl hu
  have hsuper : ∀ t, bellman M β uUp t ≤ uUp t := by
    intro t
    have hshift := bellman_const_add M β cUp w t
    have hle := (hTw t).2
    dsimp only [uUp]
    rw [hshift]
    have hc : g - (1 - (β : ℝ)) * l + (β : ℝ) * cUp = cUp := by
      dsimp only [cUp]
      field_simp [hpos.ne']
      ring
    linarith only [hle, hc]
  have hsub : ∀ t, uLo t ≤ bellman M β uLo t := by
    intro t
    have hshift := bellman_const_add M β cLo w t
    have hge := (hTw t).1
    dsimp only [uLo]
    rw [hshift]
    have hc : g - (1 - (β : ℝ)) * u + (β : ℝ) * cLo = cLo := by
      dsimp only [cLo]
      field_simp [hpos.ne']
      ring
    linarith only [hge, hc]
  have hVle := valueFunction_le_of_bellman_le M β hβ hsuper s
  have hVge := le_valueFunction_of_le_bellman M β hβ hsub s
  have hupper : (1 - (β : ℝ)) * valueFunction M β hβ s - g ≤
      (1 - (β : ℝ)) * (w s - l) := by
    have := mul_le_mul_of_nonneg_left hVle hpos.le
    dsimp only [uUp, cUp] at this
    field_simp [hpos.ne'] at this
    linarith only [this]
  have hlower : g - (1 - (β : ℝ)) * valueFunction M β hβ s ≤
      (1 - (β : ℝ)) * (u - w s) := by
    have := mul_le_mul_of_nonneg_left hVge hpos.le
    dsimp only [uLo, cLo] at this
    field_simp [hpos.ne'] at this
    linarith only [this]
  have hwspan_u : w s - l ≤ u - l := by linarith only [hu s]
  have hwspan_l : u - w s ≤ u - l := by linarith only [hl s]
  have hβ0 : 0 ≤ 1 - (β : ℝ) := hpos.le
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hwspan_l hβ0
    linarith only [hlower, this]
  · have := mul_le_mul_of_nonneg_left hwspan_u hβ0
    linarith only [hupper, this]

/-- The same bound written with a span hypothesis. -/
theorem discounted_gain_approx_span [Nonempty S] (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (s : S) :
    |(1 - (β : ℝ)) * valueFunction M β hβ s - g| ≤ (1 - (β : ℝ)) * D := by
  obtain ⟨imax, _, himax⟩ :=
    Finset.exists_max_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  obtain ⟨imin, _, himin⟩ :=
    Finset.exists_min_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  have hspan : w imax - w imin ≤ D := hD imax imin
  have := discounted_gain_approx M β hβ w g (w imin) (w imax) sol
    (fun i => himin i (Finset.mem_univ _))
    (fun i => himax i (Finset.mem_univ _)) s
  have hβ0 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le)
  exact this.trans (mul_le_mul_of_nonneg_left hspan hβ0)

/-- Normalized discounted values converge to the gain as `β → 1⁻`. -/
theorem discounted_gain_tendsto [Nonempty S] (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (hD : ∀ i j, w i - w j ≤ D)
    (s : S) :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then (1 - (β : ℝ)) * valueFunction M β hβ s else g)
      (𝓝[<] 1) (𝓝 g) := by
  have hDnn : 0 ≤ D := by
    obtain ⟨i⟩ := ‹Nonempty S›
    linarith only [hD i i]
  have hD1 : 0 < D + 1 := by linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ : ℝ := min 1 (ε / (D + 1))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hD1)
  have hδle : δ ≤ 1 := min_le_left _ _
  let β0 : ℝ≥0 := ⟨1 - δ, sub_nonneg.mpr hδle⟩
  have hβ0 : β0 < 1 := NNReal.coe_lt_coe.mp (by
    change 1 - δ < 1
    linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT hβ0) ?_
  intro β hβ
  have hβ1 : β < 1 := hβ.2
  simp only [Set.mem_ofPred_eq, hβ1, ↓reduceDIte, Real.dist_eq]
  have hbound := discounted_gain_approx_span M β hβ1 w g D sol hD s
  have hβgt : 1 - δ < (β : ℝ) := NNReal.coe_lt_coe.mp hβ.1
  have h1β : 1 - (β : ℝ) < δ := by linarith
  have hclose : (1 - (β : ℝ)) * D < ε := by
    have hle : (1 - (β : ℝ)) * D ≤ (1 - (β : ℝ)) * (D + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hβ1.le)
    have hmul : (1 - (β : ℝ)) * (D + 1) < δ * (D + 1) :=
      mul_lt_mul_of_pos_right h1β hD1
    have hδε : δ * (D + 1) ≤ ε := by
      have : δ ≤ ε / (D + 1) := min_le_right _ _
      exact (le_div_iff₀ hD1).mp this
    linarith
  exact lt_of_le_of_lt hbound hclose

/-! ### Bias defect and the sharp span bound -/

/-- The continuation defect of an average-reward bias is affine in the bias. -/
theorem defect_of_average_solution (β : ℝ≥0) (w : S → ℝ) (g : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (s : S) :
    defect M w (β : ℝ) s = (1 - (β : ℝ)) * w s - (β : ℝ) * g := by
  unfold defect
  rw [sol]
  ring

/-- Pairwise defect gaps of an average-reward bias are `(1 - β)` times bias gaps. -/
theorem defect_span_of_average_solution (β : ℝ≥0) (hβ : (β : ℝ) ≤ 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (i j : S) :
    defect M w (β : ℝ) i - defect M w (β : ℝ) j ≤ (1 - (β : ℝ)) * D := by
  rw [defect_of_average_solution M β w g sol, defect_of_average_solution M β w g sol]
  have hβ0 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr hβ
  have := mul_le_mul_of_nonneg_left (hD i j) hβ0
  linarith only [this]

/-- **Sharp bias-span bound.** Under a cross-row total-variation bound,
`span(w - β V_β) ≤ (1 - β) D / (1 - β k)`. -/
theorem discounted_bias_span {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (β : ℝ≥0) (hβ : β < 1) (hc : (β : ℝ) * k < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (x y : S) :
    (w x - (β : ℝ) * valueFunction M β hβ x) -
        (w y - (β : ℝ) * valueFunction M β hβ y) ≤
      (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) := by
  have hfix : ∀ i, bellman M β (valueFunction M β hβ) i =
      valueFunction M β hβ i + 0 := by
    intro i
    rw [add_zero]
    exact congrFun (fixed M β hβ) i
  exact bridge_span M β hk mix w (valueFunction M β hβ) 0 hfix hc
    (defect_span_of_average_solution M β hβ.le w g D sol hD) x y

/-- Normalized discounted bias versus the average-reward bias, for `β > 0`. -/
theorem discounted_bias_approx {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (β : ℝ≥0) (hβ : β < 1) (hβ0 : 0 < (β : ℝ)) (hc : (β : ℝ) * k < 1)
    (w : S → ℝ) (g D : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (s o : S) :
    |(valueFunction M β hβ s - valueFunction M β hβ o) - (w s - w o)| ≤
      ((1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) +
        (1 - (β : ℝ)) * (D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k))) /
        (β : ℝ) := by
  let err := (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k)
  have hden : 0 < 1 - (β : ℝ) * k := sub_pos.mpr hc
  have herr0 : 0 ≤ err :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hβ.le) hD0) hden.le
  have hspan := discounted_bias_span M hk mix β hβ hc w g D sol hD s o
  have hspan' := discounted_bias_span M hk mix β hβ hc w g D sol hD o s
  have hβspan : |(w s - w o) - (β : ℝ) *
      (valueFunction M β hβ s - valueFunction M β hβ o)| ≤ err := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hspan']
    · linarith only [hspan]
  have hVdiff : |(β : ℝ) * (valueFunction M β hβ s - valueFunction M β hβ o)| ≤
      |w s - w o| + err := by
    have := abs_sub_le (0 : ℝ)
      ((w s - w o) - (β : ℝ) *
        (valueFunction M β hβ s - valueFunction M β hβ o))
      (w s - w o)
    -- |β ΔV| = |(wΔ) - ((wΔ) - β ΔV)| ≤ |wΔ| + err
    have hrew : (β : ℝ) * (valueFunction M β hβ s - valueFunction M β hβ o) =
        (w s - w o) - ((w s - w o) - (β : ℝ) *
          (valueFunction M β hβ s - valueFunction M β hβ o)) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (add_le_add_right hβspan _)
  have hw : |w s - w o| ≤ D := abs_le.mpr ⟨by linarith only [hD o s], hD s o⟩
  have hV : |valueFunction M β hβ s - valueFunction M β hβ o| ≤
      (D + err) / (β : ℝ) := by
    have hmul : (β : ℝ) *
        |valueFunction M β hβ s - valueFunction M β hβ o| ≤ D + err := by
      have := hVdiff
      rw [abs_mul, abs_of_pos hβ0] at this
      linarith only [this, hw]
    exact (le_div_iff₀ hβ0).mpr (by linarith only [hmul])
  have hsplit :
      |(valueFunction M β hβ s - valueFunction M β hβ o) - (w s - w o)| ≤
        |valueFunction M β hβ s - valueFunction M β hβ o| * (1 - (β : ℝ)) +
          err := by
    have h1 : (valueFunction M β hβ s - valueFunction M β hβ o) - (w s - w o) =
        (1 - (β : ℝ)) * (valueFunction M β hβ s - valueFunction M β hβ o) +
          ((β : ℝ) * (valueFunction M β hβ s - valueFunction M β hβ o) -
            (w s - w o)) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have hβ1 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr hβ.le
    rw [abs_mul, abs_of_nonneg hβ1, mul_comm]
    have hneg : |(β : ℝ) * (valueFunction M β hβ s - valueFunction M β hβ o) -
        (w s - w o)| = |(w s - w o) - (β : ℝ) *
          (valueFunction M β hβ s - valueFunction M β hβ o)| := abs_sub_comm _ _
    rw [hneg]
    linarith only [hβspan]
  have hβ1 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr hβ.le
  have := mul_le_mul_of_nonneg_right hV hβ1
  have hfinal : |valueFunction M β hβ s - valueFunction M β hβ o| *
      (1 - (β : ℝ)) + err ≤
      ((D + err) / (β : ℝ)) * (1 - (β : ℝ)) + err := by
    linarith only [this]
  have hβne : (β : ℝ) ≠ 0 := hβ0.ne'
  have hclear :
      (((D + err) / (β : ℝ)) * (1 - (β : ℝ)) + err) * (β : ℝ) =
        (D + err) * (1 - (β : ℝ)) + err * (β : ℝ) := by
    rw [add_mul, mul_assoc, mul_comm (1 - (β : ℝ)) (β : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ hβne]
  have hnum :
      (D + err) * (1 - (β : ℝ)) + err * (β : ℝ) ≤
        err + (1 - (β : ℝ)) * (D + err) := by
    have hβle : (β : ℝ) ≤ 1 := hβ.le
    nlinarith only [herr0, hβle]
  have hcmp :
      ((D + err) / (β : ℝ)) * (1 - (β : ℝ)) + err ≤
        (err + (1 - (β : ℝ)) * (D + err)) / (β : ℝ) := by
    refine (le_div_iff₀ hβ0).2 ?_
    rw [hclear]
    exact hnum
  have hgoal :
      |(valueFunction M β hβ s - valueFunction M β hβ o) - (w s - w o)| ≤
        (err + (1 - (β : ℝ)) * (D + err)) / (β : ℝ) :=
    (hsplit.trans hfinal).trans hcmp
  refine hgoal.trans_eq ?_
  dsimp only [err]

/-- Uniform convergence of normalized discounted bias as `β → 1⁻`. -/
theorem discounted_bias_tendsto [Nonempty S] {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (hD : ∀ i j, w i - w j ≤ D)
    (s o : S) :
    Tendsto (fun β : ℝ≥0 =>
        if hβ : β < 1 then
          valueFunction M β hβ s - valueFunction M β hβ o
        else w s - w o)
      (𝓝[<] 1) (𝓝 (w s - w o)) := by
  have hD0 : 0 ≤ D := by linarith only [hD s s]
  have hkpos : 0 < 1 - k := sub_pos.mpr hk1
  let C := (D / (1 - k) + (D + D / (1 - k))) / (1 / 2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hC1 : 0 < C + 1 := by linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ : ℝ := min (1 / 2) (ε / (C + 1))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hC1)
  have hδle : δ ≤ 1 / 2 := min_le_left _ _
  let β0 : ℝ≥0 := ⟨1 - δ, by linarith⟩
  have hβ0lt : β0 < 1 := NNReal.coe_lt_coe.mp (by
    change 1 - δ < 1
    linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT hβ0lt) ?_
  intro β hβ
  have hβ1 : β < 1 := hβ.2
  simp only [Set.mem_ofPred_eq, hβ1, ↓reduceDIte, Real.dist_eq]
  have hβgt : 1 - δ < (β : ℝ) := NNReal.coe_lt_coe.mp hβ.1
  have hβhalf : (1 / 2 : ℝ) < (β : ℝ) := by linarith
  have hβpos : 0 < (β : ℝ) := lt_trans (by norm_num) hβhalf
  have hc : (β : ℝ) * k < 1 :=
    (mul_le_of_le_one_left hk hβ1.le).trans_lt hk1
  have hbound :=
    discounted_bias_approx M hk mix β hβ1 hβpos hc w g D sol hD hD0 s o
  have h1β : 1 - (β : ℝ) < δ := by linarith
  have hden : 1 - k ≤ 1 - (β : ℝ) * k := by
    have : (β : ℝ) * k ≤ k := mul_le_of_le_one_left hk hβ1.le
    linarith
  have herr : (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) ≤
      (1 - (β : ℝ)) * (D / (1 - k)) := by
    have hnum : 0 ≤ (1 - (β : ℝ)) * D :=
      mul_nonneg (sub_nonneg.mpr hβ1.le) hD0
    have := div_le_div_of_nonneg_left hnum hkpos hden
    have hrew : (1 - (β : ℝ)) * D / (1 - k) =
        (1 - (β : ℝ)) * (D / (1 - k)) := by ring
    rwa [hrew] at this
  have hfrac : (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) ≤ D / (1 - k) := by
    have hle1 : (1 - (β : ℝ)) * D ≤ D :=
      mul_comm D (1 - (β : ℝ)) ▸
        mul_le_of_le_one_right hD0 (sub_le_self 1 β.coe_nonneg)
    have hden' : 0 < 1 - (β : ℝ) * k := sub_pos.mpr hc
    have := div_le_div_of_nonneg_left hD0 hkpos hden
    exact (div_le_div_of_nonneg_right hle1 hden'.le).trans this
  have hinner : D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) ≤ D + D / (1 - k) := by
    linarith only [hfrac]
  have hnum :
      (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) +
        (1 - (β : ℝ)) * (D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k)) ≤
      (1 - (β : ℝ)) * (D / (1 - k) + (D + D / (1 - k))) := by
    have h2 := mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr hβ1.le)
    have hsum :
        (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) +
          (1 - (β : ℝ)) * (D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k)) ≤
        (1 - (β : ℝ)) * (D / (1 - k)) +
          (1 - (β : ℝ)) * (D + D / (1 - k)) :=
      add_le_add herr h2
    have hrew : (1 - (β : ℝ)) * (D / (1 - k)) +
        (1 - (β : ℝ)) * (D + D / (1 - k)) =
        (1 - (β : ℝ)) * (D / (1 - k) + (D + D / (1 - k))) := by ring
    exact hsum.trans_eq hrew
  have hdiv := div_le_div_of_nonneg_right hnum hβpos.le
  have hhalf : 1 / (β : ℝ) ≤ 2 := by
    have hle : 1 / (β : ℝ) ≤ 1 / (1 / 2) :=
      one_div_le_one_div_of_le (by norm_num) hβhalf.le
    have htwo : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rwa [htwo] at hle
  have hposK : 0 ≤ D / (1 - k) + (D + D / (1 - k)) := by
    have : 0 ≤ D / (1 - k) := div_nonneg hD0 hkpos.le
    linarith
  have hCbound :
      ((1 - (β : ℝ)) * D / (1 - (β : ℝ) * k) +
        (1 - (β : ℝ)) * (D + (1 - (β : ℝ)) * D / (1 - (β : ℝ) * k))) /
        (β : ℝ) ≤ (1 - (β : ℝ)) * C := by
    have hmul := mul_le_mul_of_nonneg_left hhalf
      (mul_nonneg (sub_nonneg.mpr hβ1.le) hposK)
    have hrew : ((1 - (β : ℝ)) * (D / (1 - k) + (D + D / (1 - k)))) / (β : ℝ) =
        (1 - (β : ℝ)) * (D / (1 - k) + (D + D / (1 - k))) * (1 / (β : ℝ)) := by
      ring
    have hrewC : (1 - (β : ℝ)) * C =
        (1 - (β : ℝ)) * (D / (1 - k) + (D + D / (1 - k))) * 2 := by
      dsimp only [C]
      ring
    rw [hrewC]
    exact hdiv.trans (hrew ▸ hmul)
  have hδε : δ * (C + 1) ≤ ε :=
    (le_div_iff₀ hC1).mp (min_le_right _ _)
  have hsmall : (1 - (β : ℝ)) * C < ε := by
    have hle : (1 - (β : ℝ)) * C ≤ (1 - (β : ℝ)) * (C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hβ1.le)
    have hlt : (1 - (β : ℝ)) * (C + 1) < δ * (C + 1) :=
      mul_lt_mul_of_pos_right h1β hC1
    linarith
  exact lt_of_le_of_lt (hbound.trans hCbound) hsmall

/-! ### Explicit Blackwell-stability threshold -/

/-- Explicit discount threshold transferring an average-reward margin `m`.
The numerator and denominator use the actual total variation `τ`. -/
def stabilityThreshold (τ D k m : ℝ) : ℝ :=
  if τ * D ≤ m then 0 else (τ * D - m) / (τ * D - m * k)

theorem stabilityThreshold_nonneg {τ D k m : ℝ} (_hτ : 0 ≤ τ) (_hD : 0 ≤ D)
    (_hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m) :
    0 ≤ stabilityThreshold τ D k m := by
  unfold stabilityThreshold
  split_ifs with h
  · exact le_rfl
  · have hlt : m < τ * D := lt_of_not_ge h
    have hden : 0 < τ * D - m * k := by
      have : m * k < m := mul_lt_of_lt_one_right hm hk1
      linarith
    exact div_nonneg (sub_nonneg.mpr hlt.le) hden.le

theorem stabilityThreshold_lt_one {τ D k m : ℝ} (_hτ : 0 ≤ τ) (_hD : 0 ≤ D)
    (_hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m) :
    stabilityThreshold τ D k m < 1 := by
  unfold stabilityThreshold
  split_ifs with h
  · exact zero_lt_one
  · have hlt : m < τ * D := lt_of_not_ge h
    have hden : 0 < τ * D - m * k := by
      have : m * k < m := mul_lt_of_lt_one_right hm hk1
      linarith
    have hnum : τ * D - m < τ * D - m * k := by
      have : m * k < m := mul_lt_of_lt_one_right hm hk1
      linarith
    exact (div_lt_one hden).mpr hnum

/-- Above the threshold, the certified bias error cannot erase the margin. -/
theorem margin_survives_of_threshold {τ D k m β : ℝ}
    (_hτ : 0 ≤ τ) (_hD : 0 ≤ D) (_hk : 0 ≤ k) (hk1 : k < 1) (hm : 0 < m)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthr : stabilityThreshold τ D k m ≤ β) :
    τ * ((1 - β) * D) ≤ m * (1 - β * k) := by
  have hrearr : τ * D - m ≤ β * (τ * D - m * k) →
      τ * ((1 - β) * D) ≤ m * (1 - β * k) := by
    intro h
    linarith only [h]
  apply hrearr
  unfold stabilityThreshold at hthr
  split_ifs at hthr with hle
  · -- τ D ≤ m
    by_cases hsign : 0 ≤ τ * D - m * k
    · have : 0 ≤ β * (τ * D - m * k) := mul_nonneg hβ0 hsign
      linarith
    · have hneg : τ * D - m * k < 0 := lt_of_not_ge hsign
      have : β * (τ * D - m * k) ≥ 1 * (τ * D - m * k) :=
        mul_le_mul_of_nonpos_right hβ1 hneg.le
      have hmk : m * k ≤ m := mul_le_of_le_one_right hm.le hk1.le
      linarith
  · have hlt : m < τ * D := lt_of_not_ge hle
    have hden : 0 < τ * D - m * k := by
      have : m * k < m := mul_lt_of_lt_one_right hm hk1
      linarith
    have := (div_le_iff₀ hden).mp hthr
    linarith

/-- An average-reward gap of size `m > 0` survives at every discount above the
explicit threshold built from the actual row distance. -/
theorem greedy_discount_gap {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D m : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (hm : 0 < m)
    (s : S) (a b : A)
    (hgap : m ≤ gap M 1 w s a b)
    (hthr : stabilityThreshold (tv (M.row s a) (M.row s b)) D k m ≤ (β : ℝ)) :
    0 ≤ gap M β (valueFunction M β hβ) s a b := by
  have hc : (β : ℝ) * k < 1 :=
    (mul_le_of_le_one_left hk (show (β : ℝ) ≤ 1 from hβ.le)).trans_lt hk1
  have hfix : ∀ i, bellman M β (valueFunction M β hβ) i =
      valueFunction M β hβ i + 0 := by
    intro i
    rw [add_zero]
    exact congrFun (fixed M β hβ) i
  have hτ : 0 ≤ tv (M.row s a) (M.row s b) := tv_nonneg _ _
  have hsurv := margin_survives_of_threshold hτ hD0 hk hk1 hm
    β.coe_nonneg hβ.le hthr
  have htest : MarginTest M w k (β : ℝ) s a b 0 := by
    intro i j
    have hdef := defect_span_of_average_solution M β hβ.le w g D sol hD i j
    have hmul := mul_le_mul_of_nonneg_left hdef hτ
    have hgap0 : m ≤ gap M 1 w s a b - 0 := by linarith only [hgap]
    have hscale := mul_le_mul_of_nonneg_left hgap0 (sub_nonneg.mpr hc.le)
    linarith only [hmul, hsurv, hscale]
  exact bridge_gap M β hk mix w (valueFunction M β hβ) 0 hfix hc s a b 0 htest

/-- A stationary policy whose average-reward gaps are uniformly positive is
discounted optimal on the interval above the worst pairwise threshold. -/
theorem policy_stable_on_interval {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) (g D m : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    (hD : ∀ i j, w i - w j ≤ D) (hD0 : 0 ≤ D) (hm : 0 < m)
    (π : S → A) (hπ : ∀ s, π s ∈ M.menu s)
    (hgap : ∀ s b, b ∈ M.menu s → b ≠ π s → m ≤ gap M 1 w s (π s) b)
    (hthr : ∀ s b, b ∈ M.menu s → b ≠ π s →
      stabilityThreshold (tv (M.row s (π s)) (M.row s b)) D k m ≤ (β : ℝ))
    (s : S) :
    policyStep M β π (valueFunction M β hβ) s =
      valueFunction M β hβ s := by
  have hopt : ∀ b ∈ M.menu s,
      score M β (valueFunction M β hβ) s b ≤
        score M β (valueFunction M β hβ) s (π s) := by
    intro b hb
    by_cases hsame : b = π s
    · simp [hsame]
    · have := greedy_discount_gap M hk hk1 mix β hβ w g D m sol hD hD0 hm
        s (π s) b (hgap s b hb hsame) (hthr s b hb hsame)
      unfold gap at this
      linarith only [this]
  have hle := score_le_bellman M β (valueFunction M β hβ) s (hπ s)
  have hge : bellman M β (valueFunction M β hβ) s ≤
      score M β (valueFunction M β hβ) s (π s) :=
    Finset.sup'_le _ _ hopt
  have hfix := congrFun (fixed M β hβ) s
  unfold policyStep
  linarith only [hle, hge, hfix]

/-- At margin zero the threshold formula returns one whenever the rows and
bias are non-degenerate, so no discount below one is certified. -/
theorem stabilityThreshold_zero_margin {τ D k : ℝ} (h : 0 < τ * D) :
    stabilityThreshold τ D k 0 = 1 := by
  have hnot : ¬ τ * D ≤ 0 := not_le.mpr h
  simp [stabilityThreshold, hnot, div_self h.ne']

end MathEconLib.DynamicProgramming.StochasticBellman
