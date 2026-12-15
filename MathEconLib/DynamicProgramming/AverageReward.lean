/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Average-reward Bellman equations on finite state spaces

Uniform overlap of feasible transition rows contracts the span of differences.
Subtracting the value at a reference state gives an operator whose sufficiently
high iterate contracts in the ordinary sup norm. The reference state fixes the
additive ambiguity of the bias. The gain is independent of this choice.

The action test concerns maximizers of the Bellman equation. It uses the distance
between the two competing rows for the local comparison.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.AverageReward

open MathEconLib.Probability Function NNReal

variable {S A : Type*} [Fintype S]

/-- Half the L1 distance of two finite transition rows. -/
noncomputable def rowTV (p q : FinDist S) : ℝ :=
  (∑ x, |p.pmf x - q.pmf x|) / 2

/-- Each state's bias plus gain is the maximum reward plus expected next bias. -/
def IsSolution (F : S → Finset A) (P : S → A → FinDist S) (r : S → A → ℝ)
    (w : S → ℝ) (g : ℝ) : Prop :=
  ∀ i, (∃ a ∈ F i, w i + g = r i a + (P i a).expect w) ∧
    ∀ a ∈ F i, r i a + (P i a).expect w ≤ w i + g

private theorem tv_nonneg (p q : FinDist S) : 0 ≤ rowTV p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

private theorem range_bound (p q : FinDist S) (v : S → ℝ) {l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u) :
    p.expect v - q.expect v ≤ rowTV p q * (u - l) := by
  let c := (u + l) / 2
  let f := fun x ↦ v x - c
  have shift (D : FinDist S) : D.expect f = D.expect v - c := by
    change D.expect (fun x ↦ v x - (fun _ : S ↦ c) x) = _
    rw [D.expect_sub, D.expect_const]
  have hc : p.expect v - q.expect v = p.expect f - q.expect f := by
    rw [shift, shift]
    ring
  rw [hc]
  unfold rowTV
  rw [show (∑ x, |p.pmf x - q.pmf x|) / 2 * (u - l) =
      (∑ x, |p.pmf x - q.pmf x|) * ((u - l) / 2) by ring]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hf : |f x| ≤ (u - l) / 2 := by
    dsimp only [f, c]
    exact abs_le.mpr ⟨by linarith [(hv x).1], by linarith [(hv x).2]⟩
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _))

private theorem row_bound (o : S) (p q : FinDist S) (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) :
    (p.expect v - p.expect w) - (q.expect v - q.expect w) ≤ rowTV p q * d := by
  let e := fun x ↦ v x - w x
  have hn : (Finset.univ : Finset S).Nonempty := ⟨o, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ e hn
  have hb : ∀ x, e j ≤ e x ∧ e x ≤ d + e j :=
    fun x ↦ ⟨hj x (Finset.mem_univ _), sub_le_iff_le_add.mp (h x j)⟩
  have hh := range_bound p q e hb
  rw [add_sub_cancel_right] at hh
  rw [← p.expect_sub, ← q.expect_sub]
  exact hh

private theorem fixed_of_span (o : S) (B : (S → ℝ) → S → ℝ) {κ : ℝ}
    (hk : 0 ≤ κ) (hk' : κ < 1) (ho : ∀ v, B v o = 0)
    (hc : ∀ v w : S → ℝ, ∀ d : ℝ, (∀ i j, (v i - w i) - (v j - w j) ≤ d) →
      ∀ i j, (B v i - B w i) - (B v j - B w j) ≤ κ * d) :
    ∃ w, B w = w := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hk'
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn
    norm_num at hn
  let K : ℝ≥0 := ⟨κ ^ n * 2, mul_nonneg (pow_nonneg hk _) (by norm_num)⟩
  have hcon : ContractingWith K (B^[n]) := by
    refine ⟨show κ ^ n * 2 < (1 : ℝ) by linarith, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have hi (m : ℕ) (i j : S) :
        (B^[m] v i - B^[m] w i) - (B^[m] v j - B^[m] w j) ≤ κ ^ m * (2 * ‖v - w‖) := by
      induction m generalizing i j with
      | zero =>
        have h (x : S) : |v x - w x| ≤ ‖v - w‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (v - w) x
        simp only [iterate_zero_apply, pow_zero, one_mul]
        linarith [(abs_le.mp (h i)).2, (abs_le.mp (h j)).1]
      | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
        exact hc _ _ _ ih i j
    have hz (x : S → ℝ) : B^[n] x o = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [hm, iterate_succ_apply', ho]
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))]
    intro i
    change ‖B^[n] v i - B^[n] w i‖ ≤ κ ^ n * 2 * ‖v - w‖
    have h₁ := hi n i o
    have h₂ := hi n o i
    rw [hz, hz] at h₁ h₂
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let w := ContractingWith.fixedPoint _ hcon
  have hw : B^[n] w = w := hcon.fixedPoint_isFixedPt
  refine ⟨w, hcon.fixedPoint_unique ?_⟩
  change B^[n] (B w) = B w
  rw [← iterate_succ_apply, iterate_succ_apply', hw]

end MathEconLib.DynamicProgramming.AverageReward
