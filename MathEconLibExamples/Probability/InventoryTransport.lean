/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.QuantileCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Inventory regret under demand transport

Compare two stock decisions before changing the demand law. Moving demand one
unit changes the difference of losses by at most the sum of the shortage and
surplus rates. A shared feasible set can be arbitrary, even nonconvex.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.InventoryTransport

open MathEconLib.Probability MathEconLib.Probability.FinDist Finset

/-- Linear shortage and surplus penalties at stock x and realized demand d. -/
def loss (u o x d : ℝ) : ℝ := u * max (d - x) 0 + o * max (x - d) 0

private theorem increment {u o a b : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (x : ℝ) (h : a ≤ b) :
    -(o * (b - a)) ≤ loss u o x b - loss u o x a ∧
      loss u o x b - loss u o x a ≤ u * (b - a) := by
  have hs : 0 ≤ u + o := add_nonneg hu ho
  rcases le_total b x with hb | hb
  · have ha := h.trans hb
    rw [loss, loss, max_eq_right (sub_nonpos.mpr hb), max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr ha)]
    constructor <;> linarith [mul_nonneg hs (sub_nonneg.mpr h)]
  rcases le_total x a with ha | ha
  · rw [loss, loss, max_eq_left (sub_nonneg.mpr hb), max_eq_right (sub_nonpos.mpr hb),
      max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr ha)]
    constructor <;> linarith [mul_nonneg hs (sub_nonneg.mpr h)]
  rw [loss, loss, max_eq_left (sub_nonneg.mpr hb), max_eq_right (sub_nonpos.mpr hb),
    max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr ha)]
  constructor <;> linarith [mul_nonneg hs (sub_nonneg.mpr hb), mul_nonneg hs (sub_nonneg.mpr ha)]

theorem comparison {u o : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (x y a b : ℝ) :
    loss u o x b - loss u o y b ≤
      loss u o x a - loss u o y a + (u + o) * |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(increment hu ho x h).2, (increment hu ho y h).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(increment hu ho x h).1, (increment hu ho y h).2]

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Demand indexed by an ordered grid with top level b and gap lengths w. -/
def demand (b : ℝ) (w : α → ℝ) (i : α) : ℝ :=
  b - ∑ a, w a * (if i < a then 1 else 0)

private theorem gap (b : ℝ) (w : α → ℝ) {i j : α} (h : i ≤ j) :
    demand b w j - demand b w i = ∑ a, w a * |cutSign a i j| := by
  rw [demand, demand, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have hn : 0 ≤ cutSign a i j := by
    by_cases hj : j < a
    · simp [cutSign, hj, lt_of_le_of_lt h hj]
    · simp [cutSign, hj]; split <;> norm_num
  rw [abs_of_nonneg hn, cutSign, mul_sub]

/-- The path metric used by quantile transport is the ordinary absolute
difference in demand, including when adjacent labels coincide. -/
theorem distance_eq (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (i j : α) :
    |demand b w i - demand b w j| = ∑ a, w a * |cutSign a i j| := by
  have hn (k l : α) : 0 ≤ ∑ a, w a * |cutSign a k l| :=
    sum_nonneg fun a _ ↦ mul_nonneg (hw a) (abs_nonneg _)
  rcases le_total i j with h | h
  · rw [abs_sub_comm, gap b w h, abs_of_nonneg (hn i j)]
  · rw [gap b w h, abs_of_nonneg (hn j i)]
    exact sum_congr rfl fun a _ ↦ by rw [cutSign, cutSign, abs_sub_comm]

/-- Expected inventory loss under a finite demand law. -/
def risk (p : FinDist α) (b : ℝ) (w : α → ℝ) (u o x : ℝ) : ℝ :=
  p.expect fun i ↦ loss u o x (demand b w i)

/-- The minimum expected line cost, attained by the common quantile coupling. -/
def wasserstein (p q : FinDist α) (w : α → ℝ) : ℝ := (p.quantileCoupling q).lineCost w

theorem wasserstein_le (p q : FinDist α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (c : FinDist (α × α)) (hr : ∀ i, ∑ j, c (i, j) = p i) (hc : ∀ j, ∑ i, c (i, j) = q j) :
    wasserstein p q w ≤ c.lineCost w :=
  p.quantile_optimal q w hw c hr hc

/-- Even an approximate nominal comparison transfers with its original slack. -/
theorem transfer (p q : FinDist α) (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {u o : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (x y : ℝ) :
    risk q b w u o x - risk q b w u o y ≤
      risk p b w u o x - risk p b w u o y + (u + o) * wasserstein p q w := by
  let c := p.quantileCoupling q
  let g := fun i ↦ loss u o x (demand b w i) - loss u o y (demand b w i)
  have h : (c.map Prod.snd).expect g ≤ (c.map Prod.fst).expect g +
      (u + o) * c.lineCost w := by
    rw [expect_map, expect_map]
    let f := fun z : α × α ↦ ∑ a, w a * |cutSign a z.1 z.2|
    have hc : c.lineCost w = c.expect f := by
      simp only [FinDist.expect, Fintype.sum_prod_type, smul_eq_mul, pmf_eq_coe, lineCost, f]
    rw [hc, ← smul_eq_mul, ← expect_smul, ← expect_add]
    refine c.expect_mono _ _ fun ⟨i, j⟩ ↦ ?_
    exact (comparison hu ho x y (demand b w i) (demand b w j)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (distance_eq b w hw i j).le (add_nonneg hu ho)))
  simpa only [c, g, quantileCoupling_snd, quantileCoupling_fst, expect_sub, risk,
    wasserstein] using h

/-- Nominally optimal stock incurs at most (u + o) W₁ regret against any
feasible competitor, including a true optimizer. -/
theorem regret (p q : FinDist α) (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {u o x y : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o)
    (h : risk p b w u o x ≤ risk p b w u o y) :
    risk q b w u o x - risk q b w u o y ≤ (u + o) * wasserstein p q w :=
  (transfer p q b w hw hu ho x y).trans (add_le_of_nonpos_left (sub_nonpos.mpr h))

/-- Demand zero with probability t and one otherwise. -/
def binary (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : FinDist (Fin 2) :=
  ⟨fun i ↦ if i = 0 then t else 1 - t, fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi, ht, ht'], by
    simp [Fin.sum_univ_two]⟩

private theorem binary_apply (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (i : Fin 2) :
    binary t ht ht' i = if i = 0 then t else 1 - t := rfl

private theorem binary_risk (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u o x : ℝ) :
    risk (binary t ht ht') 1 (fun _ ↦ 1) u o x =
      t * loss u o x 0 + (1 - t) * loss u o x 1 := by
  simp only [risk, FinDist.expect, Fin.sum_univ_two, demand, smul_eq_mul, pmf_eq_coe,
    binary_apply]
  norm_num

private theorem binary_distance (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    wasserstein (binary t ht ht') (binary 0 le_rfl zero_le_one) (fun _ ↦ 1) = t := by
  rw [wasserstein, quantile_lineCost]
  norm_num [belowMass, sum_filter, binary_apply, Fin.sum_univ_two, abs_of_nonneg ht]

/-- For any positive rates and any nominal mass at zero at least the critical
fractile, zero is optimal even among all real stocks. The true law demands one.
The last identity gives the exact slack away from a tie. -/
theorem binary_certificate {u o t : ℝ} (hu : 0 < u) (ho : 0 < o)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : u ≤ (u + o) * t) :
    let p := binary t ht ht'
    let q := binary 0 le_rfl zero_le_one
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    (∀ x, risk p 1 w u o 0 ≤ risk p 1 w u o x) ∧
    (∀ x, risk q 1 w u o 1 ≤ risk q 1 w u o x) ∧
    wasserstein p q w = t ∧
    risk q 1 w u o 0 - risk q 1 w u o 1 = u := by
  intro p q w
  simp only [p, q, w, binary_risk, binary_distance]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, trivial, ?_⟩
  · have h₁ : t * (o * max (x - 0) 0) ≥ (1 - t) * u * max x 0 := by
      rw [sub_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
    have h₂ := mul_le_mul_of_nonneg_left
      (show 1 ≤ max x 0 + max (1 - x) 0 by
        linarith [le_max_left x (0 : ℝ), le_max_left (1 - x) (0 : ℝ)])
      (mul_nonneg (sub_nonneg.mpr ht') hu.le)
    have h₃ := mul_nonneg ht (mul_nonneg hu.le (le_max_right (0 - x) 0))
    have h₄ := mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg ho.le (le_max_right (x - 1) 0))
    norm_num [loss] at h₁ h₂ h₃ h₄ ⊢
    linarith
  · norm_num [loss]
    exact add_nonneg (mul_nonneg hu.le (le_max_right _ _)) (mul_nonneg ho.le (le_max_right _ _))
  · norm_num [loss]

/-- Attainment with strictly positive transport distance for every positive pair
of rates. Hence no smaller coefficient works for these same rates. -/
theorem sharp {u o : ℝ} (hu : 0 < u) (ho : 0 < o) :
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    ∃ p q : FinDist (Fin 2), (∀ x, risk p 1 w u o 0 ≤ risk p 1 w u o x) ∧
      (∀ x, risk q 1 w u o 1 ≤ risk q 1 w u o x) ∧ 0 < wasserstein p q w ∧
      risk p 1 w u o 0 = risk p 1 w u o 1 ∧
      risk q 1 w u o 0 - risk q 1 w u o 1 = (u + o) * wasserstein p q w := by
  intro w
  have hs := add_pos hu ho
  have ht := div_pos hu hs
  have hl : u / (u + o) ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_right ho.le)
  have he : (u + o) * (u / (u + o)) = u := mul_div_cancel₀ _ hs.ne'
  obtain ⟨hp, hq, hd, hr⟩ := binary_certificate hu ho ht.le hl he.ge
  refine ⟨_, _, hp, hq, ht.trans_eq hd.symm, ?_, hr.trans (by rw [hd, he])⟩
  unfold w
  rw [binary_risk, binary_risk]
  norm_num [loss]
  linarith

/-- A strictly optimal forecast decision still rules out every smaller positive
coefficient. The perturbation moves the mass at zero above the critical fractile. -/
theorem sharp_strict {u o C : ℝ} (hu : 0 < u) (ho : 0 < o)
    (hC : 0 < C) (hsmall : C < u + o) :
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    ∃ p q : FinDist (Fin 2), (∀ x : ℝ, x ≠ 0 → risk p 1 w u o 0 < risk p 1 w u o x) ∧
      (∀ x, risk q 1 w u o 1 ≤ risk q 1 w u o x) ∧ 0 < wasserstein p q w ∧
      C * wasserstein p q w < risk q 1 w u o 0 - risk q 1 w u o 1 := by
  intro w
  have hs := add_pos hu ho
  have hl : u / (u + o) < min 1 (u / C) :=
    lt_min ((div_lt_one hs).mpr (by linarith)) (div_lt_div_of_pos_left hu hC hsmall)
  obtain ⟨t, ht, ht'⟩ := exists_between hl
  have ht0 := (div_pos hu hs).trans ht
  have ht1 := (lt_min_iff.mp ht').1
  have hh := (div_lt_iff₀ hs).mp ht
  have hc := (lt_div_iff₀ hC).mp (lt_min_iff.mp ht').2
  obtain ⟨_, hq, hd, hr⟩ := binary_certificate hu ho ht0.le ht1.le (by linarith)
  refine ⟨binary t ht0.le ht1.le, binary 0 le_rfl zero_le_one, ?_, hq,
    ht0.trans_eq hd.symm, ?_⟩
  · intro x hx
    unfold w
    rw [binary_risk, binary_risk]
    have hb := mul_le_mul_of_nonneg_left (le_max_left (1 - x) (0 : ℝ))
      (mul_nonneg (sub_nonneg.mpr ht1.le) hu.le)
    have hz := mul_nonneg (sub_nonneg.mpr ht1.le) (mul_nonneg ho.le (le_max_right (x - 1) 0))
    have ha := mul_nonneg ht0.le (mul_nonneg hu.le (le_max_right (0 - x) 0))
    rcases lt_or_gt_of_ne hx with hn | hp
    · have h₁ := mul_pos (mul_pos (sub_pos.mpr ht1) hu) (neg_pos.mpr hn)
      norm_num [loss, max_eq_right hn.le] at ha ⊢
      linarith
    · have h₁ := mul_pos (sub_pos.mpr hh) hp
      norm_num [loss, max_eq_left hp.le] at ha ⊢
      linarith
  · unfold w
    rw [hd, hr, mul_comm]
    exact hc

end MathEconLib.Examples.InventoryTransport
