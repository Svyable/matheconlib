/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.RevenueBounds
public import MathEconLib.Probability.FinDist.MixtureSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Revenue sensitivity to a change of prior

Measure changes in priors in total variation (half the sum of absolute mass
differences). For a bounded payment, equality requires the transferred mass
to run between opposite payment extremes. Over a schedule the transition
bound must also be tight unless the payment interval is a singleton.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {T : Type*} [Fintype T]

/-- The first law gains mass only at the ceiling and loses it only at the floor. -/
def extremeTransfer (μ ν : FinDist T) (p : T → ℝ) (a b : ℝ) : Prop :=
  ∀ t, (ν.pmf t < μ.pmf t → p t = b) ∧ (μ.pmf t < ν.pmf t → p t = a)

private theorem point_slack {x y z a b : ℝ} (hz : a ≤ z ∧ z ≤ b) :
    0 ≤ (b - a) / 2 * |x - y| - (x - y) * (z - (a + b) / 2) ∧
    ((b - a) / 2 * |x - y| - (x - y) * (z - (a + b) / 2) = 0 ↔
      (y < x → z = b) ∧ (x < y → z = a)) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_of_neg (sub_neg.mpr h), show
        (b - a) / 2 * -(x - y) - (x - y) * (z - (a + b) / 2) = (y - x) * (z - a) by ring]
    refine ⟨mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz.1), ?_⟩
    rw [mul_eq_zero, or_iff_right (sub_pos.mpr h).ne', sub_eq_zero]
    simp [h, h.not_gt]
  · subst y
    simp
  · rw [abs_of_pos (sub_pos.mpr h), show
        (b - a) / 2 * (x - y) - (x - y) * (z - (a + b) / 2) = (x - y) * (b - z) by ring]
    refine ⟨mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz.2), ?_⟩
    rw [mul_eq_zero, or_iff_right (sub_pos.mpr h).ne', sub_eq_zero]
    simp [h, h.not_gt, eq_comm]

private theorem signed_bound (μ ν : FinDist T) {p : T → ℝ} {a b : ℝ}
    (hp : ∀ t, a ≤ p t ∧ p t ≤ b) :
    μ.expect p - ν.expect p ≤ (b - a) / 2 * ∑ t, |μ.pmf t - ν.pmf t| ∧
    (μ.expect p - ν.expect p = (b - a) / 2 * ∑ t, |μ.pmf t - ν.pmf t| ↔
      extremeTransfer μ ν p a b) := by
  let c := (a + b) / 2
  let s := fun t => (b - a) / 2 * |μ.pmf t - ν.pmf t| -
    (μ.pmf t - ν.pmf t) * (p t - c)
  have hn : ∀ t ∈ Finset.univ, 0 ≤ s t := fun t _ => (point_slack (hp t)).1
  have he : ∑ t, s t = (b - a) / 2 * ∑ t, |μ.pmf t - ν.pmf t| -
      (μ.expect p - ν.expect p) := by
    have center (d : FinDist T) : (∑ t, d.pmf t * (p t - c)) = d.expect p - c := by
      change d.expect (fun t => p t - c) = _
      rw [expect_sub, expect_const]
    unfold s
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [sub_mul (μ.pmf _) (ν.pmf _), Finset.sum_sub_distrib]
    rw [center μ, center ν]
    ring
  constructor
  · have h := Finset.sum_nonneg hn
    rw [he] at h
    exact sub_nonneg.mp h
  · rw [eq_comm, ← sub_eq_zero, ← he, Finset.sum_eq_zero_iff_of_nonneg hn]
    exact ⟨fun h t => (point_slack (hp t)).2.mp (h t (Finset.mem_univ t)),
      fun h t _ => (point_slack (hp t)).2.mpr (h t)⟩

/-- Exact total variation bound for a fixed observable, with both directions of transfer. -/
theorem expect_shift_sharp (μ ν : FinDist T) {p : T → ℝ} {a b : ℝ}
    (hp : ∀ t, a ≤ p t ∧ p t ≤ b) :
    |μ.expect p - ν.expect p| ≤ (b - a) / 2 * ∑ t, |μ.pmf t - ν.pmf t| ∧
    (|μ.expect p - ν.expect p| = (b - a) / 2 * ∑ t, |μ.pmf t - ν.pmf t| ↔
      extremeTransfer μ ν p a b ∨ extremeTransfer ν μ p a b) := by
  obtain ⟨h₁, e₁⟩ := signed_bound μ ν hp
  obtain ⟨h₂, e₂⟩ := signed_bound ν μ hp
  have hs : (∑ t, |ν.pmf t - μ.pmf t|) = ∑ t, |μ.pmf t - ν.pmf t| :=
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [hs] at h₂ e₂
  rw [← e₁, ← e₂, abs_eq_max_neg, neg_sub]
  refine ⟨max_le h₁ h₂, ?_⟩
  constructor
  · intro he
    rcases le_total (μ.expect p - ν.expect p) (ν.expect p - μ.expect p) with h | h
    · exact Or.inr ((max_eq_right h).symm.trans he)
    · exact Or.inl ((max_eq_left h).symm.trans he)
  · rintro (he | he)
    · exact (max_le h₁ h₂).antisymm (he.ge.trans (le_max_left _ _))
    · exact (max_le h₁ h₂).antisymm (he.ge.trans (le_max_right _ _))

variable [Nonempty T]

/-- The product estimate for terminal distance along the actual two paths. -/
theorem schedule_contraction_le (P : ℕ → T → FinDist T) (μ ν : ℕ → FinDist T)
    (n : ℕ) (hμ : ∀ i < n, μ (i + 1) = finMixture (μ i) (P i))
    (hν : ∀ i < n, ν (i + 1) = finMixture (ν i) (P i)) :
    (∑ t, |(μ n).pmf t - (ν n).pmf t|) ≤
      (∏ i ∈ Finset.range n, dobrushin (P i)) * ∑ t, |(μ 0).pmf t - (ν 0).pmf t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := (isLeast_finMixture_lipschitz_rowDiameter (P n)).1
    rw [hμ n (Nat.lt_succ_self n), hν n (Nat.lt_succ_self n), Finset.prod_range_succ,
      mul_comm _ (dobrushin (P n)), mul_assoc]
    exact (hc.2 _ _).trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hμ i (Nat.lt_succ_of_lt hi)) (fun i hi => hν i (Nat.lt_succ_of_lt hi))) hc.1)

end MathEconLib.Probability.FinDist

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

open MathEconLib.Probability
open MathEconLib.Probability.FinDist

variable {T O : Type*} [Fintype T]
variable {v : T → O → ℝ} {f : T → O} {L U lo hi : T → ℝ} {ε a b : ℝ}

/-- The endpoints of optimized revenue are expectations of fixed payment rules.
This allows the same sensitivity tests for the lower and upper endpoints. -/
theorem optimized_revenue_endpoints (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (d : FinDist T) :
    sInf (d.expect '' boundedPayments v f L U ε) = d.expect lo ∧
    sSup (d.expect '' boundedPayments v f L U ε) = d.expect hi := by
  rw [revenue_range hl hu]
  have h := d.expect_mono lo hi (hl.2 hu.1)
  exact ⟨csInf_Icc h, csSup_Icc h⟩

private theorem least_expect_coefficient {hi : T → ℝ} (hp : ∀ t, a ≤ hi t ∧ hi t ≤ b)
    (ha : ∃ t, hi t = a) (hb : ∃ t, hi t = b) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ μ ν : FinDist T,
      |μ.expect hi - ν.expect hi| ≤ c / 2 * ∑ t, |μ.pmf t - ν.pmf t|} (b - a) := by
  classical
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hab : a ≤ b := hx.ge.trans (hp x).2
  refine ⟨⟨sub_nonneg.mpr hab, ?_⟩, ?_⟩
  · intro μ ν
    exact (expect_shift_sharp μ ν hp).1
  · intro c hc
    have h := hc.2 (FinDist.pure y) (FinDist.pure x)
    rw [expect_pure, expect_pure, hy, hx, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hd (μ ν : FinDist T) : (∑ t, |μ.pmf t - ν.pmf t|) ≤ 2 := by
      calc
        _ ≤ ∑ t, (μ.pmf t + ν.pmf t) := by
          refine Finset.sum_le_sum fun t _ => abs_le.mpr ?_
          constructor <;> linarith [μ.nonneg t, ν.nonneg t]
        _ = 2 := by rw [Finset.sum_add_distrib, μ.sum_one, ν.sum_one]; linarith
    exact h.trans ((mul_le_mul_of_nonneg_left (hd _ _)
      (div_nonneg hc.1 (by linarith : (0 : ℝ) ≤ 2))).trans (by linarith))

/-- When the range endpoints are attained, their difference is the least uniform
total variation coefficient for the optimized value, including a constant optimum. -/
theorem optimized_revenue_least_coefficient (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (hp : ∀ t, a ≤ hi t ∧ hi t ≤ b)
    (ha : ∃ t, hi t = a) (hb : ∃ t, hi t = b) :
    let R := fun d : FinDist T => sSup (d.expect '' boundedPayments v f L U ε)
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ μ ν : FinDist T,
      |R μ - R ν| ≤ c / 2 * ∑ t, |μ.pmf t - ν.pmf t|} (b - a) := by
  have hR (d : FinDist T) : sSup (d.expect '' boundedPayments v f L U ε) = d.expect hi :=
    (optimized_revenue_endpoints hl hu d).2
  simp only [hR]
  exact least_expect_coefficient hp ha hb

/-- Evolve an initial type distribution for the first n transitions. -/
noncomputable def evolvePrior (P : ℕ → T → FinDist T) : ℕ → FinDist T → FinDist T
  | 0, d => d
  | n + 1, d => finMixture (evolvePrior P n d) (P n)

private theorem pullback_expect (P : ℕ → T → FinDist T) (n : ℕ) (p : T → ℝ) :
    ∃ q : T → ℝ, ∀ d : FinDist T, (evolvePrior P n d).expect p = d.expect q := by
  induction n generalizing p with
  | zero => exact ⟨p, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun t => (P n t).expect p)
    exact ⟨q, fun d => (expect_finMixture (evolvePrior P n d) (P n) p).trans (hq d)⟩

variable [Nonempty T]

/-- Exact coefficient for a fixed schedule. Compare the optimized terminal revenues
from deterministic starts. Their largest difference is the best uniform sensitivity,
even if no pair of priors saturates all the stage bounds with a positive shift. -/
theorem optimized_schedule_least_coefficient [DecidableEq T]
    (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (P : ℕ → T → FinDist T) (n : ℕ) :
    let R := fun d : FinDist T => sSup ((evolvePrior P n d).expect '' boundedPayments v f L U ε)
    ∃ x y : T, IsLeast {c : ℝ | 0 ≤ c ∧ ∀ μ ν : FinDist T,
      |R μ - R ν| ≤ c / 2 * ∑ t, |μ.pmf t - ν.pmf t|}
      (R (FinDist.pure y) - R (FinDist.pure x)) := by
  obtain ⟨q, hq⟩ := pullback_expect P n hi
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have hR (d : FinDist T) :
      sSup ((evolvePrior P n d).expect '' boundedPayments v f L U ε) = d.expect q :=
    (optimized_revenue_endpoints hl hu _).2.trans (hq d)
  refine ⟨x, y, ?_⟩
  simp only [hR, expect_pure]
  exact least_expect_coefficient
    (fun t => ⟨hx t (Finset.mem_univ t), hy t (Finset.mem_univ t)⟩) ⟨x, rfl⟩ ⟨y, rfl⟩

/-- Exact sensitivity of reoptimized upper revenue after a common transition schedule.
The two initial laws may differ. With a nonconstant range and nonzero product, equality
requires a separating event at each stage and extreme payments on the terminal transfer. -/
theorem optimized_revenue_shift (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (hp : ∀ t, a ≤ hi t ∧ hi t ≤ b)
    (P : ℕ → T → FinDist T) (μ ν : ℕ → FinDist T)
    (n : ℕ) (hμ : ∀ i < n, μ (i + 1) = finMixture (μ i) (P i))
    (hν : ∀ i < n, ν (i + 1) = finMixture (ν i) (P i)) :
    let R := fun d : FinDist T => sSup (d.expect '' boundedPayments v f L U ε)
    let C := ∏ i ∈ Finset.range n, dobrushin (P i)
    let B := (b - a) / 2 * (C * ∑ t, |(μ 0).pmf t - (ν 0).pmf t|)
    |R (μ n) - R (ν n)| ≤ B ∧
    (|R (μ n) - R (ν n)| = B ↔
      (extremeTransfer (μ n) (ν n) hi a b ∨ extremeTransfer (ν n) (μ n) hi a b) ∧
      (a = b ∨ C = 0 ∨ ∀ i < n, ∃ A : Finset T, ∀ x y,
        (ν i).pmf x < (μ i).pmf x → (μ i).pmf y < (ν i).pmf y →
        (∑ t ∈ A, (P i x).pmf t) - (∑ t ∈ A, (P i y).pmf t) = dobrushin (P i))) := by
  dsimp only
  rw [(optimized_revenue_endpoints hl hu (μ n)).2, (optimized_revenue_endpoints hl hu (ν n)).2,
    ← schedule_contraction_eq_iff P μ ν n hμ hν]
  obtain ⟨hs, he⟩ := expect_shift_sharp (μ n) (ν n) hp
  obtain ⟨t⟩ := ‹Nonempty T›
  have hab := (hp t).1.trans (hp t).2
  have hc := mul_le_mul_of_nonneg_left (schedule_contraction_le P μ ν n hμ hν)
    (div_nonneg (sub_nonneg.mpr hab) (show (0 : ℝ) ≤ 2 by linarith))
  refine ⟨hs.trans hc, ?_⟩
  rw [← he]
  constructor
  · intro h
    have ht := hc.antisymm (h.ge.trans hs)
    refine ⟨hs.antisymm (hc.trans h.ge), ?_⟩
    rcases hab.eq_or_lt with h₀ | h₀
    · exact Or.inl h₀
    · exact Or.inr (mul_left_cancel₀ (div_pos (sub_pos.mpr h₀) (by linarith : (0 : ℝ) < 2)).ne' ht)
  · rintro ⟨h, h₀ | h₀⟩
    · rw [h, h₀, sub_self, zero_div, zero_mul, zero_mul]
    · rw [h, h₀]

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
