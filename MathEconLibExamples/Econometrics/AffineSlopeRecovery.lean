/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Recovering a slope with heterogeneous error bounds

A researcher observes moments `d i` with deterministic errors
`|d i - (a + b * x i)| ≤ r i`. The first stages `x` and error bounds `r` are known,
the intercept `a` is unrestricted, and the target is the common effect `b`.

For a finite design, a single pair of observations is minimax among **all** functions
of the data under absolute loss. Given two rows with increasing first stages, their
secant cancels the intercept. Conversely, if no pair meets a proposed tolerance,
two models with opposite slopes beyond the tolerance can give the same zero data.
This is a deterministic worst-case statement. It imposes no distribution on the errors.
-/

public section

namespace MathEconLib.Examples.Econometrics.AffineSlopeRecovery

variable {ι : Type*} {x r : ι → ℝ} {R : ℝ}

/-- A secant gives a uniform error bound using only the two indicated rows. -/
theorem secant_error_le {i j : ι} (hij : x i < x j) (h : r i + r j ≤ R * (x j - x i))
    {d : ι → ℝ} {a b : ℝ} (hi : |d i - (a + b * x i)| ≤ r i)
    (hj : |d j - (a + b * x j)| ≤ r j) :
    |(d j - d i) / (x j - x i) - b| ≤ R := by
  have hd := sub_pos.mpr hij
  obtain ⟨hil, hiu⟩ := abs_le.mp hi
  obtain ⟨hjl, hju⟩ := abs_le.mp hj
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [hiu, hjl, h]
  · linarith only [hil, hju, h]

private theorem exists_min_pair [Finite ι] (r : ι → ℝ) (hx : ∃ i j, x i < x j) :
    ∃ i j, x i < x j ∧ ∀ k l, x k < x l →
      (r i + r j) / (x j - x i) ≤ (r k + r l) / (x l - x k) := by
  let s : Set (ι × ι) := {p | x p.1 < x p.2}
  obtain ⟨i, j, hij⟩ := hx
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image
    (fun q ↦ (r q.1 + r q.2) / (x q.2 - x q.1)) s.toFinite ⟨(i, j), hij⟩
  exact ⟨p.1, p.2, hp, fun k l hkl ↦ hmin (k, l) hkl⟩

/-- If no pair meets the tolerance, zero observations can conceal a larger slope.
This includes empty designs and designs with identical first stages. -/
theorem exists_hidden_slope [Finite ι] (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R)
    (h : ¬ ∃ i j, x i < x j ∧ r i + r j ≤ R * (x j - x i)) :
    ∃ a t : ℝ, R < t ∧ ∀ i, |a + t * x i| ≤ r i := by
  -- Find a slope above the tolerance for which the intercept intervals overlap pairwise.
  have ht : ∃ t : ℝ, R < t ∧ ∀ i j, x i < x j → t * (x j - x i) ≤ r i + r j := by
    by_cases hx : ∃ i j, x i < x j
    · obtain ⟨i, j, hij, hmin⟩ := exists_min_pair r hx
      refine ⟨(r i + r j) / (x j - x i), (lt_div_iff₀ (sub_pos.mpr hij)).mpr ?_, ?_⟩
      · exact lt_of_not_ge fun hle ↦ h ⟨i, j, hij, hle⟩
      · exact fun k l hkl ↦ (le_div_iff₀ (sub_pos.mpr hkl)).mp (hmin k l hkl)
    · exact ⟨R + 1, lt_add_one R, fun i j hij ↦ (hx ⟨i, j, hij⟩).elim⟩
  obtain ⟨t, htR, ht⟩ := ht
  -- The largest lower endpoint fits in every interval.
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact ⟨0, t, htR, fun i ↦ isEmptyElim i⟩
  obtain ⟨k, -, hk⟩ := Set.exists_max_image Set.univ (fun i ↦ -r i - t * x i)
    Set.finite_univ Set.univ_nonempty
  refine ⟨-r k - t * x k, t, htR, fun i ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · exact sub_le_iff_le_add.mp (hk i (Set.mem_univ _))
  · have hki : t * (x i - x k) ≤ r k + r i := by
      rcases lt_or_ge (x k) (x i) with hlt | hle
      · exact ht k i hlt
      · exact (mul_nonpos_of_nonneg_of_nonpos (hR.trans htR.le)
          (sub_nonpos.mpr hle)).trans (add_nonneg (hr k) (hr i))
    linarith only [hki]

/-- Some estimator achieves a uniform tolerance precisely when one increasing pair
of first stages meets the corresponding error budget. The estimator can use all rows
and need not be linear. -/
theorem exists_decoder_iff [Finite ι] (hr : ∀ i, 0 ≤ r i) :
    (∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ),
      (∀ i, |d i - (a + b * x i)| ≤ r i) → |δ d - b| ≤ R) ↔
    ∃ i j, x i < x j ∧ r i + r j ≤ R * (x j - x i) := by
  constructor
  · rintro ⟨δ, hδ⟩
    have hR := (abs_nonneg _).trans (hδ 0 0 0 (fun i ↦ by simpa using hr i))
    by_contra h
    obtain ⟨a, t, ht, hfit⟩ := exists_hidden_slope hr hR h
    have hp := (abs_le.mp (hδ 0 a t (fun i ↦ by
      rw [Pi.zero_apply, zero_sub, abs_neg]
      exact hfit i))).1
    have hm := (abs_le.mp (hδ 0 (-a) (-t) (fun i ↦ by
      rw [Pi.zero_apply, show -a + -t * x i = -(a + t * x i) by linarith, zero_sub, neg_neg]
      exact hfit i))).2
    linarith only [hp, hm, ht]
  · rintro ⟨i, j, hij, h⟩
    exact ⟨fun d ↦ (d j - d i) / (x j - x i),
      fun d a b hd ↦ secant_error_le hij h (hd i) (hd j)⟩

/-- If the design varies, an increasing pair attains the least possible uniform error. -/
theorem exists_least_error [Finite ι] (hr : ∀ i, 0 ≤ r i) (hx : ∃ i j, x i < x j) :
    ∃ i j, x i < x j ∧ IsLeast {R : ℝ | ∃ δ : (ι → ℝ) → ℝ, ∀ (d : ι → ℝ) (a b : ℝ),
      (∀ k, |d k - (a + b * x k)| ≤ r k) → |δ d - b| ≤ R}
      ((r i + r j) / (x j - x i)) := by
  obtain ⟨i, j, hij, hmin⟩ := exists_min_pair r hx
  refine ⟨i, j, hij, (exists_decoder_iff hr).mpr ⟨i, j, hij, ?_⟩, ?_⟩
  · exact (div_le_iff₀ (sub_pos.mpr hij)).mp le_rfl
  · intro R hR
    obtain ⟨k, l, hkl, h⟩ := (exists_decoder_iff (x := x) hr).mp hR
    exact (hmin k l hkl).trans ((div_le_iff₀ (sub_pos.mpr hkl)).mpr h)

end MathEconLib.Examples.Econometrics.AffineSlopeRecovery
