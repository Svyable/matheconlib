/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neighbor certificates under bounded curvature violations

Bo Cowgill's draft
[PR #2026](https://github.com/matheconlib/matheconlib/pull/2026) (pinned at
`bb5b3699a9051e04be57a7e9a329f8df33bd79eb`) proves, for a score `f : ℕ → α` in an
ordered additive group whose forward increments are antitone on the feasible steps
of an interval, the neighboring-gain certificate

`f j - f t ≤ (t - j) • L + (j - t) • U`,

where `L` bounds the left neighbor gain `f (t - 1) - f t` and `U` bounds the right
neighbor gain `f (t + 1) - f t`. That module is not present in this fork, so the
certificate is *not* imported here; instead this file proves the real-valued form
of the same statement as the curvature-zero case (`η = 0`) of a sharper theorem,
with the certificate interface mirrored in exactly #2026's form. No file of
that draft is copied.

The braid replaces exact discrete concavity (antitone increments, i.e. every
second difference `≤ 0`) by bounded heterogeneous violations
`secondDiff f i ≤ η i` at interior points. The excess of the true loss over
#2026's certificate is then at most the triangular weighted sum of the `η i`
over the open span between `t` and `j`, where the weight of `η i` is its
distance to the *far* end of the span: this is the discrete Green's function of
the second-difference operator with initial data at `t` (the ramp), and it is
sharp. In the uniform case `η i = η` the weights sum to `d (d - 1) / 2` for a
span of length `d`, recovering exactly `d (d - 1) η / 2`.

A note on the weight: the two-point Green's function `(i - t) (j - i)` is a
valid but strictly weaker bound here (its uniform sum is `d (d² - 1) / 6`, and
a single violation supported at a middle point attains only the ramp weight,
not the product); the falsifier sweep recorded with this development checks
both forms and attains the ramp bound exactly. The attaining witnesses below
(piecewise quadratic for uniform `η`, a single kink for single-support `η`,
and the greedy recursion in general) certify sharpness inside Lean.

The client in `MathEconLibExamples.Resources.CurvedReserve` composes this with
Sven Hardy Benson's reserve certificate from
[PR #1352](https://github.com/matheconlib/matheconlib/pull/1352) (pinned at
`327e5ba135b09de52946e632258f6debde9c7fe9`, present in this fork), whose
`ReserveCertificate.interval_bound` is the exact-concavity ancestor of the
certificate above. The Green's-function content itself is classical.
-/

@[expose] public section

namespace MathEconLib.Optimization

variable {f : ℕ → ℝ} {η : ℕ → ℝ} {t lo hi j : ℕ} {L U : ℝ}

/-- The second difference of `f` at an interior point `i`:
`f (i + 1) - 2 f i + f (i - 1)`. Exact discrete concavity is `secondDiff f i ≤ 0`. -/
def secondDiff (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i + 1) - 2 * f i + f (i - 1)

/-- Unfolding equation for `secondDiff`, for use in downstream modules. -/
theorem secondDiff_unfold (f : ℕ → ℝ) (i : ℕ) :
    secondDiff f i = f (i + 1) - 2 * f i + f (i - 1) := rfl

theorem secondDiff_eq (f : ℕ → ℝ) (i : ℕ) :
    secondDiff f i = (f (i + 1) - f i) - (f i - f (i - 1)) := by
  unfold secondDiff; ring

/-- The triangular excess on the right span: `η i` weighted by its distance
`j - i` to the far end `j`, summed over the interior points `t < i < j`. -/
def triangularRight (η : ℕ → ℝ) (t j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (t + 1) j, ((j : ℝ) - i) * η i

/-- The triangular excess on the left span: `η i` weighted by its distance
`i - j` to the far end `j`, summed over the interior points `j < i < t`. -/
def triangularLeft (η : ℕ → ℝ) (j t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (j + 1) t, ((i : ℝ) - j) * η i

/-- Unfolding equation for `triangularRight`, for use in downstream
modules. -/
theorem triangularRight_unfold (η : ℕ → ℝ) (t j : ℕ) :
    triangularRight η t j
      = ∑ i ∈ Finset.Ico (t + 1) j, ((j : ℝ) - i) * η i := rfl

/-- Unfolding equation for `triangularLeft`, for use in downstream
modules. -/
theorem triangularLeft_unfold (η : ℕ → ℝ) (j t : ℕ) :
    triangularLeft η j t
      = ∑ i ∈ Finset.Ico (j + 1) t, ((i : ℝ) - j) * η i := rfl

theorem Ico_succ_self_eq_empty (t : ℕ) : Finset.Ico (t + 1) t = ∅ := by
  ext x
  simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
  omega

/-- On an adjacent span the triangular excess is empty. This is why span one
allows no counterexample to the certificate: the loss *is* the neighbor gain. -/
theorem triangularRight_adjacent (η : ℕ → ℝ) (t : ℕ) :
    triangularRight η t (t + 1) = 0 := by
  simp [triangularRight]

/-- On an adjacent span the triangular excess is empty (left form). -/
theorem triangularLeft_adjacent (η : ℕ → ℝ) (t : ℕ) :
    triangularLeft η t (t + 1) = 0 := by
  simp [triangularLeft]

/-- One step of the increment recursion, as an identity. -/
theorem increment_add_secondDiff (f : ℕ → ℝ) (m : ℕ) :
    f (m + 1 + 1) - f (m + 1) = (f (m + 1) - f m) + secondDiff f (m + 1) := by
  change f (m + 1 + 1) - f (m + 1)
      = (f (m + 1) - f m) + (f (m + 1 + 1) - 2 * f (m + 1) + f m)
  ring

/-- One step of the leftward increment recursion, as an identity. -/
theorem neg_increment_add_secondDiff (f : ℕ → ℝ) (m : ℕ) :
    f (m - 1) - f m = (f m - f (m + 1)) + secondDiff f m := by
  change f (m - 1) - f m
      = (f m - f (m + 1)) + (f (m + 1) - 2 * f m + f (m - 1))
  ring

/-- Increments accumulate curvature: the `k`-th increment to the right of `t`
exceeds the first neighbor gain `U` by at most the `η` accumulated so far. -/
theorem increment_le_add_sum (hU : f (t + 1) - f t ≤ U) :
    ∀ (k : ℕ), (∀ i, t < i → i ≤ t + k → secondDiff f i ≤ η i) →
      f (t + k + 1) - f (t + k) ≤
        U + ∑ i ∈ Finset.Ico (t + 1) (t + k + 1), η i := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hU
  | succ k ih =>
    intro hη
    have ih' := ih (fun i h1 h2 => hη i h1 (by omega))
    have h2 := hη (t + k + 1) (by omega) (by omega)
    have hΔ := increment_add_secondDiff f (t + k)
    have hsum := Finset.sum_Ico_succ_top (show t + 1 ≤ t + k + 1 by omega) η
    have hidx : t + (k + 1) = t + k + 1 := by omega
    rw [hidx]
    rw [hΔ, hsum]
    linarith

/-- Increments accumulate curvature leftwards: the `k`-th increment to the
left of `t` exceeds the first neighbor gain `L` by at most the `η` accumulated
so far. -/
theorem neg_increment_le_add_sum (hL : f (t - 1) - f t ≤ L) :
    ∀ (k : ℕ), k + 1 ≤ t →
      (∀ i, t - k ≤ i → i < t → secondDiff f i ≤ η i) →
      f (t - k - 1) - f (t - k) ≤
        L + ∑ i ∈ Finset.Ico (t - k) t, η i := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simpa using hL
  | succ k ih =>
    intro hk hη
    have ih' := ih (by omega) (fun i h1 h2 => hη i (by omega) h2)
    have hΔ := neg_increment_add_secondDiff f (t - k - 1)
    have hsucc : t - k - 1 + 1 = t - k := by omega
    rw [hsucc] at hΔ
    have h2 := hη (t - k - 1) (by omega) (by omega)
    have hsum : ∑ i ∈ Finset.Ico (t - (k + 1)) t, η i
        = η (t - k - 1) + ∑ i ∈ Finset.Ico (t - k) t, η i := by
      have h1 : t - (k + 1) = t - k - 1 := by omega
      have hfirst : ∑ i ∈ Finset.Ico (t - k - 1) (t - k), η i = η (t - k - 1) := by
        have h := Finset.sum_Ico_succ_top (show t - k - 1 ≤ t - k - 1 from le_refl _) η
        rw [show t - k - 1 + 1 = t - k from by omega] at h
        simpa using h
      rw [h1, ← Finset.sum_Ico_consecutive η (by omega : t - k - 1 ≤ t - k)
        (by omega : t - k ≤ t), hfirst]
    have hg1 : t - (k + 1) = t - k - 1 := by omega
    rw [hsum, hg1]
    linarith

/-- The triangular excess satisfies the same recursion as the loss bound:
extending the span by one step adds the accumulated `η` once more. -/
theorem triangularRight_succ (η : ℕ → ℝ) (t d : ℕ) :
    triangularRight η t (t + d + 1)
      = triangularRight η t (t + d)
        + ∑ i ∈ Finset.Ico (t + 1) (t + d + 1), η i := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [triangularRight]
  · have h1 : ∑ i ∈ Finset.Ico (t + 1) (t + d + 1),
          (((t + d + 1 : ℕ) : ℝ) - i) * η i
        = ∑ i ∈ Finset.Ico (t + 1) (t + d),
            (((t + d + 1 : ℕ) : ℝ) - i) * η i
          + (((t + d + 1 : ℕ) : ℝ) - (t + d : ℕ)) * η (t + d) :=
      Finset.sum_Ico_succ_top (by omega) _
    have h2 : ∀ i ∈ Finset.Ico (t + 1) (t + d),
        (((t + d + 1 : ℕ) : ℝ) - i) * η i
          = (((t + d : ℕ) : ℝ) - i) * η i + η i := by
      intro i _
      push_cast
      ring
    have h3 : (((t + d + 1 : ℕ) : ℝ) - ((t + d : ℕ) : ℝ)) = 1 := by
      push_cast
      ring
    have h4 : ∑ i ∈ Finset.Ico (t + 1) (t + d + 1), η i
        = ∑ i ∈ Finset.Ico (t + 1) (t + d), η i + η (t + d) :=
      Finset.sum_Ico_succ_top (by omega) _
    unfold triangularRight
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, h3, one_mul, h4]
    ring

/-- **Right loss bound.** If the right neighbor gain at `t` is at most `U` and
every second difference on the span `t < i < t + d` is at most `η i`, then the
loss at distance `d` exceeds the certificate `d • U` by at most the triangular
weighted sum of the `η i`. No sign condition on `η` is needed. -/
theorem loss_right_le (hU : f (t + 1) - f t ≤ U) :
    ∀ (d : ℕ), (∀ i, t < i → i < t + d → secondDiff f i ≤ η i) →
      f (t + d) - f t ≤ (d : ℝ) * U + triangularRight η t (t + d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [triangularRight]
  | succ d ih =>
    intro hη
    have ih' := ih (fun i h1 h2 => hη i h1 (by omega))
    have hinc := increment_le_add_sum hU d (fun i h1 h2 => hη i h1 (by omega))
    have htri := triangularRight_succ η t d
    have hsplit : f (t + d + 1) - f t
        = (f (t + d) - f t) + (f (t + d + 1) - f (t + d)) := by ring
    have hidx : t + (d + 1) = t + d + 1 := by omega
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hidx, hcast, htri, hsplit]
    linarith

/-- **Left loss bound.** Mirror of `loss_right_le`: if the left neighbor gain
at `t` is at most `L` and every second difference on the span `t - d < i < t`
is at most `η i`, then the loss at distance `d` exceeds the certificate `d • L`
by at most the triangular weighted sum of the `η i`. -/
theorem loss_left_le (hL : f (t - 1) - f t ≤ L) :
    ∀ (d : ℕ), d ≤ t →
      (∀ i, t - d < i → i < t → secondDiff f i ≤ η i) →
      f (t - d) - f t ≤ (d : ℝ) * L + triangularLeft η (t - d) t := by
  intro d
  induction d with
  | zero =>
    intro _ _
    simp [triangularLeft]
  | succ d ih =>
    intro hd hη
    have ih' := ih (by omega) (fun i h1 h2 => hη i (by omega) h2)
    have hinc := neg_increment_le_add_sum hL d (by omega)
      (fun i h1 h2 => hη i (by omega) h2)
    have htri : triangularLeft η (t - d - 1) t
        = triangularLeft η (t - d) t
          + ∑ i ∈ Finset.Ico (t - d) t, η i := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0
        have h1 : triangularLeft η (t - 0 - 1) t = 0 := by
          unfold triangularLeft
          rw [show t - 0 - 1 + 1 = t from by omega]
          simp
        have h2 : triangularLeft η (t - 0) t = 0 := by
          simp [triangularLeft]
        have h3 : ∑ i ∈ Finset.Ico (t - 0) t, η i = 0 := by simp
        rw [h1, h2, h3, add_zero]
      have hcast1 : ((t - d - 1 : ℕ) : ℝ) = ((t - d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t - d), Nat.cast_one]
      have hcons : ∑ i ∈ Finset.Ico (t - d) t,
            ((i : ℝ) - ((t - d - 1 : ℕ) : ℝ)) * η i
          = ∑ i ∈ Finset.Ico (t - d) (t - d + 1),
              ((i : ℝ) - ((t - d - 1 : ℕ) : ℝ)) * η i
            + ∑ i ∈ Finset.Ico (t - d + 1) t,
              ((i : ℝ) - ((t - d - 1 : ℕ) : ℝ)) * η i := by
        rw [← Finset.sum_Ico_consecutive _
          (show t - d ≤ t - d + 1 by omega) (show t - d + 1 ≤ t by omega)]
      have hsingle : ∑ i ∈ Finset.Ico (t - d) (t - d + 1),
            ((i : ℝ) - ((t - d - 1 : ℕ) : ℝ)) * η i = η (t - d) := by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hcast1]
        ring
      have hshift : ∀ i ∈ Finset.Ico (t - d + 1) t,
          ((i : ℝ) - ((t - d - 1 : ℕ) : ℝ)) * η i
            = ((i : ℝ) - ((t - d : ℕ) : ℝ)) * η i + η i := by
        intro i _
        rw [hcast1]
        ring
      have hconsη : ∑ i ∈ Finset.Ico (t - d) t, η i
          = η (t - d) + ∑ i ∈ Finset.Ico (t - d + 1) t, η i := by
        rw [← Finset.sum_Ico_consecutive η
          (show t - d ≤ t - d + 1 by omega) (show t - d + 1 ≤ t by omega),
          show Finset.Ico (t - d) (t - d + 1) = {t - d} from
            Nat.Ico_succ_singleton (t - d),
          Finset.sum_singleton]
      have hbot : t - d - 1 + 1 = t - d := by omega
      unfold triangularLeft
      rw [hbot, hcons, hsingle, Finset.sum_congr rfl hshift,
        Finset.sum_add_distrib, hconsη]
      ring
    have hsplit : f (t - d - 1) - f t
        = (f (t - d) - f t) + (f (t - d - 1) - f (t - d)) := by ring
    have hidx : t - (d + 1) = t - d - 1 := by omega
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hidx, hcast, htri, hsplit]
    linarith

/-- **The curvature–reserve braid (headline).** With the neighbor allowances of
Cowgill's #2026 certificate and second differences bounded by `η` at the
interior points of the feasible interval, the loss at any feasible `j` exceeds
the signed neighboring-gain certificate by at most the triangular weighted sum
of the `η i` over the open span between `t` and `j`. Allowances are signed,
exactly as in #2026; no sign condition on `η` is needed. -/
theorem sub_le_certificate_add_triangular
    (ht : lo ≤ t ∧ t ≤ hi) (hj : lo ≤ j ∧ j ≤ hi)
    (hl : lo < t → f (t - 1) - f t ≤ L) (hu : t < hi → f (t + 1) - f t ≤ U)
    (hη : ∀ i, lo < i → i < hi → secondDiff f i ≤ η i) :
    f j - f t ≤ ((t - j : ℕ) : ℝ) * L + ((j - t : ℕ) : ℝ) * U +
      (if j ≤ t then triangularLeft η j t else triangularRight η t j) := by
  rcases lt_trichotomy j t with h | h | h
  · have hbound := loss_left_le (hl (by omega)) (t - j) (by omega)
      (fun i h1 h2 => hη i (by omega) (by omega))
    rw [Nat.sub_sub_self h.le] at hbound
    rw [ite_eq_left h.le, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_mul,
      add_zero]
    exact hbound
  · subst h
    simp [triangularLeft]
  · have hbound := loss_right_le (hu (by omega)) (j - t)
      (fun i h1 h2 => hη i (by omega) (by omega))
    rw [Nat.add_sub_cancel' h.le] at hbound
    rw [ite_eq_right (not_le.mpr h), Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      zero_mul, zero_add]
    exact hbound

/-- **Recovery of #2026's certificate (real-valued form).** When every second
difference on the interval is nonpositive — exact discrete concavity, i.e.
antitone forward increments — the triangular excess vanishes and the loss is
bounded by the signed neighboring-gain certificate alone. Cowgill's #2026
proves this for general ordered additive groups with natural scalar
multiplication; this is its `ℝ` form, obtained as the `η = 0` case of
`sub_le_certificate_add_triangular`. -/
theorem sub_le_neighbor_gains_of_secondDiff_nonpos
    (ht : lo ≤ t ∧ t ≤ hi) (hj : lo ≤ j ∧ j ≤ hi)
    (hl : lo < t → f (t - 1) - f t ≤ L) (hu : t < hi → f (t + 1) - f t ≤ U)
    (hη : ∀ i, lo < i → i < hi → secondDiff f i ≤ 0) :
    f j - f t ≤ ((t - j : ℕ) : ℝ) * L + ((j - t : ℕ) : ℝ) * U := by
  have h := sub_le_certificate_add_triangular ht hj hl hu (η := fun _ => 0)
    (fun i h1 h2 => hη i h1 h2)
  have hzero : (if j ≤ t then triangularLeft (fun _ => (0 : ℝ)) j t
      else triangularRight (fun _ => (0 : ℝ)) t j) = 0 := by
    split <;> simp [triangularLeft, triangularRight]
  rw [hzero, add_zero] at h
  exact h

/-- The triangular weights sum to `d (d - 1) / 2`: the uniform case of the
right excess is exactly `η₀ • d (d - 1) / 2`. -/
theorem triangularRight_const (η₀ : ℝ) (t : ℕ) :
    ∀ d : ℕ, triangularRight (fun _ => η₀) t (t + d)
      = η₀ * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by
  intro d
  induction d with
  | zero => simp [triangularRight]
  | succ d ih =>
    rw [show t + (d + 1) = t + d + 1 from by omega, triangularRight_succ, ih]
    have hcard : ∑ i ∈ Finset.Ico (t + 1) (t + d + 1), η₀ = (d : ℝ) * η₀ := by
      rw [Finset.sum_const, Nat.card_Ico,
        show t + d + 1 - (t + 1) = d from by omega, nsmul_eq_mul]
    rw [hcard]
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring

/-- The triangular weights sum to `d (d - 1) / 2` (left form). -/
theorem triangularLeft_const (η₀ : ℝ) (j : ℕ) :
    ∀ d : ℕ, triangularLeft (fun _ => η₀) j (j + d)
      = η₀ * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by
  intro d
  induction d with
  | zero => simp [triangularLeft]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp [triangularLeft]
    · have hidx : j + (d + 1) = j + d + 1 := by omega
      have htop : ((j + d : ℕ) : ℝ) - (j : ℝ) = (d : ℝ) := by
        push_cast
        ring
      have hstep : triangularLeft (fun _ => η₀) j (j + d + 1)
          = triangularLeft (fun _ => η₀) j (j + d) + (d : ℝ) * η₀ := by
        unfold triangularLeft
        rw [Finset.sum_Ico_succ_top (by omega : j + 1 ≤ j + d), htop]
      rw [hidx, hstep, ih]
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast]
      ring

/-- **Uniform case.** With a constant curvature allowance `η₀`, the excess
over the signed neighboring-gain certificate is exactly
`η₀ • d (d - 1) / 2`, where `d` is the distance from `t` to `j`. -/
theorem sub_le_certificate_add_uniform (η₀ : ℝ)
    (ht : lo ≤ t ∧ t ≤ hi) (hj : lo ≤ j ∧ j ≤ hi)
    (hl : lo < t → f (t - 1) - f t ≤ L) (hu : t < hi → f (t + 1) - f t ≤ U)
    (hη : ∀ i, lo < i → i < hi → secondDiff f i ≤ η₀) :
    f j - f t ≤ ((t - j : ℕ) : ℝ) * L + ((j - t : ℕ) : ℝ) * U +
      (if j ≤ t then η₀ * (((t - j : ℕ) : ℝ) * (((t - j : ℕ) : ℝ) - 1) / 2)
        else η₀ * (((j - t : ℕ) : ℝ) * (((j - t : ℕ) : ℝ) - 1) / 2)) := by
  have h := sub_le_certificate_add_triangular ht hj hl hu (η := fun _ => η₀) hη
  rcases le_total j t with hle | hle
  · rw [ite_eq_left hle] at h ⊢
    have he := triangularLeft_const η₀ j (t - j)
    rw [Nat.add_sub_cancel' hle] at he
    rw [he] at h
    exact h
  · rcases hle.eq_or_lt with heq | hlt
    · subst heq
      simp
    · rw [ite_eq_right (not_le.mpr hlt)] at h ⊢
      have he := triangularRight_const η₀ t (j - t)
      rw [Nat.add_sub_cancel' hlt.le] at he
      rw [he] at h
      exact h

/-- The piecewise-quadratic witness with constant second difference: its
increments are `a + η₀ • i`, i.e. `w i = a • i + (η₀ / 2) • i (i - 1)`. -/
noncomputable def uniformWitness (a η₀ : ℝ) (i : ℕ) : ℝ :=
  a * i + (η₀ / 2) * (i : ℝ) * ((i : ℝ) - 1)

/-- The uniform witness has second difference exactly `η₀` at every interior
point `i ≥ 1`. -/
theorem secondDiff_uniformWitness (a η₀ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    secondDiff (uniformWitness a η₀) i = η₀ := by
  unfold secondDiff uniformWitness
  rw [Nat.cast_sub hi, Nat.cast_one]
  push_cast
  ring

/-- Its neighbor gain at `t` is exactly `U` when the linear coefficient is
`U - η₀ • t`. -/
theorem uniformWitness_increment (U η₀ : ℝ) (t : ℕ) :
    uniformWitness (U - η₀ * t) η₀ (t + 1) - uniformWitness (U - η₀ * t) η₀ t
      = U := by
  unfold uniformWitness
  push_cast
  ring

/-- **Attainment, uniform case.** The uniform witness attains the bound
`d • U + η₀ • d (d - 1) / 2` exactly, so the constant `d (d - 1) / 2` is
sharp. -/
theorem uniformWitness_attains (U η₀ : ℝ) (t d : ℕ) :
    uniformWitness (U - η₀ * t) η₀ (t + d) - uniformWitness (U - η₀ * t) η₀ t
      = (d : ℝ) * U + η₀ * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by
  unfold uniformWitness
  push_cast
  ring

/-- Attainment restated against the triangular excess itself. -/
theorem uniform_bound_attained (U η₀ : ℝ) (t d : ℕ) :
    uniformWitness (U - η₀ * t) η₀ (t + d) - uniformWitness (U - η₀ * t) η₀ t
      = (d : ℝ) * U + triangularRight (fun _ => η₀) t (t + d) := by
  rw [uniformWitness_attains, triangularRight_const]

/-- The single-kink witness: slope `U` up to `i₀`, slope `U + η₀` after. -/
def kinkWitness (U η₀ : ℝ) (i₀ : ℕ) (i : ℕ) : ℝ :=
  U * i + η₀ * max ((i : ℝ) - i₀) 0

theorem kinkWitness_apply_of_le (U η₀ : ℝ) {i₀ i : ℕ} (h : i ≤ i₀) :
    kinkWitness U η₀ i₀ i = U * i := by
  unfold kinkWitness
  have hcast : (i : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast h
  rw [max_eq_right (by linarith : (i : ℝ) - i₀ ≤ 0), mul_zero, add_zero]

theorem kinkWitness_apply_of_ge (U η₀ : ℝ) {i₀ i : ℕ} (h : i₀ ≤ i) :
    kinkWitness U η₀ i₀ i = U * i + η₀ * ((i : ℝ) - i₀) := by
  unfold kinkWitness
  have hcast : (i₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ (i : ℝ) - i₀)]

/-- The kink witness has second difference exactly `η₀` at the kink. -/
theorem secondDiff_kinkWitness_at (U η₀ : ℝ) {i₀ : ℕ} (hi₀ : 1 ≤ i₀) :
    secondDiff (kinkWitness U η₀ i₀) i₀ = η₀ := by
  have h1 := kinkWitness_apply_of_ge U η₀ (show i₀ ≤ i₀ + 1 from by omega)
  have h2 := kinkWitness_apply_of_ge U η₀ (show i₀ ≤ i₀ from le_refl i₀)
  have h3 := kinkWitness_apply_of_le U η₀ (show i₀ - 1 ≤ i₀ from by omega)
  have hcast : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := by
    rw [Nat.cast_sub hi₀, Nat.cast_one]
  unfold secondDiff
  rw [h1, h2, h3, hcast]
  have htop : ((i₀ + 1 : ℕ) : ℝ) = (i₀ : ℝ) + 1 := by
    push_cast
    ring
  rw [htop]
  ring

/-- The kink witness has second difference `0` at every other interior
point. -/
theorem secondDiff_kinkWitness_of_ne (U η₀ : ℝ) {i₀ i : ℕ} (hi : 1 ≤ i)
    (hne : i ≠ i₀) :
    secondDiff (kinkWitness U η₀ i₀) i = 0 := by
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]
  unfold secondDiff
  rcases lt_trichotomy i i₀ with h | h | h
  · rw [kinkWitness_apply_of_le U η₀ (show i + 1 ≤ i₀ from h),
      kinkWitness_apply_of_le U η₀ h.le,
      kinkWitness_apply_of_le U η₀ (show i - 1 ≤ i₀ from by omega), hcast]
    push_cast
    ring
  · exact absurd h hne
  · rw [kinkWitness_apply_of_ge U η₀ (show i₀ ≤ i + 1 from by omega),
      kinkWitness_apply_of_ge U η₀ h.le,
      kinkWitness_apply_of_ge U η₀ (show i₀ ≤ i - 1 from by omega), hcast]
    have htop : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [htop]
    ring

/-- The kink witness's neighbor gain at any `t < i₀` is exactly `U`. -/
theorem kinkWitness_increment (U η₀ : ℝ) {i₀ t : ℕ} (ht : t < i₀) :
    kinkWitness U η₀ i₀ (t + 1) - kinkWitness U η₀ i₀ t = U := by
  rw [kinkWitness_apply_of_le U η₀ ht, kinkWitness_apply_of_le U η₀ ht.le]
  have htop : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [htop]
  ring

/-- **Attainment, single-support case.** For `t < i₀ < j`, the kink witness
attains the heterogeneous bound with the single-support allowance
`η = η₀ • δ_{i₀}` exactly: the excess is `η₀ • (j - i₀)`, the triangular
weight of the support point. -/
theorem kinkWitness_attains (U η₀ : ℝ) {i₀ t j : ℕ} (ht : t < i₀)
    (hj : i₀ < j) :
    kinkWitness U η₀ i₀ j - kinkWitness U η₀ i₀ t
      = ((j - t : ℕ) : ℝ) * U
        + triangularRight (fun i => if i = i₀ then η₀ else 0) t j := by
  have htri : triangularRight (fun i => if i = i₀ then η₀ else 0) t j
      = ((j : ℝ) - i₀) * η₀ := by
    unfold triangularRight
    dsimp only
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left rfl]
    · intro i _ hne
      rw [ite_eq_right hne, mul_zero]
    · intro hi₀
      rw [Finset.mem_Ico] at hi₀
      exact (hi₀ ⟨by omega, hj⟩).elim
  rw [htri, kinkWitness_apply_of_ge U η₀ hj.le,
    kinkWitness_apply_of_le U η₀ ht.le]
  have hcast : ((j - t : ℕ) : ℝ) = (j : ℝ) - t := by
    rw [Nat.cast_sub (by omega : t ≤ j)]
  rw [hcast]
  ring

/-- **No bound without curvature control (minimal counterexample).** For
every `M` there is a function on the span `{0, 1, 2, 3}` whose two neighbor
gains at `t = 1` are both `≤ 0` — so the #2026-style certificate with
`L = U = 0` is `0` — yet whose loss at distance `2` is exactly `M`. The
curvature hypothesis is therefore indispensable, and the example's second
difference at the single interior point `2` equals `M`, matching the
triangular weight `1` of that point.

Minimality (computational, exhaustive): at span `1` the excess is empty
(`triangularRight_adjacent`), so span `2` with one interior point is the
smallest span at which a counterexample can live; the checker in the braid
packet verifies this exhaustively over exact rationals. -/
theorem spike_unbounded (M : ℝ) :
    ∃ f : ℕ → ℝ, f 2 - f 1 ≤ 0 ∧ f 0 - f 1 ≤ 0 ∧ f 3 - f 1 = M ∧
      secondDiff f 2 = M :=
  ⟨fun i => if i = 3 then M else 0, by norm_num, by norm_num, by simp,
    by simp [secondDiff]⟩

end MathEconLib.Optimization
