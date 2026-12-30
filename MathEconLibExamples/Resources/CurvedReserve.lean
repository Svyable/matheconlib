/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.CurvatureBraid
public import MathEconLibExamples.Resources.DynamicReserve
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reserve certificates under bounded curvature violations

`ReserveCertificate.loss_bound` (PR #1352) certifies a reserve target from
two neighbor comparisons, but only when the true score is exactly discretely
concave. This file is the curvature-relaxed client: the score table may
violate concavity, as long as its second differences are bounded by a
heterogeneous allowance `η`. The decision loss is then bounded by the
neighbor certificate of `ReserveCertificate` *plus* the triangular weighted
sum of the `η i` over the open span, via
`MathEconLib.Optimization.sub_le_certificate_add_triangular`.

Two forms are given: a pointwise interval bound for any feasible target
(`curved_interval_bound`, the analogue of `interval_bound`), and a max-form
loss bound against the endpoints of the feasible interval
(`curved_loss_bound`, the analogue of `loss_bound`), which additionally
needs `η ≥ 0` on the interval so the triangular excess is monotone in the
span. `curved_reserve_loss` instantiates the max form on the
`DynamicReserve` model of PR #1352, with the feasible interval
`[s − need r, min n (s + supply r)]` read off `DynamicReserve.feasible`,
exactly as in `ReserveCertificate.reserve_loss`.

The final section computes the bound exactly on a concrete trial table:
both endpoint bounds are attained, so the triangular correction is not an
artifact of the proof.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal
open MathEconLib.Optimization

namespace MathEconLibExamples.CurvedReserve

variable {n : ℕ} {L U : ℝ}

/-- The natural-number extension of a finite score table, zero past the
table. Second differences and triangular sums are stated for this
extension. -/
def extend (score : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun k => if h : k < n + 1 then score ⟨k, h⟩ else 0

theorem extend_apply (score : Fin (n + 1) → ℝ) {k : ℕ} (hk : k < n + 1) :
    extend score k = score ⟨k, hk⟩ :=
  dite_eq_left hk

theorem extend_apply_fin (score : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    extend score i.val = score i := by
  rw [extend_apply score i.isLt]

/-- With nonnegative allowances the left triangular excess grows as the
span widens to the left. -/
theorem triangularLeft_mono (η : ℕ → ℝ) {lo hi a b t : ℕ}
    (hη : ∀ i, lo < i → i < hi → 0 ≤ η i)
    (hle : a ≤ b) (hthi : t ≤ hi) (hlo : lo ≤ a) :
    triangularLeft η b t ≤ triangularLeft η a t := by
  rw [triangularLeft_unfold η b t, triangularLeft_unfold η a t]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => ((i : ℝ) - (a : ℝ)) * η i)
    (Finset.Ico_subset_Ico_left (by omega : a + 1 ≤ b + 1)) ?_)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hab : (a : ℝ) ≤ b := by exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right (by linarith) (hη i (by omega) (by omega))
  · intro i hi _
    rw [Finset.mem_Ico] at hi
    exact mul_nonneg (sub_nonneg.mpr
      (by exact_mod_cast Nat.le_of_succ_le hi.1)) (hη i (by omega) (by omega))

/-- With nonnegative allowances the right triangular excess grows as the
span widens to the right. -/
theorem triangularRight_mono (η : ℕ → ℝ) {lo hi t b c : ℕ}
    (hη : ∀ i, lo < i → i < hi → 0 ≤ η i)
    (hbc : b ≤ c) (hchi : c ≤ hi) (hlo : lo ≤ t) :
    triangularRight η t b ≤ triangularRight η t c := by
  rw [triangularRight_unfold η t b, triangularRight_unfold η t c]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => ((c : ℝ) - (i : ℝ)) * η i)
    (Finset.Ico_subset_Ico_right hbc) ?_)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
    exact mul_le_mul_of_nonneg_right (by linarith) (hη i (by omega) (by omega))
  · intro i hi _
    rw [Finset.mem_Ico] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi.2.le))
      (hη i (by omega) (by omega))

theorem triangularLeft_nonneg (η : ℕ → ℝ) {lo hi a b : ℕ}
    (hη : ∀ i, lo < i → i < hi → 0 ≤ η i)
    (ha : lo ≤ a) (_hab : a ≤ b) (hbi : b ≤ hi) :
    0 ≤ triangularLeft η a b := by
  rw [triangularLeft_unfold η a b]
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_succ_le hi.1))
    (hη i (by omega) (by omega))

/-- **Curved interval bound.** The pointwise analogue of
`ReserveCertificate.interval_bound` with exact concavity replaced by the
curvature hypothesis `secondDiff (extend score) i ≤ η i`: the loss at any
feasible `j` exceeds the signed neighboring-gain certificate by at most the
triangular weighted sum of the `η i` over the open span. The neighbor
hypotheses are the true-score neighbor gains, in the same shape as
`interval_bound`'s after the extension is evaluated at the predecessor and
successor indices. No sign condition on `η`. -/
theorem curved_interval_bound (score : Fin (n + 1) → ℝ) (η : ℕ → ℝ)
    {lo hi : ℕ} {t : Fin (n + 1)} (ht : lo ≤ t.val ∧ t.val ≤ hi)
    (hl : lo < t.val → extend score (t.val - 1) - extend score t.val ≤ L)
    (hu : t.val < hi → extend score (t.val + 1) - extend score t.val ≤ U)
    (hη : ∀ i, lo < i → i < hi → secondDiff (extend score) i ≤ η i)
    (j : Fin (n + 1)) (hj : lo ≤ j.val ∧ j.val ≤ hi) :
    score j - score t ≤ ((t.val - j.val : ℕ) : ℝ) * L
      + ((j.val - t.val : ℕ) : ℝ) * U
      + (if j.val ≤ t.val then triangularLeft η j.val t.val
        else triangularRight η t.val j.val) := by
  have hb := sub_le_certificate_add_triangular ht hj hl hu hη
  rwa [extend_apply_fin score j, extend_apply_fin score t] at hb

/-- **Curved loss bound.** The analogue of `ReserveCertificate.loss_bound`:
against the endpoints of the feasible interval, in max form. Needs
`η ≥ 0` on the interval (for monotonicity of the triangular excess) and
nonnegative allowances `L, U`, exactly as `loss_bound` does. -/
theorem curved_loss_bound (score : Fin (n + 1) → ℝ) (η : ℕ → ℝ)
    {lo hi : ℕ} {t : Fin (n + 1)} (ht : lo ≤ t.val ∧ t.val ≤ hi)
    (hl : lo < t.val → extend score (t.val - 1) - extend score t.val ≤ L)
    (hu : t.val < hi → extend score (t.val + 1) - extend score t.val ≤ U)
    (hη : ∀ i, lo < i → i < hi → secondDiff (extend score) i ≤ η i)
    (hηnn : ∀ i, lo < i → i < hi → 0 ≤ η i)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (j : Fin (n + 1)) (hj : lo ≤ j.val ∧ j.val ≤ hi) :
    score j - score t ≤ max (((t.val - lo : ℕ) : ℝ) * L
        + triangularLeft η lo t.val)
      (((hi - t.val : ℕ) : ℝ) * U + triangularRight η t.val hi) := by
  have hb := curved_interval_bound score η ht hl hu hη j hj
  rcases lt_trichotomy j.val t.val with h | h | h
  · refine hb.trans (le_max_of_le_left ?_)
    rw [ite_eq_left h.le, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_mul,
      add_zero]
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le_sub_left hj.1 t.val) hL)
      (triangularLeft_mono η hηnn hj.1 ht.2 (le_refl lo))
  · have hje : j = t := Fin.ext h
    subst hje
    rw [sub_self]
    exact le_max_of_le_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hL)
      (triangularLeft_nonneg η hηnn (le_refl lo) ht.1 ht.2))
  · refine hb.trans (le_max_of_le_right ?_)
    rw [ite_eq_right (not_le.mpr h), Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      zero_mul, zero_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le_sub_right hj.2 t.val) hU)
      (triangularRight_mono η hηnn hj.2 (le_refl hi) ht.1)

open MathEconLibExamples.DynamicReserve

variable {R : Type*} [Fintype R] [DecidableEq R] (m : Market R)
  (β : ℝ≥0) (hβ : β < 1) (r : R) (s t : Fin (n + 1))

/-- **Curved reserve loss.** The curvature-relaxed form of
`ReserveCertificate.reserve_loss`, on the same `DynamicReserve` model and
with the same feasible interval `[s − need r, min n (s + supply r)]`: if
the true payoff's second differences are bounded by `η ≥ 0` and the two
true-score neighbor gains at `t` are at most `L` and `U`, then the
one-decision loss of holding target `t` is at most the larger of the two
endpoint certificates, each enlarged by its triangular curvature excess. -/
theorem curved_reserve_loss (η : ℕ → ℝ)
    (ht : t ∈ (model m n).menu (r, s))
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hl : ∀ i ∈ (model m n).menu (r, s), i.val + 1 = t.val →
      payoff m β hβ r s i - payoff m β hβ r s t ≤ L)
    (hu : ∀ i ∈ (model m n).menu (r, s), t.val + 1 = i.val →
      payoff m β hβ r s i - payoff m β hβ r s t ≤ U)
    (hη : ∀ i, s.val - m.need r < i → i < min n (s.val + m.supply r) →
      secondDiff (extend (payoff m β hβ r s)) i ≤ η i)
    (hηnn : ∀ i, s.val - m.need r < i → i < min n (s.val + m.supply r) →
      0 ≤ η i) :
    valueFunction (model m n) β hβ (r, s) - payoff m β hβ r s t ≤
      max (((t.val - (s.val - m.need r) : ℕ) : ℝ) * L
          + triangularLeft η (s.val - m.need r) t.val)
        (((min n (s.val + m.supply r) - t.val : ℕ) : ℝ) * U
          + triangularRight η t.val (min n (s.val + m.supply r))) := by
  obtain ⟨j, hj, he⟩ := attained (model m n) β
    (valueFunction (model m n) β hβ) (r, s)
  rw [show bellman (model m n) β (valueFunction (model m n) β hβ)
      = valueFunction (model m n) β hβ from fixed (model m n) β hβ] at he
  have ht' := (feasible m r s t).mp ht
  have hj' := (feasible m r s j).mp hj
  have hmem (i : Fin (n + 1)) (hi1 : s.val - m.need r ≤ i.val)
      (hi2 : i.val ≤ min n (s.val + m.supply r)) :
      i ∈ (model m n).menu (r, s) :=
    (feasible m r s i).mpr ⟨by omega, by omega⟩
  have hb : payoff m β hβ r s j - payoff m β hβ r s t ≤
      max (((t.val - (s.val - m.need r) : ℕ) : ℝ) * L
          + triangularLeft η (s.val - m.need r) t.val)
        (((min n (s.val + m.supply r) - t.val : ℕ) : ℝ) * U
          + triangularRight η t.val (min n (s.val + m.supply r))) := by
    apply curved_loss_bound (payoff m β hβ r s) η
      ⟨by omega, by omega⟩ _ _ hη hηnn hL hU j ⟨by omega, by omega⟩
    · intro hlt
      have h1 := hl ⟨t.val - 1, by omega⟩
        (hmem _ (show s.val - m.need r ≤ t.val - 1 by omega)
          (show t.val - 1 ≤ min n (s.val + m.supply r) by omega))
        (show t.val - 1 + 1 = t.val by omega)
      rw [extend_apply (payoff m β hβ r s) (show t.val - 1 < n + 1 by omega),
        extend_apply_fin]
      exact h1
    · intro hlt
      have h1 := hu ⟨t.val + 1, by omega⟩
        (hmem _ (show s.val - m.need r ≤ t.val + 1 by omega)
          (show t.val + 1 ≤ min n (s.val + m.supply r) by omega))
        (show t.val + 1 = t.val + 1 by rfl)
      rw [extend_apply (payoff m β hβ r s) (show t.val + 1 < n + 1 by omega),
        extend_apply_fin]
      exact h1
  rw [he, ← payoff_eq]
  exact hb

/-- A concrete trial continuation table on the menu `[0, 4]`, deliberately
not concave: its second differences are `2, -1, -1`. -/
def trialTable (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 4
    else if k = 3 then 6 else if k = 4 then 7 else 0

/-- The exact second-difference table of `trialTable` on the interior
points `1, 2, 3` of `[0, 4]`. -/
def trialEta (k : ℕ) : ℝ :=
  if k = 1 then 2 else if k = 2 then -1 else if k = 3 then -1 else 0

/-- The curved bound holds for the trial table at target `2` with
neighbor allowances `L = -3`, `U = 2` read off the table itself. -/
theorem trial_bound (j : ℕ) (hj : j ≤ 4) :
    trialTable j - trialTable 2 ≤ ((2 - j : ℕ) : ℝ) * (-3)
      + ((j - 2 : ℕ) : ℝ) * 2
      + (if j ≤ 2 then triangularLeft trialEta j 2
        else triangularRight trialEta 2 j) := by
  apply sub_le_certificate_add_triangular (lo := 0) (hi := 4) (t := 2)
    (f := trialTable) (η := trialEta) (L := -3) (U := 2)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨Nat.zero_le j, hj⟩
  · intro _
    norm_num [trialTable]
  · intro _
    norm_num [trialTable]
  · intro i hi1 hi2
    interval_cases i <;> norm_num [secondDiff_unfold, trialTable, trialEta]

/-- The right endpoint bound is attained exactly: the loss `3` equals the
certificate `2 • 2` plus the triangular excess `(4 - 3) • η₃ = -1`. -/
theorem trial_right_attains :
    trialTable 4 - trialTable 2
      = ((4 - 2 : ℕ) : ℝ) * 2 + triangularRight trialEta 2 4
    ∧ trialTable 4 - trialTable 2 = 3 := by
  have hIco : Finset.Ico (2 + 1) 4 = {3} := by decide
  have hTR : triangularRight trialEta 2 4 = -1 := by
    rw [triangularRight_unfold, hIco, Finset.sum_singleton]
    norm_num [trialEta]
  constructor
  · rw [hTR]
    norm_num [trialTable]
  · norm_num [trialTable]

/-- The left endpoint bound is attained exactly: the loss `-4` equals the
certificate `2 • (-3)` plus the triangular excess `(1 - 0) • η₁ = 2`. -/
theorem trial_left_attains :
    trialTable 0 - trialTable 2
      = ((2 - 0 : ℕ) : ℝ) * (-3) + triangularLeft trialEta 0 2
    ∧ trialTable 0 - trialTable 2 = -4 := by
  have hIco : Finset.Ico (0 + 1) 2 = {1} := by decide
  have hTL : triangularLeft trialEta 0 2 = 2 := by
    rw [triangularLeft_unfold, hIco, Finset.sum_singleton]
    norm_num [trialEta]
  constructor
  · rw [hTL]
    norm_num [trialTable]
  · norm_num [trialTable]

end MathEconLibExamples.CurvedReserve
