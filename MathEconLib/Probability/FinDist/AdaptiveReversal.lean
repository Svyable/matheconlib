/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.PolicyReversal

/-!
# Policy reversal when the experiment adapts to its own history

`PolicyReversal` bounds the chance that a better policy loses over `n` *independent* periods.
Real comparisons are rarely independent: a platform re-targets the next cohort after seeing the
last one, a regulator changes the audit after a bad quarter, a trader resizes after a loss. This
file drops independence and keeps only a *conditional* floor.

An `AdaptivePlay β n` is an `n`-period tree. At each node the period's outcome is drawn from a
law that may depend on everything realized so far, and the period's gain (the better policy's
payoff minus the other's in that realized state) may depend on that history too. The only
assumptions, checked at every node by `Floor l u m`, are

* the period gain lies in `[l, u]` on the support of that node's law, and
* its conditional mean, given the history, is at least `m`.

**Main result** (`adaptive_reversal_le`). With `l < u` and `m ≥ 0`, the probability that the
total realized gain over the `n` periods is not positive is at most
`exp (-2 n m ^ 2 / (u - l) ^ 2)`.

This is the Azuma–Hoeffding inequality in the form needed for an economic comparison. The proof
is an exponential supermartingale argument done by induction on the tree: `probTotalLe_le` is the
Chernoff step, and `expMoment_le` multiplies one conditional Hoeffding factor per period, using
`expect_exp_centered_le` from `Concentration`. Nothing about the gains is independent; their
joint law is whatever the history-dependent tree generates.

The supermartingale argument follows Anthropic's crypto-notes, note 000017
(`lean/shared/Shared/Probability/Concentration/Azuma.lean`, `pr_exists_sum_sub_ge_le` and
`azuma_hoeffding`, and `Adaptive.lean`, `azuma_chain`; dual MIT/CC0,
https://github.com/anthropics/crypto-notes). The tree formulation and the proofs here are written
for MathEconLib's `FinDist`; no code is copied.

## Main definitions

* `AdaptivePlay β n`: an `n`-period history-dependent comparison with outcomes in `β`.
* `AdaptivePlay.probTotalLe g c`: probability that the total realized gain is at most `c`.
* `AdaptivePlay.expMoment t g`: the exponential moment `E exp (-t * total gain)`.
* `AdaptivePlay.Floor l u m g`: every node's gain is in `[l, u]` with conditional mean `≥ m`.
* `AdaptivePlay.ofIid`: the same law and gain repeated, the independent special case.

## Main statements

* `AdaptivePlay.probTotalLe_le`: exponential Markov (Chernoff) bound along the tree.
* `AdaptivePlay.expMoment_le`: one conditional Hoeffding factor per period.
* `AdaptivePlay.adaptive_reversal_le`: the adaptive reversal bound.

## Tags

Azuma inequality, Hoeffding, supermartingale, adaptive experiment, policy comparison
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

universe u

/-- The single-law exponential bound behind every period of the adaptive argument: a gain in
`[l, u]` on the support satisfies `E exp (-t X) ≤ exp (-t E X + ((u - l) / 2) ^ 2 t ^ 2 / 2)`. -/
theorem expect_exp_neg_mul_le {β : Type*} [Fintype β] (d : FinDist β) (X : β → ℝ) {l u : ℝ}
    (hX : ∀ b ∈ d.support, l ≤ X b ∧ X b ≤ u) (t : ℝ) :
    d.expect (fun b => Real.exp (-t * X b)) ≤
      Real.exp (-t * d.expect X + ((u - l) / 2) ^ 2 * t ^ 2 / 2) := by
  have hh := expect_exp_centered_le d X hX (-t)
  rw [neg_sq] at hh
  have hfac : ∀ E : ℝ, d.expect (fun b => Real.exp (-t * X b)) =
      Real.exp (-t * E) * d.expect (fun b => Real.exp (-t * (X b - E))) := by
    intro E
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show -t * X b = -t * E + -t * (X b - E) by ring, Real.exp_add]
    ring
  rw [hfac (d.expect X), Real.exp_add]
  exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

/-- An `n`-period adaptive comparison with period outcomes in `β`. A `step` draws the period's
outcome from `law`, records the period gain `gain b`, and continues with a play `next b` that may
depend on the realized outcome. -/
inductive AdaptivePlay (β : Type u) [Fintype β] : ℕ → Type u
  /-- No periods remain. -/
  | done : AdaptivePlay β 0
  /-- One period, then a continuation chosen after seeing the outcome. -/
  | step {n : ℕ} (law : FinDist β) (gain : β → ℝ) (next : β → AdaptivePlay β n) :
      AdaptivePlay β (n + 1)

namespace AdaptivePlay

variable {β : Type u} [Fintype β]

/-- The probability that the total realized gain of the play is at most `c`, computed by the law
of total probability along the tree. -/
def probTotalLe : {n : ℕ} → AdaptivePlay β n → ℝ → ℝ
  | _, .done, c => if 0 ≤ c then 1 else 0
  | _, .step law gain next, c => law.expect fun b => probTotalLe (next b) (c - gain b)

/-- The exponential moment `E exp (-t * total gain)` of the play. -/
def expMoment (t : ℝ) : {n : ℕ} → AdaptivePlay β n → ℝ
  | _, .done => 1
  | _, .step law gain next => law.expect fun b => Real.exp (-t * gain b) * expMoment t (next b)

/-- The conditional floor: at every node the period gain lies in `[l, u]` on the support of that
node's law, and its conditional mean given the history is at least `m`. -/
def Floor (l u m : ℝ) : {n : ℕ} → AdaptivePlay β n → Prop
  | _, .done => True
  | _, .step law gain next =>
      (∀ b ∈ law.support, l ≤ gain b ∧ gain b ≤ u) ∧ m ≤ law.expect gain ∧
        ∀ b, Floor l u m (next b)

/-- The same law and gain in every period, regardless of history: the independent case. -/
def ofIid (law : FinDist β) (gain : β → ℝ) : (n : ℕ) → AdaptivePlay β n
  | 0 => .done
  | n + 1 => .step law gain fun _ => ofIid law gain n

/-- `probTotalLe` is a probability: it is nonnegative. -/
theorem probTotalLe_nonneg {n : ℕ} (g : AdaptivePlay β n) (c : ℝ) : 0 ≤ probTotalLe g c := by
  induction g generalizing c with
  | done =>
    simp only [probTotalLe]
    split_ifs <;> norm_num
  | step law gain next ih =>
    simp only [probTotalLe]
    exact expect_nonneg _ _ fun b => ih b _

/-- `probTotalLe` is a probability: it is at most one. -/
theorem probTotalLe_le_one {n : ℕ} (g : AdaptivePlay β n) (c : ℝ) : probTotalLe g c ≤ 1 := by
  induction g generalizing c with
  | done =>
    simp only [probTotalLe]
    split_ifs <;> norm_num
  | step law gain next ih =>
    simp only [probTotalLe]
    exact (expect_mono _ _ _ fun b => ih b _).trans_eq (expect_const _ _)

/-- The exponential moment is nonnegative. -/
theorem expMoment_nonneg (t : ℝ) {n : ℕ} (g : AdaptivePlay β n) : 0 ≤ expMoment t g := by
  induction g with
  | done => simp only [expMoment, zero_le_one]
  | step law gain next ih =>
    simp only [expMoment]
    exact expect_nonneg _ _ fun b => mul_nonneg (Real.exp_pos _).le (ih b)

/-- **Chernoff step along the tree.** For a nonnegative tilt `t`, the probability that the total
gain is at most `c` is at most `exp (t c) * E exp (-t * total gain)`. -/
theorem probTotalLe_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (g : AdaptivePlay β n) (c : ℝ) :
    probTotalLe g c ≤ Real.exp (t * c) * expMoment t g := by
  induction g generalizing c with
  | done =>
    simp only [probTotalLe, expMoment, mul_one]
    split_ifs with hc
    · exact Real.one_le_exp (mul_nonneg ht hc)
    · exact (Real.exp_pos _).le
  | step law gain next ih =>
    simp only [probTotalLe, expMoment]
    calc law.expect (fun b => probTotalLe (next b) (c - gain b))
        ≤ law.expect (fun b => Real.exp (t * (c - gain b)) * expMoment t (next b)) :=
          expect_mono _ _ _ fun b => ih b (c - gain b)
      _ = Real.exp (t * c) *
            law.expect (fun b => Real.exp (-t * gain b) * expMoment t (next b)) := by
          simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [show t * (c - gain b) = t * c + -t * gain b by ring, Real.exp_add]
          ring

/-- **One conditional Hoeffding factor per period.** Under the floor, for a nonnegative tilt `t`,
`E exp (-t * total gain) ≤ exp (n (-t m + ((u - l) / 2) ^ 2 t ^ 2 / 2))`. -/
theorem expMoment_le {l u m t : ℝ} (ht : 0 ≤ t) {n : ℕ} (g : AdaptivePlay β n)
    (hg : Floor l u m g) :
    expMoment t g ≤ Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) := by
  induction g with
  | done => simp [expMoment]
  | @step n law gain next ih =>
    simp only [Floor] at hg
    obtain ⟨hb, hm, hnext⟩ := hg
    have hone : law.expect (fun b => Real.exp (-t * gain b)) ≤
        Real.exp (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2) := by
      refine (expect_exp_neg_mul_le law gain hb t).trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_left hm ht]
    have hfac : law.expect (fun b => Real.exp (-t * gain b) *
          Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2))) =
        law.expect (fun b => Real.exp (-t * gain b)) *
          Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) := by
      simp only [expect_eq_sum, smul_eq_mul, Finset.sum_mul, mul_assoc]
    simp only [expMoment]
    calc law.expect (fun b => Real.exp (-t * gain b) * expMoment t (next b))
        ≤ law.expect (fun b => Real.exp (-t * gain b) *
            Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2))) :=
          expect_mono _ _ _ fun b =>
            mul_le_mul_of_nonneg_left (ih b (hnext b)) (Real.exp_pos _).le
      _ = law.expect (fun b => Real.exp (-t * gain b)) *
            Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) := hfac
      _ ≤ Real.exp (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2) *
            Real.exp (n * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hone (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (-t * m + ((u - l) / 2) ^ 2 * t ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Adaptive policy reversal bound.** Over an `n`-period comparison in which the law of each
period and the gain may depend on the realized history, if every period gain lies in `[l, u]` and
has conditional mean at least `m ≥ 0` given the history, then the better policy's total realized
gain is nonpositive with probability at most `exp (-2 n m ^ 2 / (u - l) ^ 2)`. -/
theorem adaptive_reversal_le {l u m : ℝ} {n : ℕ} (g : AdaptivePlay β n) (hg : Floor l u m g)
    (hlu : l < u) (hm : 0 ≤ m) :
    probTotalLe g 0 ≤ Real.exp (-2 * n * m ^ 2 / (u - l) ^ 2) := by
  have hw : 0 < u - l := sub_pos.mpr hlu
  have hw0 : u - l ≠ 0 := hw.ne'
  have ht : 0 ≤ 4 * m / (u - l) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hm) (pow_pos hw 2).le
  refine (probTotalLe_le ht g 0).trans ?_
  rw [mul_zero, Real.exp_zero, one_mul]
  refine (expMoment_le ht g hg).trans_eq (congrArg Real.exp ?_)
  field_simp
  ring

/-- The repeated play satisfies the floor whenever its single period does. -/
theorem floor_ofIid {l u m : ℝ} {law : FinDist β} {gain : β → ℝ}
    (hX : ∀ b ∈ law.support, l ≤ gain b ∧ gain b ≤ u) (hm : m ≤ law.expect gain) :
    ∀ n, Floor l u m (ofIid law gain n)
  | 0 => by simp only [ofIid, Floor]
  | n + 1 => by
    simp only [ofIid, Floor]
    exact ⟨hX, hm, fun _ => floor_ofIid hX hm n⟩

/-- The independent special case recovered from the adaptive bound: repeating one law with mean
gain `E X ≥ 0` in `[l, u]` gives `exp (-2 n (E X) ^ 2 / (u - l) ^ 2)`. -/
theorem iid_reversal_le {l u : ℝ} (law : FinDist β) (gain : β → ℝ)
    (hX : ∀ b ∈ law.support, l ≤ gain b ∧ gain b ≤ u) (hlu : l < u) (hm : 0 ≤ law.expect gain)
    (n : ℕ) :
    probTotalLe (ofIid law gain n) 0 ≤
      Real.exp (-2 * n * (law.expect gain) ^ 2 / (u - l) ^ 2) :=
  adaptive_reversal_le _ (floor_ofIid hX le_rfl n) hlu hm

end AdaptivePlay

end MathEconLib.Probability.FinDist
