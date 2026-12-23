/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.BlackwellGarbling
public import MathEconLib.Probability.TiltIdentity

/-!
# A closer signal can leak more information

Two ways to measure how much a signal reveals about a binary state disagree, and this file pins
down the disagreement inside Blackwell's comparison of experiments.

* **Distance.** For a binary experiment that draws the signal from `p` in state `0` and from `q`
  in state `1`, the value to a decision maker who must guess the state, with equal prior and a
  payoff of one for a correct guess, is `(1 + tvDist p q) / 2` (`guessValue_binaryExperiment`).
  Total variation is exactly the one-shot guessing advantage, and it can only shrink under
  garbling (`tvDist_le_of_isGarbling`).
* **Information.** The mutual information `binaryMI p q` of `TiltIdentity` measures what the signal
  leaks about the state.

The two orders reverse on a concrete pair (`closer_signal_leaks_more`). A noisy coin that matches
the state four times in five has total variation `3/5`; an erasure channel that reveals the state
two times in five and is otherwise blank has total variation `2/5`. The erasure channel is the
*closer* pair, so a one-shot guesser strictly prefers the coin, yet it leaks *more* information:
`(2/5) log 2` nats against `(13/5) log 2 - log 5`. Neither experiment is a garbling of the other,
so Blackwell's order does not rank them, and no single distance between the two signal laws can
stand in for leakage. In regulation terms: capping how well an observer can guess the state does
not cap what the observer learns about it.

The two pairs are the coin and erasure pairs of Anthropic's crypto-notes, note 000133
("Statistical Difference is in SZK for all constant thresholds", whose table records that each
information alone orders them opposite to distance; dual MIT/CC0,
https://github.com/anthropics/crypto-notes). The decision-theoretic reading, the garbling
contraction and the non-comparability proofs are new here.

## Main statements

* `tvDist_le_of_isGarbling`: total variation cannot increase under a garbling.
* `guessValue_binaryExperiment`: the equal-prior guessing value is `(1 + tvDist p q) / 2`.
* `closer_signal_leaks_more`: smaller distance, larger information, and neither experiment is a
  garbling of the other.

## Tags

Blackwell order, garbling, total variation, mutual information, information design, privacy
-/

@[expose] public noncomputable section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The binary experiment that draws the signal from `p` in state `0` and from `q` otherwise. -/
def binaryExperiment (p q : FinDist X) : FiniteExperiment (Fin 2) X where
  kernel θ x := (if θ = 0 then p else q).pmf x
  kernel_nonneg θ x := (if θ = 0 then p else q).nonneg x
  kernel_sum_one θ := (if θ = 0 then p else q).sum_one

/-- In state `0` the binary experiment draws from `p`. -/
lemma binaryExperiment_kernel_zero (p q : FinDist X) (x : X) :
    (binaryExperiment p q).kernel 0 x = p.pmf x := rfl

/-- In state `1` the binary experiment draws from `q`. -/
lemma binaryExperiment_kernel_one (p q : FinDist X) (x : X) :
    (binaryExperiment p q).kernel 1 x = q.pmf x := rfl

/-- **Garbling contracts total variation.** If the binary experiment `(p', q')` is a garbling of
`(p, q)`, its two signal laws are at most as far apart as those of `(p, q)`. -/
theorem tvDist_le_of_isGarbling {p q : FinDist X} {p' q' : FinDist Y}
    (h : IsGarbling (binaryExperiment p q) (binaryExperiment p' q')) :
    tvDist p' q' ≤ tvDist p q := by
  obtain ⟨M, hM0, hM1, hF⟩ := h
  have hp' : ∀ y, p'.pmf y = ∑ x, p.pmf x * M x y := fun y => by
    simpa only [binaryExperiment_kernel_zero] using hF 0 y
  have hq' : ∀ y, q'.pmf y = ∑ x, q.pmf x * M x y := fun y => by
    simpa only [binaryExperiment_kernel_one] using hF 1 y
  have hterm : ∀ y, |p'.pmf y - q'.pmf y| ≤ ∑ x, |p.pmf x - q.pmf x| * M x y := by
    intro y
    rw [hp', hq', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hM0 x y)]
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y, |p'.pmf y - q'.pmf y| ≤ ∑ y, ∑ x, |p.pmf x - q.pmf x| * M x y :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ x, |p.pmf x - q.pmf x| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, hM1 x, mul_one]

/-- The payoff of guessing the state: one for a correct guess, zero otherwise. -/
def guessPayoff (θ a : Fin 2) : ℝ := if θ = a then 1 else 0

private lemma guessPayoff_zero_zero : guessPayoff 0 0 = 1 := rfl
private lemma guessPayoff_one_zero : guessPayoff 1 0 = 0 := rfl
private lemma guessPayoff_zero_one : guessPayoff 0 1 = 0 := rfl
private lemma guessPayoff_one_one : guessPayoff 1 1 = 1 := rfl

/-- **Total variation is the guessing advantage.** With an equal prior and a unit payoff for a
correct guess, the value of the binary experiment `(p, q)` is `(1 + tvDist p q) / 2`. -/
theorem guessValue_binaryExperiment (p q : FinDist X) :
    experimentValue (fun _ => 1 / 2) (binaryExperiment p q) guessPayoff =
      (1 + tvDist p q) / 2 := by
  have h0 : ∀ x, signalPayoff (fun _ => 1 / 2) (binaryExperiment p q) guessPayoff x 0 =
      p.pmf x / 2 := by
    intro x
    simp only [signalPayoff, Fin.sum_univ_two, binaryExperiment_kernel_zero,
      binaryExperiment_kernel_one, guessPayoff_zero_zero, guessPayoff_one_zero]
    ring
  have h1 : ∀ x, signalPayoff (fun _ => 1 / 2) (binaryExperiment p q) guessPayoff x 1 =
      q.pmf x / 2 := by
    intro x
    simp only [signalPayoff, Fin.sum_univ_two, binaryExperiment_kernel_zero,
      binaryExperiment_kernel_one, guessPayoff_zero_one, guessPayoff_one_one]
    ring
  have hsup : ∀ x (hne : (Finset.univ : Finset (Fin 2)).Nonempty),
      Finset.sup' Finset.univ hne (signalPayoff (fun _ => 1 / 2) (binaryExperiment p q)
        guessPayoff x) = (1 / 4) * (p.pmf x + q.pmf x + |p.pmf x - q.pmf x|) := by
    intro x hne
    have hmax : Finset.sup' Finset.univ hne
        (signalPayoff (fun _ => 1 / 2) (binaryExperiment p q) guessPayoff x) =
        max (p.pmf x / 2) (q.pmf x / 2) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · exact fun _ => (h0 x).trans_le (le_max_left _ _)
        · exact fun _ => (h1 x).trans_le (le_max_right _ _)
      · rw [← h0 x, ← h1 x]
        exact max_le (Finset.le_sup' _ (Finset.mem_univ 0))
          (Finset.le_sup' _ (Finset.mem_univ 1))
    rw [hmax]
    rcases le_total (p.pmf x) (q.pmf x) with h | h
    · have hm : p.pmf x / 2 ≤ q.pmf x / 2 := by linarith
      have ha : p.pmf x - q.pmf x ≤ 0 := by linarith
      rw [max_eq_right hm, abs_of_nonpos ha]
      ring
    · have hm : q.pmf x / 2 ≤ p.pmf x / 2 := by linarith
      have ha : 0 ≤ p.pmf x - q.pmf x := by linarith
      rw [max_eq_left hm, abs_of_nonneg ha]
      ring
  unfold experimentValue
  refine (Finset.sum_congr rfl fun x _ => hsup x _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, p.sum_one, q.sum_one]
  unfold tvDist
  ring

/-! ## The coin and the erasure channel -/

/-- Coin, state `0`: the signal matches the state with probability `4/5`. -/
def coinSignalZero : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 4 / 5 else 1 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Coin, state `1`. -/
def coinSignalOne : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 1 / 5 else 4 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Erasure channel, state `0`: the signal reveals the state (outcome `0`) with probability
`2/5` and is otherwise the blank outcome `2`. -/
def erasureSignalZero : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 2 / 5 else if a = 1 then 0 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

/-- Erasure channel, state `1`: reveal outcome `1` with probability `2/5`, otherwise blank. -/
def erasureSignalOne : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 0 else if a = 1 then 2 / 5 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

private lemma coinSignalZero_zero : coinSignalZero.pmf 0 = 4 / 5 := rfl
private lemma coinSignalZero_one : coinSignalZero.pmf 1 = 1 / 5 := rfl
private lemma coinSignalOne_zero : coinSignalOne.pmf 0 = 1 / 5 := rfl
private lemma coinSignalOne_one : coinSignalOne.pmf 1 = 4 / 5 := rfl
private lemma erasureSignalZero_zero : erasureSignalZero.pmf 0 = 2 / 5 := rfl
private lemma erasureSignalZero_one : erasureSignalZero.pmf 1 = 0 := rfl
private lemma erasureSignalZero_two : erasureSignalZero.pmf 2 = 3 / 5 := rfl
private lemma erasureSignalOne_zero : erasureSignalOne.pmf 0 = 0 := rfl
private lemma erasureSignalOne_one : erasureSignalOne.pmf 1 = 2 / 5 := rfl
private lemma erasureSignalOne_two : erasureSignalOne.pmf 2 = 3 / 5 := rfl

/-- The coin's two signal laws are at total variation `3/5`. -/
theorem tvDist_coinSignal : tvDist coinSignalZero coinSignalOne = 3 / 5 := by
  unfold tvDist
  rw [Fin.sum_univ_two, coinSignalZero_zero, coinSignalZero_one, coinSignalOne_zero,
    coinSignalOne_one]
  norm_num

/-- The erasure channel's two signal laws are at total variation `2/5`. -/
theorem tvDist_erasureSignal : tvDist erasureSignalZero erasureSignalOne = 2 / 5 := by
  unfold tvDist
  rw [Fin.sum_univ_three, erasureSignalZero_zero, erasureSignalZero_one, erasureSignalZero_two,
    erasureSignalOne_zero, erasureSignalOne_one, erasureSignalOne_two]
  norm_num

/-- The coin leaks `u(3/5) = (4/5) log (8/5) + (1/5) log (2/5)` nats. -/
theorem binaryMI_coinSignal :
    binaryMI coinSignalZero coinSignalOne =
      (4 / 5) * Real.log (8 / 5) + (1 / 5) * Real.log (2 / 5) := by
  have ht0 : tilt coinSignalZero coinSignalOne 0 = 3 / 5 := by
    rw [tilt, ite_eq_right (by rw [coinSignalZero_zero, coinSignalOne_zero]; norm_num),
      coinSignalZero_zero, coinSignalOne_zero]
    norm_num
  have ht1 : tilt coinSignalZero coinSignalOne 1 = -(3 / 5) := by
    rw [tilt, ite_eq_right (by rw [coinSignalZero_one, coinSignalOne_one]; norm_num),
      coinSignalZero_one, coinSignalOne_one]
    norm_num
  have hm0 : (equalMixture coinSignalZero coinSignalOne).pmf 0 = 1 / 2 := by
    rw [equalMixture_pmf, coinSignalZero_zero, coinSignalOne_zero]; norm_num
  have hm1 : (equalMixture coinSignalZero coinSignalOne).pmf 1 = 1 / 2 := by
    rw [equalMixture_pmf, coinSignalZero_one, coinSignalOne_one]; norm_num
  have hu : tiltU (3 / 5) = (4 / 5) * Real.log (8 / 5) + (1 / 5) * Real.log (2 / 5) := by
    rw [tiltU, show (1 : ℝ) + 3 / 5 = 8 / 5 by norm_num,
      show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
      show (8 / 5 : ℝ) / 2 = 4 / 5 by norm_num,
      show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num]
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_two, hm0, hm1, ht0, ht1, tiltU_neg, hu]
  ring

/-- The erasure channel leaks `(2/5) log 2` nats: it is fully informative two times in five and
silent otherwise. -/
theorem binaryMI_erasureSignal :
    binaryMI erasureSignalZero erasureSignalOne = (2 / 5) * Real.log 2 := by
  have ht0 : tilt erasureSignalZero erasureSignalOne 0 = 1 := by
    rw [tilt, ite_eq_right (by rw [erasureSignalZero_zero, erasureSignalOne_zero]; norm_num),
      erasureSignalZero_zero, erasureSignalOne_zero]
    norm_num
  have ht1 : tilt erasureSignalZero erasureSignalOne 1 = -1 := by
    rw [tilt, ite_eq_right (by rw [erasureSignalZero_one, erasureSignalOne_one]; norm_num),
      erasureSignalZero_one, erasureSignalOne_one]
    norm_num
  have ht2 : tilt erasureSignalZero erasureSignalOne 2 = 0 := by
    rw [tilt, ite_eq_right (by rw [erasureSignalZero_two, erasureSignalOne_two]; norm_num),
      erasureSignalZero_two, erasureSignalOne_two]
    norm_num
  have hm0 : (equalMixture erasureSignalZero erasureSignalOne).pmf 0 = 1 / 5 := by
    rw [equalMixture_pmf, erasureSignalZero_zero, erasureSignalOne_zero]; norm_num
  have hm1 : (equalMixture erasureSignalZero erasureSignalOne).pmf 1 = 1 / 5 := by
    rw [equalMixture_pmf, erasureSignalZero_one, erasureSignalOne_one]; norm_num
  have hm2 : (equalMixture erasureSignalZero erasureSignalOne).pmf 2 = 3 / 5 := by
    rw [equalMixture_pmf, erasureSignalZero_two, erasureSignalOne_two]; norm_num
  have hu1 : tiltU 1 = Real.log 2 := by
    unfold tiltU
    norm_num [Real.log_zero]
  have hu0 : tiltU 0 = 0 := by
    unfold tiltU
    norm_num [Real.log_one]
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_three, hm0, hm1, hm2, ht0, ht1, ht2,
    tiltU_neg, hu1, hu0]
  ring

/-- The coin leaks strictly less than the erasure channel. The comparison reduces to
`2 ^ 11 < 5 ^ 5`. -/
theorem binaryMI_coinSignal_lt_erasureSignal :
    binaryMI coinSignalZero coinSignalOne < binaryMI erasureSignalZero erasureSignalOne := by
  have h85 : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
    rw [show (8 / 5 : ℝ) = 2 ^ 3 / 5 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h25 : Real.log (2 / 5) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hpow : Real.log ((2 : ℝ) ^ 11) < Real.log ((5 : ℝ) ^ 5) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  rw [binaryMI_coinSignal, binaryMI_erasureSignal, h85, h25]
  linarith

/-- The erasure channel is not a garbling of the coin. In state `0` the erasure channel never shows
outcome `1`, and both coin signals have positive probability in state `0`, so a garbling would
have to send both coin signals away from outcome `1`; but in state `1` that outcome has probability
`2/5`. -/
theorem not_isGarbling_coinSignal_erasureSignal :
    ¬ IsGarbling (binaryExperiment coinSignalZero coinSignalOne)
      (binaryExperiment erasureSignalZero erasureSignalOne) := by
  rintro ⟨M, hM0, -, hF⟩
  have h0 := hF 0 1
  have h1 := hF 1 1
  simp only [Fin.sum_univ_two, binaryExperiment_kernel_zero, binaryExperiment_kernel_one,
    coinSignalZero_zero, coinSignalZero_one, coinSignalOne_zero, coinSignalOne_one,
    erasureSignalZero_one, erasureSignalOne_one] at h0 h1
  linarith [hM0 0 1, hM0 1 1]

/-- The coin is not a garbling of the erasure channel: garbling contracts total variation, and the
coin's `3/5` exceeds the erasure channel's `2/5`. -/
theorem not_isGarbling_erasureSignal_coinSignal :
    ¬ IsGarbling (binaryExperiment erasureSignalZero erasureSignalOne)
      (binaryExperiment coinSignalZero coinSignalOne) := by
  intro h
  have := tvDist_le_of_isGarbling h
  rw [tvDist_coinSignal, tvDist_erasureSignal] at this
  norm_num at this

/-- **A closer signal can leak more information.** The erasure channel's two signal laws are
closer in total variation than the coin's, so a one-shot guesser values the coin more, yet the
erasure channel leaks strictly more mutual information about the state, and neither experiment is
a garbling of the other. -/
theorem closer_signal_leaks_more :
    tvDist erasureSignalZero erasureSignalOne < tvDist coinSignalZero coinSignalOne ∧
      binaryMI coinSignalZero coinSignalOne < binaryMI erasureSignalZero erasureSignalOne ∧
      ¬ IsGarbling (binaryExperiment coinSignalZero coinSignalOne)
        (binaryExperiment erasureSignalZero erasureSignalOne) ∧
      ¬ IsGarbling (binaryExperiment erasureSignalZero erasureSignalOne)
        (binaryExperiment coinSignalZero coinSignalOne) := by
  refine ⟨?_, binaryMI_coinSignal_lt_erasureSignal, not_isGarbling_coinSignal_erasureSignal,
    not_isGarbling_erasureSignal_coinSignal⟩
  rw [tvDist_coinSignal, tvDist_erasureSignal]
  norm_num

/-- The guessing values of the two experiments, in the order total variation predicts. -/
theorem guessValue_erasureSignal_lt_coinSignal :
    experimentValue (fun _ => 1 / 2) (binaryExperiment erasureSignalZero erasureSignalOne)
        guessPayoff <
      experimentValue (fun _ => 1 / 2) (binaryExperiment coinSignalZero coinSignalOne)
        guessPayoff := by
  rw [guessValue_binaryExperiment, guessValue_binaryExperiment, tvDist_coinSignal,
    tvDist_erasureSignal]
  norm_num

end MathEconLib.Decision
