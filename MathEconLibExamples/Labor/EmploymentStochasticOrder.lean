/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StochasticDominance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Employment, earnings, and first-order stochastic dominance

A finite employment state records a worker's current job quality, ordered from worse to
better. A transition kernel assigns next period's employment distribution to each current
state. The kernel is *monotone* when a better current state leads to a next-period
distribution that first-order stochastically dominates the distribution from a worse state:
every upper set of job qualities is weakly more likely, equivalently every increasing
utility of the next state has weakly larger expectation.

The main comparative statics are:

* `advance_stochasticLE_of_stochasticLE`: one period of a monotone transition preserves
  first-order stochastic dominance of the initial employment distribution;
* `iterate_advance_stochasticLE_of_stochasticLE`: the same preservation at every horizon;
* `iterate_advance_pure_stochasticLE_of_le`: starting in a better job dominates starting in
  a worse job at every horizon, so expected increasing utility and expected earnings are
  weakly higher (`expect_iterate_advance_pure_le_of_le`);
* `acceptProb_mono_of_stochasticLE`: a stochastically better wage-offer distribution is
  accepted with weakly higher probability at any fixed reservation cutoff, while
  `acceptsOffer_of_le_of_monotone_reservation` says a worker in a better state, whose
  reservation wage is weakly higher, accepts a subset of the offers accepted from a worse
  state.

These are then checked on a concrete four-state ladder
`0 = unemployed < 1 = low wage < 2 = middle wage < 3 = high wage` in which each state
below the top stays put or moves one rung up with equal probability and the top state is
absorbing. An education shift that moves the initial distribution from the bottom two
rungs to the top two rungs therefore raises expected earnings at every horizon
(`expect_iterate_advance_lowEducation_le_highEducation`).

## Tags

labor economics, employment, earnings, stochastic dominance, Markov transition,
reservation wage, comparative statics
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Labor.EmploymentStochasticOrder

section General

variable {α : Type*} [Fintype α] [MeasurableSpace α] [Preorder α]
  [MeasurableSingletonClass α]

/-- A transition kernel on employment states is monotone when the next-period
distribution from a better current state first-order stochastically dominates the
distribution from a worse current state. -/
def IsMonotoneTransition (kernel : α → FinDist α) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b →
    StochasticLE (kernel a).toMeasure (kernel b).toMeasure

/-- Advance an employment distribution by one period of a transition kernel: mix the
rows of the kernel with the current distribution as weights. -/
noncomputable def advance (kernel : α → FinDist α) (p : FinDist α) : FinDist α :=
  FinDist.finMixture p kernel

/-- Expected utility after one period is the current expectation of the one-step
expected utilities. -/
theorem expect_advance (kernel : α → FinDist α) (p : FinDist α) (u : α → ℝ) :
    (advance kernel p).expect u = p.expect (fun a ↦ (kernel a).expect u) :=
  FinDist.expect_finMixture p kernel u

/-- Advancing a sure current state gives that state's transition row. -/
theorem advance_pure [DecidableEq α] (kernel : α → FinDist α) (a : α) :
    advance kernel (FinDist.pure a) = kernel a :=
  FinDist.finMixture_pure_left a kernel

/-- Under a monotone transition, one-step expected utility is increasing in the current
employment state whenever utility is increasing in the next state. -/
theorem monotone_expect_kernel {kernel : α → FinDist α}
    (hkernel : IsMonotoneTransition kernel) {u : α → ℝ} (hu : Monotone u) :
    Monotone fun a ↦ (kernel a).expect u :=
  fun _ _ hab ↦
    FinDist.stochasticLE_toMeasure_iff_expect_le.1 (hkernel hab) u hu

/-- **Dominance is preserved by a monotone transition.** If one initial employment
distribution first-order stochastically dominates another, the same holds after one
period of a monotone transition kernel. -/
theorem advance_stochasticLE_of_stochasticLE {kernel : α → FinDist α}
    (hkernel : IsMonotoneTransition kernel) {p q : FinDist α}
    (hpq : StochasticLE p.toMeasure q.toMeasure) :
    StochasticLE (advance kernel p).toMeasure (advance kernel q).toMeasure := by
  rw [FinDist.stochasticLE_toMeasure_iff_expect_le] at hpq ⊢
  intro u hu
  rw [expect_advance, expect_advance]
  exact hpq _ (monotone_expect_kernel hkernel hu)

/-- A better initial job leads to a stochastically better distribution next period. -/
theorem advance_pure_stochasticLE_of_le [DecidableEq α] {kernel : α → FinDist α}
    (hkernel : IsMonotoneTransition kernel) {a b : α} (hab : a ≤ b) :
    StochasticLE (advance kernel (FinDist.pure a)).toMeasure
      (advance kernel (FinDist.pure b)).toMeasure := by
  rw [advance_pure, advance_pure]
  exact hkernel hab

/-- **Dominance is preserved at every horizon.** Iterating a monotone transition any
number of periods preserves first-order stochastic dominance of the initial employment
distribution. -/
theorem iterate_advance_stochasticLE_of_stochasticLE {kernel : α → FinDist α}
    (hkernel : IsMonotoneTransition kernel) (n : ℕ) {p q : FinDist α}
    (hpq : StochasticLE p.toMeasure q.toMeasure) :
    StochasticLE ((advance kernel)^[n] p).toMeasure
      ((advance kernel)^[n] q).toMeasure := by
  induction n generalizing p q with
  | zero => simpa using hpq
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact advance_stochasticLE_of_stochasticLE hkernel (ih hpq)

/-- Starting in a better job dominates starting in a worse job at every horizon. -/
theorem iterate_advance_pure_stochasticLE_of_le [DecidableEq α]
    {kernel : α → FinDist α} (hkernel : IsMonotoneTransition kernel) (n : ℕ)
    {a b : α} (hab : a ≤ b) :
    StochasticLE ((advance kernel)^[n] (FinDist.pure a)).toMeasure
      ((advance kernel)^[n] (FinDist.pure b)).toMeasure :=
  iterate_advance_stochasticLE_of_stochasticLE hkernel n
    (FinDist.stochasticLE_toMeasure_pure_iff.2 hab)

/-- At every horizon, expected increasing utility is weakly higher for the worker who
starts in the better job. Taking `u` to be earnings gives the expected-earnings
comparative static. -/
theorem expect_iterate_advance_pure_le_of_le [DecidableEq α]
    {kernel : α → FinDist α} (hkernel : IsMonotoneTransition kernel) (n : ℕ)
    {a b : α} (hab : a ≤ b) {u : α → ℝ} (hu : Monotone u) :
    ((advance kernel)^[n] (FinDist.pure a)).expect u ≤
      ((advance kernel)^[n] (FinDist.pure b)).expect u :=
  FinDist.stochasticLE_toMeasure_iff_expect_le.1
    (iterate_advance_pure_stochasticLE_of_le hkernel n hab) u hu

/-- At every horizon, a stochastically better initial distribution — for instance the
initial distribution after more education — yields weakly higher expected increasing
utility. -/
theorem expect_iterate_advance_le_of_stochasticLE {kernel : α → FinDist α}
    (hkernel : IsMonotoneTransition kernel) (n : ℕ) {p q : FinDist α}
    (hpq : StochasticLE p.toMeasure q.toMeasure) {u : α → ℝ} (hu : Monotone u) :
    ((advance kernel)^[n] p).expect u ≤ ((advance kernel)^[n] q).expect u :=
  FinDist.stochasticLE_toMeasure_iff_expect_le.1
    (iterate_advance_stochasticLE_of_stochasticLE hkernel n hpq) u hu

/-! ### Reservation wages -/

/-- A worker in state `a` accepts a wage offer when it weakly exceeds the reservation
wage for that state. -/
def AcceptsOffer (reservation : α → ℝ) (a : α) (wage : ℝ) : Prop :=
  reservation a ≤ wage

/-- **Reservation-wage monotonicity.** When the reservation wage is increasing in the
current state, every offer accepted from a better state is also accepted from a worse
state: the better-placed worker is weakly more selective. -/
theorem acceptsOffer_of_le_of_monotone_reservation {reservation : α → ℝ}
    (hreservation : Monotone reservation) {a b : α} (hab : a ≤ b) {wage : ℝ}
    (haccept : AcceptsOffer reservation b wage) :
    AcceptsOffer reservation a wage :=
  (hreservation hab).trans haccept

/-- The probability that a wage-offer distribution clears a reservation cutoff: the
mass on offers at or above the cutoff. -/
noncomputable def acceptProb [DecidableLE α] (p : FinDist α) (cutoff : α) : ℝ :=
  p.probEvent (Set.Ici cutoff)

/-- A stochastically better offer distribution is accepted with weakly higher
probability at any fixed reservation cutoff, because the acceptance region is an upper
set. -/
theorem acceptProb_mono_of_stochasticLE [DecidableLE α] {p q : FinDist α}
    (hpq : StochasticLE p.toMeasure q.toMeasure) (cutoff : α) :
    acceptProb p cutoff ≤ acceptProb q cutoff :=
  FinDist.stochasticLE_toMeasure_iff_probEvent_le.1 hpq (Set.Ici cutoff)
    (IsUpperSet.Ici cutoff)

end General

/-! ### A concrete four-state employment ladder

States `0 < 1 < 2 < 3` are unemployment, a low-wage job, a middle-wage job, and a
high-wage job. Earnings equal the rung. From each rung below the top the worker stays
put or moves one rung up with equal probability; the top rung is absorbing. -/

/-- The weight `1 / 2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Earnings at each rung of the ladder. -/
def earnings (s : Fin 4) : ℝ := ((s : ℕ) : ℝ)

/-- Earnings are increasing in the employment state. -/
theorem monotone_earnings : Monotone earnings :=
  fun _ _ hab ↦ by
    unfold earnings
    exact_mod_cast hab

/-- One period of job mobility on the ladder: stay or move one rung up with equal
probability, with the high-wage state absorbing. -/
noncomputable def nextJob (s : Fin 4) : FinDist (Fin 4) :=
  if s = 0 then FinDist.mixture half (FinDist.pure 0) (FinDist.pure 1)
  else if s = 1 then FinDist.mixture half (FinDist.pure 1) (FinDist.pure 2)
  else if s = 2 then FinDist.mixture half (FinDist.pure 2) (FinDist.pure 3)
  else FinDist.pure 3

theorem nextJob_zero :
    nextJob 0 = FinDist.mixture half (FinDist.pure 0) (FinDist.pure 1) := by
  unfold nextJob
  rw [ite_eq_left rfl]

theorem nextJob_one :
    nextJob 1 = FinDist.mixture half (FinDist.pure 1) (FinDist.pure 2) := by
  unfold nextJob
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem nextJob_two :
    nextJob 2 = FinDist.mixture half (FinDist.pure 2) (FinDist.pure 3) := by
  unfold nextJob
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem nextJob_three : nextJob 3 = FinDist.pure 3 := by
  unfold nextJob
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Moving from unemployment is stochastically below moving from a low-wage job. -/
theorem nextJob_zero_stochasticLE_one :
    StochasticLE (nextJob 0).toMeasure (nextJob 1).toMeasure := by
  rw [nextJob_zero, nextJob_one]
  exact FinDist.stochasticLE_toMeasure_mixture half
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))

/-- Moving from a low-wage job is stochastically below moving from a middle-wage
job. -/
theorem nextJob_one_stochasticLE_two :
    StochasticLE (nextJob 1).toMeasure (nextJob 2).toMeasure := by
  rw [nextJob_one, nextJob_two]
  exact FinDist.stochasticLE_toMeasure_mixture half
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))

/-- Moving from a middle-wage job is stochastically below staying in the absorbing
high-wage job. -/
theorem nextJob_two_stochasticLE_three :
    StochasticLE (nextJob 2).toMeasure (nextJob 3).toMeasure := by
  rw [nextJob_two, nextJob_three]
  rw [FinDist.stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  have hhalf : ((half : unitInterval) : ℝ) = 1 / 2 := by simp [half]
  simp only [FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, hhalf]
  have h23 : u 2 ≤ u 3 := hu (by decide)
  linarith

/-- **The ladder transition is monotone:** a better current job leads to a
stochastically better distribution of next period's job. -/
theorem isMonotoneTransition_nextJob : IsMonotoneTransition nextJob := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact StochasticLE.refl _
  · exact nextJob_zero_stochasticLE_one
  · exact nextJob_zero_stochasticLE_one.trans nextJob_one_stochasticLE_two
  · exact (nextJob_zero_stochasticLE_one.trans
      nextJob_one_stochasticLE_two).trans nextJob_two_stochasticLE_three
  · exact absurd hab (by decide)
  · exact StochasticLE.refl _
  · exact nextJob_one_stochasticLE_two
  · exact nextJob_one_stochasticLE_two.trans nextJob_two_stochasticLE_three
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact StochasticLE.refl _
  · exact nextJob_two_stochasticLE_three
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact StochasticLE.refl _

/-- Expected earnings next period from unemployment are `1 / 2`. -/
theorem expect_nextJob_zero_earnings : (nextJob 0).expect earnings = 1 / 2 := by
  norm_num [nextJob_zero, half, FinDist.expect_mixture, FinDist.expect_pure, earnings]

/-- Expected earnings next period from a low-wage job are `3 / 2`. -/
theorem expect_nextJob_one_earnings : (nextJob 1).expect earnings = 3 / 2 := by
  norm_num [nextJob_one, half, FinDist.expect_mixture, FinDist.expect_pure, earnings]

/-- Expected earnings next period from a middle-wage job are `5 / 2`. -/
theorem expect_nextJob_two_earnings : (nextJob 2).expect earnings = 5 / 2 := by
  norm_num [nextJob_two, half, FinDist.expect_mixture, FinDist.expect_pure, earnings]

/-- Expected earnings next period from the absorbing high-wage job are `3`. -/
theorem expect_nextJob_three_earnings : (nextJob 3).expect earnings = 3 := by
  norm_num [nextJob_three, FinDist.expect_pure, earnings]

/-- **Better initial job, higher expected earnings at every horizon** on the ladder. -/
theorem expect_iterate_advance_nextJob_pure_earnings_le_of_le (n : ℕ)
    {a b : Fin 4} (hab : a ≤ b) :
    ((advance nextJob)^[n] (FinDist.pure a)).expect earnings ≤
      ((advance nextJob)^[n] (FinDist.pure b)).expect earnings :=
  expect_iterate_advance_pure_le_of_le isMonotoneTransition_nextJob n hab
    monotone_earnings

/-! ### An education shift -/

/-- The initial employment distribution with less education: equal mass on unemployment
and the low-wage job. -/
noncomputable def lowEducation : FinDist (Fin 4) :=
  FinDist.mixture half (FinDist.pure 0) (FinDist.pure 1)

/-- The initial employment distribution with more education: equal mass on the
middle-wage and high-wage jobs. -/
noncomputable def highEducation : FinDist (Fin 4) :=
  FinDist.mixture half (FinDist.pure 2) (FinDist.pure 3)

/-- **Education is a first-order stochastic improvement** in initial employment. -/
theorem lowEducation_stochasticLE_highEducation :
    StochasticLE lowEducation.toMeasure highEducation.toMeasure :=
  FinDist.stochasticLE_toMeasure_mixture half
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))

/-- The education improvement survives job mobility at every horizon. -/
theorem iterate_advance_lowEducation_stochasticLE_highEducation (n : ℕ) :
    StochasticLE ((advance nextJob)^[n] lowEducation).toMeasure
      ((advance nextJob)^[n] highEducation).toMeasure :=
  iterate_advance_stochasticLE_of_stochasticLE isMonotoneTransition_nextJob n
    lowEducation_stochasticLE_highEducation

/-- **More education raises expected earnings at every horizon**, and likewise the
expectation of any increasing utility of the employment state. -/
theorem expect_iterate_advance_lowEducation_le_highEducation (n : ℕ)
    {u : Fin 4 → ℝ} (hu : Monotone u) :
    ((advance nextJob)^[n] lowEducation).expect u ≤
      ((advance nextJob)^[n] highEducation).expect u :=
  expect_iterate_advance_le_of_stochasticLE isMonotoneTransition_nextJob n
    lowEducation_stochasticLE_highEducation hu

/-- At every horizon, the more-educated worker is weakly more likely to hold at least
a middle-wage job: the acceptance probability at the middle-wage reservation cutoff
is weakly higher. -/
theorem acceptProb_iterate_advance_lowEducation_le_highEducation (n : ℕ) :
    acceptProb ((advance nextJob)^[n] lowEducation) 2 ≤
      acceptProb ((advance nextJob)^[n] highEducation) 2 :=
  acceptProb_mono_of_stochasticLE
    (iterate_advance_lowEducation_stochasticLE_highEducation n) 2

end MathEconLib.Labor.EmploymentStochasticOrder
