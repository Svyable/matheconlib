/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.OptimalStopping
public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reservation fees for stationary stopping

A fee is paid once, upon stopping, at the same price in every state and at every
date. Negative fees are subsidies. Waiting preserves the option to stop later at
that price. The exit payoff, waiting flow and transition rows are held fixed.

* `reservationFee` is the unique price that makes the two actions tie at a state.
  The continuation is reoptimized at each price. No order on states is needed.
* `isOptimal_withFee_iff` tests a whole stationary rule against this single table.
  The rule may resolve ties either way, independently in each state.
* `reservationFee_error` certifies a trial price from its indifference residual.
* `reservationFee_eq_of_feeModel` reduces pricing to one auxiliary Bellman solve.
  `reservationFee_error_of_residual` also works with an approximate table.

The proof uses two contractions. A change in the one-time fee can move optimal
values by at most the fee change. Discounting once makes the implied fee a
strict contraction of the quoted fee, including at discount zero.

See the [stationary stopping design](https://github.com/matheconlib/matheconlib/issues/474).
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.OptimalStopping

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0) (hβ : β < 1)

/-- Deduct the common fee only when stopping. -/
def withFee (p : ℝ) : Model S := { M with exit := fun i ↦ M.exit i - p }

/-- A one-sided bound for both changes at once. The waiting flow is measured
in per-period units and the exit payoff in capitalized units. -/
theorem value_sub_le_of_payoffs (N : Model S) {d : ℝ} (rows : M.row = N.row)
    (exit : ∀ i, M.exit i - N.exit i ≤ d)
    (flow : ∀ i, M.flow i - N.flow i ≤ (1 - (β : ℝ)) * d) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤ d := by
  let v := valueFunction M β hβ
  let w := valueFunction N β hβ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j - w j)
    ⟨s, Finset.mem_univ _⟩
  refine (hi s (Finset.mem_univ _)).trans ?_
  have hm : max (M.exit i) (waitValue M β v i) = v i := congrFun (fixed M β hβ) i
  have hn : max (N.exit i) (waitValue N β w i) = w i := congrFun (fixed N β hβ) i
  rcases le_total (waitValue M β v i) (M.exit i) with he | he
  · rw [max_eq_left he] at hm
    linarith only [hm, (le_max_left _ _).trans hn.le, exit i]
  rw [max_eq_right he] at hm
  have hw := (le_max_right _ _).trans hn.le
  have ht := (N.row i).expect_mono (fun j ↦ v j - w j) (fun _ ↦ v i - w i)
    (fun j ↦ hi j (Finset.mem_univ _))
  rw [FinDist.expect_sub, FinDist.expect_const] at ht
  unfold waitValue at hm hw
  rw [rows] at hm
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (show (β : ℝ) < 1 from hβ))
  linarith only [hm, hw, flow i, mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/-- A one-time charge has no geometric amplification, even if it changes the rule. -/
theorem value_withFee_lipschitz (p q : ℝ) (s : S) :
    |valueFunction (withFee M p) β hβ s - valueFunction (withFee M q) β hβ s| ≤
      |p - q| := by
  have h := mul_nonneg (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le)) (abs_nonneg (p - q))
  rw [abs_sub_le_iff]
  constructor
  · exact value_sub_le_of_payoffs (withFee M p) β hβ (withFee M q)
      (d := |p - q|) rfl (by
        intro i
        simp only [withFee]
        linarith only [neg_le_abs (p - q)]) (by intro i; simpa [withFee] using h) s
  · exact value_sub_le_of_payoffs (withFee M q) β hβ (withFee M p)
      (d := |p - q|) rfl (by
        intro i
        simp only [withFee]
        linarith only [le_abs_self (p - q)]) (by intro i; simpa [withFee] using h) s

/-- Fee implied by waiting at the proposed price. -/
def impliedFee (s : S) (p : ℝ) :=
  M.exit s - waitValue M β (valueFunction (withFee M p) β hβ) s

/-- Repricing with optimal continuation is a contraction. -/
theorem impliedFee_contracts (s : S) : ContractingWith β (impliedFee M β hβ s) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  simp only [impliedFee, waitValue, Real.dist_eq, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  rw [abs_sub_comm]
  exact (M.row s).abs_expect_sub_le_of_forall _ _ (value_withFee_lipschitz M β hβ p q)

/-- The highest common fee at which stopping now is optimal at this state. -/
def reservationFee (s : S) : ℝ :=
  ContractingWith.fixedPoint _ (impliedFee_contracts M β hβ s)

/-- Verify a cutoff without computing the price fixed point. Supply a Bellman
table for the proposed price and check indifference only at the target state. -/
theorem reservationFee_eq_of_fixed (p : ℝ) (v : S → ℝ) (s : S)
    (hv : bellman (withFee M p) β v = v) (ht : M.exit s - p = waitValue M β v s) :
    reservationFee M β hβ s = p := by
  have he : v = valueFunction (withFee M p) β hβ :=
    (contracts _ β hβ).fixedPoint_unique hv
  symm
  apply (impliedFee_contracts M β hβ s).fixedPoint_unique
  change M.exit s - waitValue M β (valueFunction (withFee M p) β hβ) s = p
  rw [← he]
  linarith only [ht]

/-- A trial price and its reoptimized waiting value bound the price error. -/
theorem reservationFee_error (p : ℝ) (s : S) :
    |p - reservationFee M β hβ s| ≤
      |M.exit s - p - waitValue M β (valueFunction (withFee M p) β hβ) s| /
        (1 - (β : ℝ)) := by
  have h := (impliedFee_contracts M β hβ s).dist_fixedPoint_le p
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm p (impliedFee M β hβ s p), impliedFee,
    sub_right_comm (M.exit s)] at h
  exact h

private theorem fee_order (p : ℝ) (s : S) :
    let w := waitValue M β (valueFunction (withFee M p) β hβ) s
    (w ≤ M.exit s - p ↔ p ≤ reservationFee M β hβ s) ∧
    (M.exit s - p ≤ w ↔ reservationFee M β hβ s ≤ p) := by
  let f := impliedFee M β hβ s
  let r := reservationFee M β hβ s
  have hr : f r = r := (impliedFee_contracts M β hβ s).fixedPoint_isFixedPt
  have mono : StrictMono (fun x ↦ x - f x) := by
    intro a b hab
    have h : dist (f b) (f a) ≤ (β : ℝ) * dist b a :=
      (impliedFee_contracts M β hβ s).2.dist_le_mul b a
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)] at h
    have ht := h.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr hab) (show (β : ℝ) < 1 from hβ))
    dsimp only
    linarith only [(le_abs_self _).trans_lt ht]
  have left : p - f p ≤ r - f r ↔ p ≤ r := mono.le_iff_le
  have right : r - f r ≤ p - f p ↔ r ≤ p := mono.le_iff_le
  rw [hr, sub_self, sub_nonpos] at left
  rw [hr, sub_self, sub_nonneg] at right
  dsimp only [f, impliedFee] at left right
  exact ⟨(le_sub_comm).trans left, (sub_le_comm).trans right⟩

/-- The target state is indifferent at exactly one common price. -/
theorem tie_withFee_iff (p : ℝ) (s : S) :
    M.exit s - p = waitValue M β (valueFunction (withFee M p) β hβ) s ↔
      p = reservationFee M β hβ s := by
  obtain ⟨h, k⟩ := fee_order M β hβ p s
  rw [le_antisymm_iff, k, h, and_comm, ← le_antisymm_iff]

/-- The tie-accepting rule stops exactly up to and including the reservation fee. -/
theorem stopOnTies_withFee_iff (p : ℝ) (s : S) :
    stopOnTies (withFee M p) β (valueFunction (withFee M p) β hβ) s = true ↔
      p ≤ reservationFee M β hβ s := by
  rw [stopOnTies, decide_eq_true_eq]
  exact (fee_order M β hβ p s).1

/-- A stationary rule is optimal from all starts exactly when it stops below
the cutoff and waits above it. Either choice is allowed at equality. -/
theorem isOptimal_withFee_iff (p : ℝ) (π : S → Bool) :
    IsOptimal (withFee M p) β hβ π ↔
      ∀ s, if π s then p ≤ reservationFee M β hβ s else reservationFee M β hβ s ≤ p := by
  rw [isOptimal_iff_isGreedy, IsGreedy, funext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [policyStep, bellman]
  cases π s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_comm, max_eq_right_iff]
    exact (fee_order M β hβ p s).2
  · simp only [↓reduceIte]
    rw [eq_comm, max_eq_left_iff]
    exact (fee_order M β hβ p s).1

/-- Auxiliary decision problem for the fee at state s. False continues as usual.
True takes the difference in exit payments and then waits from s. This is a
computational device, not an additional action in the original model. -/
def feeModel (s : S) : StochasticBellman.Model S Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward i a := if a then M.exit i - M.exit s + M.flow s else M.flow i
  row i a := M.row (if a then s else i)

/-- Substitute the indifference price into every exit payoff. -/
theorem bellman_feeModel (s : S) (v : S → ℝ) :
    StochasticBellman.bellman (feeModel M s) β v =
      bellman (withFee M (M.exit s - waitValue M β v s)) β v := by
  funext i
  have h : StochasticBellman.score (feeModel M s) β v i true =
      M.exit i - (M.exit s - waitValue M β v s) := by
    simp only [StochasticBellman.score, feeModel, waitValue, ↓reduceIte]
    ring
  change _ = max (M.exit i - (M.exit s - waitValue M β v s)) (waitValue M β v i)
  rw [← h]
  have lower (a : Bool) :=
    StochasticBellman.score_le_bellman (feeModel M s) β v i (a := a) (Finset.mem_univ _)
  refine le_antisymm ?_ (max_le (lower true) (lower false))
  obtain ⟨a, _, ha⟩ := StochasticBellman.attained (feeModel M s) β v i
  rw [ha]
  cases a
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- One ordinary stochastic Bellman solve per target state suffices. -/
theorem reservationFee_eq_of_feeModel (s : S) :
    reservationFee M β hβ s =
      M.exit s - waitValue M β (StochasticBellman.valueFunction (feeModel M s) β hβ) s := by
  apply reservationFee_eq_of_fixed M β hβ _
    (StochasticBellman.valueFunction (feeModel M s) β hβ)
  · rw [← bellman_feeModel, StochasticBellman.fixed]
  · exact sub_sub_cancel _ _

/-- A computable price certificate. Only one Bellman update of the trial
table is needed. The residual is measured in the sup norm. -/
theorem reservationFee_error_of_residual (s : S) (v : S → ℝ) :
    |M.exit s - waitValue M β v s - reservationFee M β hβ s| ≤
      (β : ℝ) * (‖v - StochasticBellman.bellman (feeModel M s) β v‖ / (1 - (β : ℝ))) := by
  let w := StochasticBellman.valueFunction (feeModel M s) β hβ
  have h := (StochasticBellman.contracts (feeModel M s) β hβ).dist_fixedPoint_le v
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [reservationFee_eq_of_feeModel, sub_sub_sub_cancel_left, abs_sub_comm]
  simp only [waitValue, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  apply (M.row s).abs_expect_sub_le_of_forall v w
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (v - w) i).trans h

end MathEconLib.DynamicProgramming.OptimalStopping
