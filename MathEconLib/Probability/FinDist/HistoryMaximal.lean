/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.HistoryEnergy
public import MathEconLib.Probability.FinDist.ConditionalOn

/-! Held second follow-up to Arthur's #2011: first crossing of a norm threshold.
Uses the native dependent History prefix structure, not an independence assumption.
Uncompiled candidate. -/

@[expose] public section

namespace MathEconLib.Probability.FinDist.History

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Whether the process reaches the threshold at any prefix, including time zero
and the current terminal prefix. -/
def crossed (f : ∀ n, History A n → A → E) (b : ℝ) :
    ∀ n, History A n → Prop
  | 0, h => b ≤ ‖cumulative f 0 h‖
  | n+1, h => crossed f b n h.1 ∨ b ≤ ‖cumulative f (n+1) h‖

/-- Continue until the first crossing; the decision is made using only the prefix
before the next draw. -/
noncomputable def stoppedIncrement (f : ∀ n, History A n → A → E) (b : ℝ) :
    ∀ n, History A n → A → E := by
  classical
  exact fun n h a ↦ if crossed f b n h then 0 else f n h a

/-- The stopping rule preserves conditional mean zero. -/
theorem audit2011_stoppedMean (k : Kernel A) (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) (b : ℝ) :
    ∀ n h, (k n h).expect (stoppedIncrement f b n h) = 0 := by
  classical
  intro n h
  by_cases he : crossed f b n h
  · simp [stoppedIncrement, he, expect_const]
  · simpa [stoppedIncrement, he] using hmean n h

/-- The stopped trajectory is unchanged before crossing and has norm at least b
at and after a crossing of the original process. -/
theorem audit2011_stoppedWitness (f : ∀ n, History A n → A → E) (b : ℝ)
    (T : ℕ) (h : History A T) :
    (crossed f b T h → b ≤ ‖cumulative (stoppedIncrement f b) T h‖) ∧
      (¬ crossed f b T h → cumulative (stoppedIncrement f b) T h = cumulative f T h) := by
  classical
  induction T with
  | zero => simp [crossed, cumulative]
  | succ n ih =>
    by_cases hp : crossed f b n h.1
    · constructor
      · intro _
        simpa only [cumulative, stoppedIncrement, if_pos hp, add_zero] using
          (ih h.1).1 hp
      · intro hc
        exact False.elim (hc (Or.inl hp))
    · have he : cumulative (stoppedIncrement f b) (n+1) h = cumulative f (n+1) h := by
        simp only [cumulative, stoppedIncrement, if_neg hp, (ih h.1).2 hp]
      refine ⟨fun hc ↦ ?_, fun _ ↦ he⟩
      rw [he]
      exact (show crossed f b n h.1 ∨ b ≤ ‖cumulative f (n+1) h‖ from hc).resolve_left hp

/-- Prefix stopping discards, but never increases, each expected step variance. -/
theorem audit2011_stoppedVariance_le (k : Kernel A)
    (f : ∀ n, History A n → A → E) (b : ℝ) (t : ℕ) :
    expectedVariance k (stoppedIncrement f b) t ≤ expectedVariance k f t := by
  classical
  unfold expectedVariance
  apply expect_mono
  intro h
  apply expect_mono
  intro a
  by_cases hc : crossed f b t h
  · simp [stoppedIncrement, hc, sq_nonneg]
  · simp [stoppedIncrement, hc]

/-- The energy of the first-crossing stopped process is bounded by original energy. -/
theorem audit2011_stoppedEnergy_le (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) (b : ℝ) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative (stoppedIncrement f b) T h‖ ^ 2) ≤
      (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) := by
  rw [audit2011_expect_norm_cumulative_sq_eq k _ (audit2011_stoppedMean k f hmean b),
    audit2011_expect_norm_cumulative_sq_eq k f hmean]
  exact Finset.sum_le_sum fun t _ ↦ audit2011_stoppedVariance_le k f b t

open Classical in
/-- Finite-horizon maximal inequality, in its division-free form. This is an
all-prefix crossing event, not just the terminal exceedance probability. -/
theorem audit2011_maximal_mul_le (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) {b : ℝ} (hb : 0 < b) (T : ℕ) :
    (law k T).probEvent {h | crossed f b T h} * b ^ 2 ≤
      (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) := by
  have hprob : (law k T).probEvent {h | crossed f b T h} * b ^ 2 =
      (law k T).expect (fun h ↦ if crossed f b T h then b ^ 2 else 0) := by
    rw [probEvent_eq_sum_ite, Finset.sum_mul, expect_eq_sum]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hc : crossed f b T h <;> simp [Set.mem_setOf_eq, hc, pmf_eq_coe, smul_eq_mul]
  rw [hprob]
  refine (expect_mono _ _ _ fun h ↦ ?_).trans (audit2011_stoppedEnergy_le k f hmean b T)
  by_cases hc : crossed f b T h
  · rw [if_pos hc]
    exact pow_le_pow_left₀ hb.le ((audit2011_stoppedWitness f b T h).1 hc) 2
  · simp [hc, sq_nonneg]

open Classical in
theorem audit2011_maximal_le (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, (k n h).expect (f n h) = 0) {b : ℝ} (hb : 0 < b) (T : ℕ) :
    (law k T).probEvent {h | crossed f b T h} ≤
      (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) / b ^ 2 :=
  (le_div_iff₀ (sq_pos_of_pos hb)).mpr (audit2011_maximal_mul_le k f hmean hb T)

#print axioms audit2011_stoppedMean
#print axioms audit2011_stoppedWitness
#print axioms audit2011_stoppedVariance_le
#print axioms audit2011_stoppedEnergy_le
#print axioms audit2011_maximal_mul_le
#print axioms audit2011_maximal_le
end MathEconLib.Probability.FinDist.History
