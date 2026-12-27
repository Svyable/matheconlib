/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Referral
public import MathEconLibExamples.Macroeconomics.LeontiefProductivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Referral occupation and productive input matrices

The unit workload from the referral network itself is a positive weight for a
strict contraction. It gives a finite truncation certificate for any bounded
signed per-visit cost, without a uniform bound below one on the forwarding
probabilities. The same transfer operator is the Leontief matrix of this
network, with rows indexed by starting agent. The matrix inverse prices all
per-visit charges and individual visits.

The finite live-path recurrence multiplies the next-state law by the
probability of forwarding. The occupation sum prices visits up to a fixed
number of opportunities. This module does not construct an infinite path
probability space.

## References

* Kemeny and Snell (1960), *Finite Markov Chains*, chapter 3.
* The referral network and Leontief productivity modules.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Examples.ReferralOccupation

open Probability FinDist FinDist.Referral Matrix

variable {S : Type*} [Fintype S] (P : S → FinDist S) (c : S → ℝ)

/-- A one-step live referral multiplies conditional expectations by the
forwarding probability. -/
def transfer (f : S → ℝ) (i : S) : ℝ := c i * (P i).expect f

theorem transfer_add (f g : S → ℝ) :
    transfer P c (f + g) = transfer P c f + transfer P c g := by
  funext i
  simp [transfer, expect_add, mul_add]

theorem transfer_smul (r : ℝ) (f : S → ℝ) :
    transfer P c (r • f) = r • transfer P c f := by
  funext i
  simp only [transfer, expect_smul, smul_eq_mul, Pi.smul_apply]
  ring

theorem transfer_zero : transfer P c 0 = 0 := by
  funext i
  simp [transfer, show (0 : S → ℝ) = fun _ => 0 from rfl, expect_const]

theorem transfer_one : transfer P c 1 = c := by
  funext i
  simp [transfer, show (1 : S → ℝ) = fun _ => 1 from rfl, expect_const]

variable (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)

include hc in
theorem transfer_mono : Monotone (transfer P c) :=
  fun _ _ h i => mul_le_mul_of_nonneg_left ((P i).expect_mono _ _ h) (hc i).1

/-- Unnormalized expectations over paths surviving n forwarding steps. -/
def propagate : ℕ → (S → ℝ) → S → ℝ
  | 0, f => f
  | n + 1, f => transfer P c (propagate n f)

theorem propagate_add (n : ℕ) (f g : S → ℝ) :
    propagate P c n (f + g) = propagate P c n f + propagate P c n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [propagate, ih, transfer_add, propagate, propagate]

theorem propagate_smul (n : ℕ) (r : ℝ) (f : S → ℝ) :
    propagate P c n (r • f) = r • propagate P c n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [propagate, ih, transfer_smul, propagate]

theorem propagate_zero (n : ℕ) : propagate P c n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [propagate, ih, transfer_zero]

include hc in
theorem propagate_mono (n : ℕ) : Monotone (propagate P c n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact fun _ _ h => transfer_mono P c hc (ih h)

theorem propagate_transfer (n : ℕ) (f : S → ℝ) :
    propagate P c n (transfer P c f) = propagate P c (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change transfer P c (propagate P c n (transfer P c f)) =
      transfer P c (propagate P c (n + 1) f)
    rw [ih]

include hc in
/-- The unit workload is at least one even for state-dependent forwarding
probabilities that can equal one. -/
theorem unit_ge_one (hn : NoTrap P c) {v : S → ℝ}
    (hv : ∀ i, v i = 1 + transfer P c v i) : (1 : S → ℝ) ≤ v := by
  have h0 : (0 : S → ℝ) ≤ v := by
    apply compare_cost P c hc hn
    intro i
    have he := hv i
    unfold transfer at he
    simp only [Pi.zero_apply, show (0 : S → ℝ) = fun _ => 0 from rfl, expect_const,
      mul_zero, sub_zero]
    linarith
  have hT := transfer_mono P c hc h0
  rw [transfer_zero] at hT
  intro i
  change 1 ≤ v i
  rw [hv i]
  exact le_add_of_nonneg_right (hT i)

include hc in
/-- A finite nonempty network has an attained maximum workload M and a
common rate 1 - 1/M controlling the positive transfer operator. -/
theorem exists_workload_rate [Nonempty S] (hn : NoTrap P c) :
    ∃ (v : S → ℝ) (m : ℝ) (q : ℝ), (∀ i, v i = 1 + transfer P c v i) ∧
      (∀ i, 1 ≤ v i ∧ v i ≤ m) ∧ (∃ i, v i = m) ∧
      q = 1 - 1 / m ∧ 0 ≤ q ∧ q < 1 ∧ transfer P c v ≤ q • v := by
  obtain ⟨v, hv⟩ := (noTrap_iff_unit P c hc).mp hn
  have hunit : ∀ i, v i = 1 + transfer P c v i := hv
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have h1 := unit_ge_one P c hc hn hunit
  have hm : 1 ≤ v i := h1 i
  have hmpos : 0 < v i := by linarith
  have hdiv : 1 / v i ≤ 1 := (div_le_one hmpos).mpr hm
  refine ⟨v, v i, 1 - 1 / v i, hunit, fun j => ⟨h1 j, hi j (Finset.mem_univ _)⟩,
    ⟨i, rfl⟩, rfl, by linarith, by linarith [div_pos zero_lt_one hmpos], ?_⟩
  intro j
  have hj : v j / v i ≤ 1 := (div_le_one hmpos).mpr (hi j (Finset.mem_univ _))
  have he := hunit j
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : (1 / v i) * v j = v j / v i := by ring
  rw [sub_mul, one_mul, hmul]
  linarith

include hc in
/-- The weighted contraction iterates exactly without subtracting
infinities or inserting a uniform bound on individual forwarding rates. -/
theorem propagate_weight_le {v : S → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : transfer P c v ≤ q • v) (n : ℕ) :
    propagate P c n v ≤ q ^ n • v := by
  induction n with
  | zero => simp [propagate]
  | succ n ih =>
    rw [propagate]
    apply le_trans (transfer_mono P c hc ih)
    rw [transfer_smul, pow_succ, mul_smul]
    exact fun i => mul_le_mul_of_nonneg_left (h i) (pow_nonneg hq n)

include hc in
/-- Every signed cost solution is bounded by B times the unit workload
when each local charge has absolute value at most B. -/
theorem solution_abs_le (hn : NoTrap P c) {v u k : S → ℝ} (B : ℝ)
    (hv : ∀ i, v i = 1 + transfer P c v i)
    (hu : ∀ i, u i = k i + transfer P c u i) (hk : ∀ i, |k i| ≤ B) :
    ∀ i, |u i| ≤ B * v i := by
  have hl : (-B) • v ≤ u := by
    apply compare_cost P c hc hn
    intro i
    have ht := congrFun (transfer_smul P c (-B) v) i
    have hi := (abs_le.mp (hk i)).1
    change ((-B) • v) i - transfer P c ((-B) • v) i ≤ u i - transfer P c u i
    rw [ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    have he : v i - transfer P c v i = 1 := by linarith [hv i]
    rw [he, mul_one]
    linarith [hu i]
  have hr : u ≤ B • v := by
    apply compare_cost P c hc hn
    intro i
    have ht := congrFun (transfer_smul P c B v) i
    have hi := (abs_le.mp (hk i)).2
    change u i - transfer P c u i ≤ (B • v) i - transfer P c (B • v) i
    rw [ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    have he : v i - transfer P c v i = 1 := by linarith [hv i]
    rw [he, mul_one]
    linarith [hu i]
  intro i
  exact abs_le.mpr ⟨by simpa only [Pi.smul_apply, smul_eq_mul, neg_mul] using hl i, hr i⟩

/-- The finite occupation sum prices visits at steps 0 through n-1. -/
def occupation (k : S → ℝ) (n : ℕ) : S → ℝ :=
  ∑ j ∈ Finset.range n, propagate P c j k

/-- Finite unrolling retains the precise residual continuation charge. -/
theorem solution_unroll {u k : S → ℝ}
    (hu : ∀ i, u i = k i + transfer P c u i) (n : ℕ) :
    u = occupation P c k n + propagate P c n u := by
  induction n with
  | zero => simp [occupation, propagate]
  | succ n ih =>
    have he : u = k + transfer P c u := funext hu
    have hn := congrArg (propagate P c n) he
    rw [propagate_add, propagate_transfer] at hn
    rw [occupation, Finset.sum_range_succ, add_assoc, ← hn]
    exact ih

include hc in
/-- A finite truncation error has a geometric bound from the unit workload
rate, uniformly over all signed local charges with the stated bound. -/
theorem residual_abs_le (hn : NoTrap P c) {v u k : S → ℝ} {B q : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hv : ∀ i, v i = 1 + transfer P c v i)
    (hw : transfer P c v ≤ q • v)
    (hu : ∀ i, u i = k i + transfer P c u i) (hk : ∀ i, |k i| ≤ B)
    (n : ℕ) (i : S) :
    |u i - occupation P c k n i| ≤ B * q ^ n * v i := by
  have ha := solution_abs_le P c hc hn B hv hu hk
  have hl : (-B) • v ≤ u := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, neg_mul] using (abs_le.mp (ha j)).1
  have hr : u ≤ B • v := fun j => (abs_le.mp (ha j)).2
  have h₁ := propagate_mono P c hc n hl
  have h₂ := propagate_mono P c hc n hr
  rw [propagate_smul] at h₁ h₂
  have hw' := propagate_weight_le P c hc hq hw n i
  have he := congrFun (solution_unroll P c hu n) i
  change u i = occupation P c k n i + propagate P c n u i at he
  rw [show u i - occupation P c k n i = propagate P c n u i by linarith]
  apply abs_le.mpr
  simp only [Pi.smul_apply, smul_eq_mul] at hw' ⊢
  constructor
  · calc
      -(B * q ^ n * v i) = (-B) * (q ^ n * v i) := by ring
      _ ≤ (-B) * propagate P c n v i :=
        mul_le_mul_of_nonpos_left hw' (neg_nonpos.mpr hB)
      _ ≤ propagate P c n u i := h₁ i
  · calc
      propagate P c n u i ≤ B * propagate P c n v i := h₂ i
      _ ≤ B * (q ^ n * v i) := mul_le_mul_of_nonneg_left hw' hB
      _ = B * q ^ n * v i := by ring

include hc in
/-- When the common workload rate is strictly below one, the finite
occupation totals converge to the exact signed cost table. -/
theorem occupation_tendsto (hn : NoTrap P c) {v u k : S → ℝ} {B q : ℝ}
    (hB : 0 ≤ B) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hv : ∀ i, v i = 1 + transfer P c v i) (hw : transfer P c v ≤ q • v)
    (hu : ∀ i, u i = k i + transfer P c u i) (hk : ∀ i, |k i| ≤ B)
    (i : S) :
    Filter.Tendsto (fun n => occupation P c k n i) Filter.atTop (nhds (u i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul B |>.mul_const (v i)
  simp only [mul_zero, zero_mul] at hpow
  apply squeeze_zero (fun n => dist_nonneg) _ hpow
  intro n
  rw [Real.dist_eq, abs_sub_comm]
  exact residual_abs_le P c hc hn hB hq₀ hv hw hu hk n i

include hc in
/-- A live mass is in [0,1] at any finite horizon. -/
theorem survival_bounds (n : ℕ) (i : S) :
    0 ≤ propagate P c n 1 i ∧ propagate P c n 1 i ≤ 1 := by
  have h0 := propagate_mono P c hc n (show (0 : S → ℝ) ≤ 1 from fun _ => zero_le_one)
  rw [propagate_zero] at h0
  refine ⟨h0 i, ?_⟩
  have h : ∀ m, propagate P c m 1 ≤ (1 : S → ℝ) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have ht := transfer_mono P c hc ih
      rw [transfer_one] at ht
      exact fun j => (ht j).trans (hc j).2
  exact h n i

include hc in
/-- Surviving path mass decays at the same weighted rate. -/
theorem survival_le {v : S → ℝ} {q : ℝ} (hn : NoTrap P c)
    (hq : 0 ≤ q) (hv : ∀ i, v i = 1 + transfer P c v i)
    (hw : transfer P c v ≤ q • v) (n : ℕ) (i : S) :
    propagate P c n 1 i ≤ q ^ n * v i :=
  ((propagate_mono P c hc n (unit_ge_one P c hc hn hv)) i).trans
    (propagate_weight_le P c hc hq hw n i)

/-- The referral matrix acts on per-visit charges in exactly the same way
as the native finite expectation transfer. -/
def referralMatrix : Matrix S S ℝ := fun i j => c i * (P i).pmf j

theorem matrix_mulVec (f : S → ℝ) :
    referralMatrix P c *ᵥ f = transfer P c f := by
  funext i
  simp only [Matrix.mulVec, dotProduct, referralMatrix, transfer, expect_eq_sum, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

include hc in
theorem matrix_nonnegative (i j : S) : 0 ≤ referralMatrix P c i j :=
  mul_nonneg (hc i).1 ((P i).nonneg j)

include hc in
/-- The combinatorial no-trap condition is exactly Leontief productivity. -/
theorem noTrap_iff_productive :
    NoTrap P c ↔ MathEconLibExamples.Leontief.Productive (referralMatrix P c) := by
  constructor
  · intro hn
    obtain ⟨v, hv⟩ := (noTrap_iff_unit P c hc).mp hn
    have hunit : ∀ i, v i = 1 + transfer P c v i := hv
    have h1 := unit_ge_one P c hc hn hunit
    refine ⟨v, fun i => zero_lt_one.trans_le (h1 i), ?_⟩
    rw [matrix_mulVec]
    exact fun i => by linarith [hunit i]
  · intro hp
    obtain ⟨v, _, hv⟩ := (MathEconLibExamples.Leontief.demand_iff
      (matrix_nonnegative P c hc)).mp hp 1 (fun _ => zero_le_one)
    apply (noTrap_iff_unit P c hc).mpr
    refine ⟨v, fun i => ?_⟩
    rw [matrix_mulVec] at hv
    have hi := congrFun hv i
    change v i = transfer P c v i + 1 at hi
    exact hi.trans (add_comm _ _)

variable [DecidableEq S]

include hc in
/-- One inverse prices the unique signed continuation table for every
vector of per-visit charges. -/
theorem solution_iff_inverse (hn : NoTrap P c) (u k : S → ℝ) :
    (∀ i, u i = k i + transfer P c u i) ↔
      u = (1 - referralMatrix P c)⁻¹ *ᵥ k := by
  have hp := (noTrap_iff_productive P c hc).mp hn
  rw [← MathEconLibExamples.Leontief.output_iff (matrix_nonnegative P c hc) hp u k,
    matrix_mulVec]
  constructor
  · intro h
    funext i
    exact (h i).trans (add_comm _ _)
  · intro h i
    exact (congrFun h i).trans (add_comm _ _)

include hc in
/-- An inverse entry prices a single unit charge at the named agent. -/
theorem occupation_entry (hn : NoTrap P c) (j : S) :
    ∀ i, (1 - referralMatrix P c)⁻¹ i j =
      (Pi.single j 1 : S → ℝ) i +
        transfer P c (fun r => (1 - referralMatrix P c)⁻¹ r j) i := by
  have h := (solution_iff_inverse P c hc hn
    ((1 - referralMatrix P c)⁻¹ *ᵥ Pi.single j 1) (Pi.single j 1)).mpr rfl
  rw [Matrix.mulVec_single_one] at h
  have he : ((1 - referralMatrix P c)⁻¹).col j =
      fun r => (1 - referralMatrix P c)⁻¹ r j := by
    funext r
    simp only [Matrix.col, Matrix.transpose_apply]
  rwa [he] at h

end MathEconLib.Examples.ReferralOccupation
