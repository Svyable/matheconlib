/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.ChannelInformation
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact Shannon loss under deterministic garbling

A deterministic pooling of finite reports is the native FinDist pushforward.
The Jensen loss in each coarse report and each supported state is nonnegative.
Equality holds precisely when every positive-mass fine report and its coarse
report induce the same posterior. Unused reports and impossible states do not
impose constraints. This is the finite log-sum (strict Jensen) equality
criterion, not an equality criterion for arbitrary decision-specific value.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Decision.Channel
open Probability
open scoped BigOperators

/-- Perspective of the scalar Shannon function, with the zero-denominator convention. -/
def perspectiveTerm (x y : ℝ) : ℝ :=
  y * (x / y * Real.log (x / y))

private theorem term_expand {x y : ℝ} (h : y = 0 → x = 0) :
    perspectiveTerm x y = x * Real.log x - x * Real.log y := by
  by_cases hy : y = 0
  · simp [perspectiveTerm, hy, h hy]
  by_cases hx : x = 0
  · simp [perspectiveTerm, hx]
  rw [perspectiveTerm, Real.log_div hx hy, ← mul_assoc, mul_div_cancel₀ x hy]
  ring

private theorem ratio_sum {I : Type*} (t : Finset I) (x y : I → ℝ)
    (hx : ∀ i ∈ t, 0 ≤ x i) (hy : ∀ i ∈ t, 0 ≤ y i)
    (hdom : ∀ i ∈ t, y i = 0 → x i = 0) :
    0 ≤ (∑ i ∈ t, perspectiveTerm (x i) (y i)) -
      perspectiveTerm (∑ i ∈ t, x i) (∑ i ∈ t, y i) ∧
    ((∑ i ∈ t, perspectiveTerm (x i) (y i)) -
      perspectiveTerm (∑ i ∈ t, x i) (∑ i ∈ t, y i) = 0 ↔
      ∀ i ∈ t, 0 < y i → x i / y i = (∑ j ∈ t, x j) / (∑ j ∈ t, y j)) := by
  let Y := ∑ i ∈ t, y i
  let X := ∑ i ∈ t, x i
  change 0 ≤ (∑ i ∈ t, perspectiveTerm (x i) (y i)) - perspectiveTerm X Y ∧
    ((∑ i ∈ t, perspectiveTerm (x i) (y i)) - perspectiveTerm X Y = 0 ↔
      ∀ i ∈ t, 0 < y i → x i / y i = X / Y)
  have hY : 0 ≤ Y := Finset.sum_nonneg hy
  rcases hY.eq_or_lt with hz | hp
  · have hyz : ∀ i ∈ t, y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hy).mp hz.symm
    have hxz : ∀ i ∈ t, x i = 0 := fun i hi ↦ hdom i hi (hyz i hi)
    have hX : X = 0 := Finset.sum_eq_zero hxz
    have hsum : (∑ i ∈ t, perspectiveTerm (x i) (y i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [perspectiveTerm, hyz i hi]
    rw [hsum, hX, ← hz]
    have hzero : perspectiveTerm 0 0 = 0 := by simp [perspectiveTerm]
    rw [hzero, sub_zero]
    refine ⟨le_rfl, ⟨fun _ i hi hpos ↦ ?_, fun _ ↦ rfl⟩⟩
    exact (hpos.ne' (hyz i hi)).elim
  have hw : ∀ i ∈ t, 0 ≤ y i / Y := fun i hi ↦ div_nonneg (hy i hi) hp.le
  have hw1 : (∑ i ∈ t, y i / Y) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hp.ne'
  have hm : ∀ i ∈ t, x i / y i ∈ Set.Ici (0 : ℝ) :=
    fun i hi ↦ div_nonneg (hx i hi) (hy i hi)
  have hmean : (∑ i ∈ t, (y i / Y) * (x i / y i)) = X / Y := by
    rw [show X = ∑ i ∈ t, x i from rfl, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : y i = 0
    · simp [h, hdom i hi h]
    field_simp
  have hscale : (∑ i ∈ t, perspectiveTerm (x i) (y i)) =
      Y * ∑ i ∈ t, (y i / Y) * (x i / y i * Real.log (x i / y i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [perspectiveTerm, ← mul_assoc Y, mul_div_cancel₀ _ hp.ne']
  have hj := Real.convexOn_mul_log.map_sum_le hw hw1 hm
  simp only [smul_eq_mul, hmean] at hj
  have heq := Real.strictConvexOn_mul_log.map_sum_eq_iff' hw hw1 hm
  simp only [smul_eq_mul, hmean] at heq
  rw [hscale, perspectiveTerm]
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hj hp.le)
  rw [sub_eq_zero]
  constructor
  · intro he i hi hpos
    have he' := mul_left_cancel₀ hp.ne' he
    exact heq.mp he'.symm i hi (div_ne_zero hpos.ne' hp.ne')
  · intro h
    have he' := heq.mpr fun i hi hne ↦ h i hi
      ((hy i hi).lt_of_ne fun hz ↦ hne (by simp [← hz]))
    rw [← he']

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [DecidableEq B]

private theorem marginal_nonnegative (π : FinDist S) (K : S → FinDist A) (a : A) :
    0 ≤ marginal π K a :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (π.nonneg s) ((K s).nonneg a)

private theorem null_fine {π : FinDist S} {s : S} (hs : 0 < π.pmf s)
    (K : S → FinDist A) (a : A) (h : marginal π K a = 0) : (K s).pmf a = 0 := by
  have hle : π.pmf s * (K s).pmf a ≤ marginal π K a :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (π.nonneg i) ((K i).nonneg a))
      (Finset.mem_univ s)
  exact le_antisymm (nonpos_of_mul_nonpos_right (hle.trans h.le) hs) ((K s).nonneg a)

/-- Deterministic garbling is the native finite-distribution pushforward. -/
def pool (K : S → FinDist A) (f : A → B) (s : S) : FinDist B := (K s).map f

theorem marginal_pool (π : FinDist S) (K : S → FinDist A) (f : A → B) (b : B) :
    marginal π (pool K f) b = ∑ a with f a = b, marginal π K a := by
  unfold marginal pool
  simp only [FinDist.pmf_eq_coe, FinDist.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The coarse report of any positive-marginal fine report has positive mass,
so both posterior denominators are genuine probability masses. -/
theorem marginal_pool_pos (π : FinDist S) (K : S → FinDist A) (f : A → B)
    (a : A) (ha : 0 < marginal π K a) :
    0 < marginal π (pool K f) (f a) := by
  rw [marginal_pool]
  exact ha.trans_le (Finset.single_le_sum
    (fun i _ ↦ marginal_nonnegative π K i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩))

private theorem information_perspective (π : FinDist S) (K : S → FinDist A) :
    information π K = ∑ s, π.pmf s *
      ∑ a, perspectiveTerm ((K s).pmf a) (marginal π K a) := by
  unfold information
  calc
    _ = ∑ a, ∑ s, π.pmf s * (((K s).pmf a * Real.log ((K s).pmf a)) -
        ((K s).pmf a * Real.log (marginal π K a))) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, marginal]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rcases (π.nonneg s).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      rw [term_expand (null_fine h K a)]

/-- Each coarse cell's contribution to information loss conditional on a state. -/
def poolingLoss (π : FinDist S) (K : S → FinDist A) (f : A → B) (s : S) (b : B) : ℝ :=
  (∑ a with f a = b, perspectiveTerm ((K s).pmf a) (marginal π K a)) -
    perspectiveTerm ((pool K f s).pmf b) (marginal π (pool K f) b)

/-- Nonnegative loss on supported states, zero exactly at identical fine and coarse
likelihood ratios in every positive-marginal fine report of this fiber. -/
theorem poolingLoss_spec (π : FinDist S) (K : S → FinDist A) (f : A → B)
    (s : S) (hs : 0 < π.pmf s) (b : B) :
    0 ≤ poolingLoss π K f s b ∧
    (poolingLoss π K f s b = 0 ↔ ∀ a, f a = b → 0 < marginal π K a →
      (K s).pmf a / marginal π K a =
        (pool K f s).pmf b / marginal π (pool K f) b) := by
  have hrow : (pool K f s).pmf b = ∑ a with f a = b, (K s).pmf a := by
    simp [pool, FinDist.map_apply]
  unfold poolingLoss
  rw [marginal_pool, hrow]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    (ratio_sum (Finset.univ.filter fun a ↦ f a = b) (K s).pmf (marginal π K)
      (fun a _ ↦ (K s).nonneg a) (fun a _ ↦ marginal_nonnegative π K a)
      (fun a _ ↦ null_fine hs K a))

/-- Exact Shannon loss is the prior-weighted sum of the cell losses. -/
theorem information_sub_pool (π : FinDist S) (K : S → FinDist A) (f : A → B) :
    information π K - information π (pool K f) = ∑ s, π.pmf s *
      ∑ b, poolingLoss π K f s b := by
  rw [information_perspective, information_perspective]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold poolingLoss
  rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_fiberwise Finset.univ f]

/-- Deterministic postprocessing cannot increase Shannon mutual information. -/
theorem information_pool_le (π : FinDist S) (K : S → FinDist A) (f : A → B) :
    information π (pool K f) ≤ information π K := by
  apply sub_nonneg.mp
  rw [information_sub_pool]
  apply Finset.sum_nonneg
  intro s _
  rcases (π.nonneg s).eq_or_lt with hs | hs
  · rw [← hs, zero_mul]
  exact mul_nonneg hs.le (Finset.sum_nonneg fun b _ ↦ (poolingLoss_spec π K f s hs b).1)

/-- Equality is lossless pooling: every supported fine report and its coarse report
have identical state likelihood ratios on the support of the prior. -/
theorem information_pool_eq_iff (π : FinDist S) (K : S → FinDist A) (f : A → B) :
    information π K = information π (pool K f) ↔
      ∀ s, 0 < π.pmf s → ∀ a, 0 < marginal π K a →
        (K s).pmf a / marginal π K a =
          (pool K f s).pmf (f a) / marginal π (pool K f) (f a) := by
  rw [← sub_eq_zero, information_sub_pool]
  have hnonneg : ∀ s ∈ Finset.univ, 0 ≤ π.pmf s * ∑ b, poolingLoss π K f s b := by
    intro s _
    rcases (π.nonneg s).eq_or_lt with hs | hs
    · rw [← hs, zero_mul]
    exact mul_nonneg hs.le (Finset.sum_nonneg fun b _ ↦ (poolingLoss_spec π K f s hs b).1)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h s hs a ha
    have he := (mul_eq_zero.mp (h s (Finset.mem_univ s))).resolve_left hs.ne'
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ (poolingLoss_spec π K f s hs b).1)).mp he (f a) (Finset.mem_univ _)
    exact (poolingLoss_spec π K f s hs _).2.mp hz a rfl ha
  · intro h s _
    rcases (π.nonneg s).eq_or_lt with hs | hs
    · rw [← hs, zero_mul]
    have he : (∑ b, poolingLoss π K f s b) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      apply (poolingLoss_spec π K f s hs b).2.mpr
      intro a ha hm
      subst b
      exact h s hs a hm
    rw [he, mul_zero]

/-- Positive loss is equivalent to a single supported state/report witness with
different likelihood ratios (hence different posterior probabilities). -/
theorem information_pool_lt_iff (π : FinDist S) (K : S → FinDist A) (f : A → B) :
    information π (pool K f) < information π K ↔
      ∃ s, 0 < π.pmf s ∧ ∃ a, 0 < marginal π K a ∧
        (K s).pmf a / marginal π K a ≠
          (pool K f s).pmf (f a) / marginal π (pool K f) (f a) := by
  rw [(information_pool_le π K f).lt_iff_ne]
  rw [ne_comm, ne_eq, information_pool_eq_iff]
  push Not
  rfl

/-- The equality condition can be expressed in actual Bayes posterior probabilities,
including every impossible state, which contributes zero on both sides. -/
theorem information_pool_eq_iff_posterior (π : FinDist S) (K : S → FinDist A) (f : A → B) :
    information π K = information π (pool K f) ↔
      ∀ a, 0 < marginal π K a → ∀ s,
        π.pmf s * (K s).pmf a / marginal π K a =
          π.pmf s * (pool K f s).pmf (f a) / marginal π (pool K f) (f a) := by
  rw [information_pool_eq_iff]
  constructor
  · intro h a ha s
    rcases (π.nonneg s).eq_or_lt with hs | hs
    · rw [← hs, zero_mul, zero_div, zero_mul, zero_div]
    rw [mul_div_assoc, mul_div_assoc]
    exact congrArg (π.pmf s * ·) (h s hs a ha)
  · intro h s hs a ha
    have h' := h a ha s
    rw [mul_div_assoc, mul_div_assoc] at h'
    exact mul_left_cancel₀ hs.ne' h'

end MathEconLib.Decision.Channel
