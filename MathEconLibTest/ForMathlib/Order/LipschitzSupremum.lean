/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Data.Finset.Max
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Public signatures and an infinite, nonattaining menu for #488. -/

set_option linter.privateModule false

open MathEconLib NNReal

example {A : Type*} (M : Set A) (hM : M.Nonempty)
    (f g : A → ℝ) (hf : BddAbove (f '' M)) (hg : BddAbove (g '' M))
    (C : ℝ) (h : ∀ a ∈ M, |f a - g a| ≤ C) :
    |sSup (f '' M) - sSup (g '' M)| ≤ C :=
  abs_sSup_image_sub_le M hM f g hf hg C h

example {A X : Type*} [PseudoMetricSpace X]
    (M : Set A) (hM : M.Nonempty) (f : A → X → ℝ) (K : ℝ≥0)
    (hb : ∀ x, BddAbove ((fun a => f a x) '' M))
    (h : ∀ a ∈ M, LipschitzWith K (f a)) :
    LipschitzWith K (fun x => sSup ((fun a => f a x) '' M)) :=
  lipschitzWith_sSup_image M hM f K hb h

-- A strict upper bound on every feasible action need not be attained.
private theorem openMenu_bdd (x : ℝ) :
    BddAbove ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  refine ⟨x, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h : a < 0 := ha
  linarith

private theorem openMenu_value (x : ℝ) :
    sSup ((fun a : ℝ => x + a) '' Set.Iio 0) = x := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨x - 1, -1, by change (-1 : ℝ) < 0; linarith, by ring⟩
    · rintro _ ⟨a, ha, rfl⟩
      have h : a < 0 := ha
      linarith
  · by_contra! h
    let a := (sSup ((fun a : ℝ => x + a) '' Set.Iio 0) - x) / 2
    have ha : a ∈ Set.Iio (0 : ℝ) := by
      change a < 0
      dsimp [a]
      linarith
    have hle := le_csSup (openMenu_bdd x)
      (Set.mem_image_of_mem (fun a : ℝ => x + a) ha)
    dsimp [a] at hle
    linarith

example (x : ℝ) :
    ∀ a ∈ Set.Iio (0 : ℝ), x + a < sSup ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  intro a ha
  rw [openMenu_value]
  have h : a < 0 := ha
  linarith

-- The actual supremum theorem applies even though no action maximizes.
example :
    LipschitzWith 1 (fun x : ℝ => sSup ((fun a : ℝ => x + a) '' Set.Iio 0)) := by
  apply lipschitzWith_sSup_image (Set.Iio (0 : ℝ))
    (show (Set.Iio (0 : ℝ)).Nonempty from ⟨-1, by change (-1 : ℝ) < 0; linarith⟩)
    (fun a x : ℝ => x + a) 1 openMenu_bdd
  intro a _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show (x + a) - (y + a) = x - y by ring]

open MathEconLib.Probability

/-- Stochastic continuation specialization with the actual row-wise bound
from #472. No additional MDP carrier or hypothesis on the transition rows. -/
private theorem stochastic_sup_sub_le {S A : Type*} [Fintype S]
    (menu : Finset A) (hne : menu.Nonempty)
    (r : A → ℝ) (P : A → FinDist S) (β : ℝ≥0) (v w : S → ℝ) :
    |sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect v) '' (↑menu : Set A)) -
      sSup ((fun a ↦ r a + (β : ℝ) * (P a).expect w) '' (↑menu : Set A))| ≤
      (β : ℝ) * ‖v - w‖ := by
  apply abs_sSup_image_sub_le _
    (show (↑menu : Set A).Nonempty from hne) _ _
    ((menu.finite_toSet.image _).bddAbove) ((menu.finite_toSet.image _).bddAbove)
  intro a _
  have hrow := (P a).abs_expect_sub_le_of_forall v w (C := ‖v - w‖) (fun s ↦ by
    have h := norm_le_pi_norm (v - w) s
    change ‖v s - w s‖ ≤ ‖v - w‖ at h
    simpa only [Real.norm_eq_abs] using h)
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left hrow β.coe_nonneg

/-- The same shared comparison gives contraction for the stochastic continuation
operator on finite real state values. The operator is a test-local expression,
not a new public stochastic model. -/
example {S A : Type*} [Fintype S] (menu : S → Finset A)
    (hne : ∀ s, (menu s).Nonempty) (r : S → A → ℝ)
    (P : S → A → FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (fun (v : S → ℝ) s ↦
      sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect v) '' (↑(menu s) : Set A))) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect v) '' (↑(menu s) : Set A)) -
    sSup ((fun a ↦ r s a + (β : ℝ) * (P s a).expect w) '' (↑(menu s) : Set A))‖ ≤
    (β : ℝ) * ‖v - w‖
  rw [Real.norm_eq_abs]
  exact stochastic_sup_sub_le (menu s) (hne s) (r s) (P s) β v w

/-- The direct stop/continue client of #474 uses Mathlib's constant-max rule.
The contraction argument follows Robert Kirkby's LeanEconomics MDP.isContractionOn_T
at 0d9ef27d23dede6661b9ffeb71d653cf37a426cc, specialized to a terminal stop
branch and FinDist continuation; unlike that source, zero discount is allowed.
No public stopping model or lifetime-policy result is introduced here. -/
example {S : Type*} [Fintype S] (P : S → FinDist S) (c e : S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (fun (v : S → ℝ) s ↦
      max (e s) (c s + (β : ℝ) * (P s).expect v)) := by
  have hcont (s : S) : LipschitzWith β
      (fun (v : S → ℝ) ↦ c s + (β : ℝ) * (P s).expect v) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have hrow := (P s).abs_expect_sub_le_of_forall v w (C := ‖v - w‖) (fun t ↦ by
      have h := norm_le_pi_norm (v - w) t
      change ‖v t - w t‖ ≤ ‖v - w‖ at h
      simpa only [Real.norm_eq_abs] using h)
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg β.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hrow β.coe_nonneg
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖max (e s) (c s + (β : ℝ) * (P s).expect v) -
    max (e s) (c s + (β : ℝ) * (P s).expect w)‖ ≤ (β : ℝ) * ‖v - w‖
  simpa only [dist_eq_norm] using ((hcont s).const_max (e s)).dist_le_mul v w

/-- Sharpness: with one state, zero rewards and deterministic continuation,
the stop/continue value difference at inputs 1 and 0 attains the factor β.
Thus the uniform pointwise bound cannot be improved for all such problems. -/
example (β : ℝ≥0) :
    |max (0 : ℝ) ((β : ℝ) * (FinDist.pure ()).expect (fun _ ↦ (1 : ℝ))) -
      max 0 ((β : ℝ) * (FinDist.pure ()).expect (fun _ ↦ (0 : ℝ)))| = (β : ℝ) := by
  simp only [FinDist.expect_pure, mul_one, mul_zero, max_self, sub_zero,
    max_eq_right β.coe_nonneg, abs_of_nonneg β.coe_nonneg]

/-- At discount one, the same stopping operator fixes every nonnegative
constant. Strict discounting matters for a universal uniqueness theorem. -/
example (x : ℝ) (hx : 0 ≤ x) :
    Function.IsFixedPt
      (fun (v : Unit → ℝ) (_ : Unit) ↦ max (0 : ℝ) ((FinDist.pure ()).expect v))
      (fun _ ↦ x) := by
  change (fun _ : Unit ↦ max (0 : ℝ) ((FinDist.pure ()).expect (fun _ ↦ x))) =
    (fun _ ↦ x)
  funext s
  simp only [FinDist.expect_pure, max_eq_right hx]


/-! ## Economic client: stationary stop/continue and IID job search (#474)

The following test-local results isolate the economic choice layer from the
contraction proof above. They use capitalized exit values, not flow wages.
The job-search setting is motivated by Robert Kirkby's LeanEconomics
DynamicProgramming, revision 0d9ef27d23dede6661b9ffeb71d653cf37a426cc,
FiniteStates/OptimalStopping/OptimalStopping/Monotonicity.lean.
No source proof is copied. No claim about arbitrary stopping times is made.
-/

/-- At a supplied Bellman solution V, the policy operator fixes V exactly
when the policy is greedy. Uniqueness is a separate step in the public API. -/
private theorem stopping_choice_eq_iff {S : Type*} [Fintype S]
    (P : S → FinDist S) (c e V : S → ℝ) (β : ℝ≥0)
    (stop : S → Prop) [DecidablePred stop]
    (hV : ∀ s, V s = max (e s) (c s + (β : ℝ) * (P s).expect V)) :
    (∀ s, (if stop s then e s else c s + (β : ℝ) * (P s).expect V) = V s) ↔
      (∀ s, (stop s → c s + (β : ℝ) * (P s).expect V ≤ e s) ∧
        (¬ stop s → e s ≤ c s + (β : ℝ) * (P s).expect V)) := by
  constructor
  · intro h s
    constructor
    · intro hs
      have he := h s
      rw [ite_eq_left hs, hV s] at he
      exact max_eq_left_iff.mp he.symm
    · intro hs
      have hc := h s
      rw [ite_eq_right hs, hV s] at hc
      exact max_eq_right_iff.mp hc.symm
  · intro h s
    by_cases hs : stop s
    · rw [ite_eq_left hs, hV s, max_eq_left ((h s).1 hs)]
    · rw [ite_eq_right hs, hV s, max_eq_right ((h s).2 hs)]

/-- An IID offer is accepted when its exit value meets the common cutoff. -/
example {S : Type*} [Preorder S] (e : S → ℝ) (he : Monotone e) (z : ℝ) :
    IsUpperSet (e ⁻¹' Set.Ici z) :=
  (isUpperSet_Ici z).preimage he

/-- On finite support a nonempty acceptance region has a least offer. -/
example {S : Type*} [LinearOrder S] (support : Finset S) (e : S → ℝ) (z : ℝ)
    (hne : (support.filter (fun s ↦ z ≤ e s)).Nonempty) :
    ∃ r, IsLeast (↑(support.filter (fun s ↦ z ≤ e s)) : Set S) r :=
  ⟨_, Finset.isLeast_min' _ hne⟩

private noncomputable def jobOffers : FinDist Bool :=
  FinDist.mixture ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
    (FinDist.pure false) (FinDist.pure true)

private noncomputable def jobValue (s : Bool) : ℝ := if s then 4 else 4 / 3

private theorem job_expect : jobOffers.expect jobValue = (8 : ℝ) / 3 := by
  rw [jobOffers, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
  norm_num [jobValue, smul_eq_mul]

/-- Flow offers 0 and 2, discount 1/2. Exit values are 0 and 4.
The Bellman candidate is 4/3 and 4; it is checked at both states. -/
example (s : Bool) :
    jobValue s = max (if s then (4 : ℝ) else 0)
      ((1 : ℝ) / 2 * jobOffers.expect jobValue) := by
  rw [job_expect]
  cases s <;> norm_num [jobValue, max_def]

/-- Apply the generic choice theorem to the original job-search policy:
accept the high offer only. -/
example :
    ∀ s : Bool, (if s = true then (if s then (4 : ℝ) else 0)
      else (1 : ℝ) / 2 * jobOffers.expect jobValue) = jobValue s := by
  have hV : ∀ s : Bool, jobValue s = max (if s then (4 : ℝ) else 0)
      ((0 : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) * jobOffers.expect jobValue) := by
    intro s
    rw [job_expect]
    cases s <;> norm_num [jobValue, max_def]
  have hgreedy := (stopping_choice_eq_iff (fun _ : Bool ↦ jobOffers)
    (fun _ ↦ 0) (fun s ↦ if s then 4 else 0) jobValue
    (1 / 2 : ℝ≥0) (fun s ↦ s = true) hV).2
  have hchoice : ∀ s : Bool,
      (if s = true then (if s then (4 : ℝ) else 0)
        else 0 + ((1 / 2 : ℝ≥0) : ℝ) * jobOffers.expect jobValue) = jobValue s := by
    apply hgreedy
    intro s
    rw [job_expect]
    cases s <;> norm_num
  intro s
  simpa using hchoice s

/-- The reservation wage is in flow units, not capitalized units.
It lies strictly between the two offered wages. -/
example : (1 - (1 : ℝ) / 2) * ((1 : ℝ) / 2 * jobOffers.expect jobValue) = 2 / 3 ∧
    (0 : ℝ) < 2 / 3 ∧ (2 : ℝ) / 3 < 2 := by
  rw [job_expect]
  norm_num

/-- The smallest accepted flow wage on this support is two. -/
example : IsLeast ({0, 2} ∩ Set.Ici ((2 : ℝ) / 3)) 2 := by
  constructor
  · norm_num [Set.mem_Ici]
  · rintro w ⟨hw, h⟩
    rcases hw with h0 | h2
    · change w = 0 at h0
      subst w
      norm_num [Set.mem_Ici] at h
    · change w = 2 at h2
      exact h2.ge

/-- At the low offer's tie value 2/3 in flow units (4/3 capitalized),
both stationary choices reproduce the same candidate. The high offer
is accepted in both policies. -/
example (s : Bool) (stopOnTie : Bool) :
    (if (s || stopOnTie) then jobValue s
      else (1 : ℝ) / 2 * jobOffers.expect jobValue) = jobValue s := by
  rw [job_expect]
  cases s <;> cases stopOnTie <;> norm_num [jobValue]

/-- An IID stopping problem can have an empty stopping region:
continuation value zero beats the negative terminal payoff everywhere. -/
example :
    max (-1 : ℝ) ((1 : ℝ) / 2 * jobOffers.expect (fun _ ↦ (0 : ℝ))) = 0 ∧
      (-1 : ℝ) < (1 : ℝ) / 2 * jobOffers.expect (fun _ ↦ (0 : ℝ)) := by
  rw [FinDist.expect_const]
  norm_num

/-- Zero discount ignores continuation values, including negative values. -/
example {S : Type*} [Fintype S] (P : S → FinDist S) (c e V : S → ℝ) (s : S) :
    max (e s) (c s + (0 : ℝ) * (P s).expect V) = max (e s) (c s) := by
  simp

/-! ### Scalar reservation-value comparison

For IID offers, a Bellman fixed point is represented by its constant continuation
value. Ordered continuation rewards and exit values imply ordered reservation
values. This comparison does not require a new policy carrier or differentiability.
-/

/-- Scalar sub- and supersolutions are ordered even when the continuation reward
and exit values differ. Strict discounting is essential for the comparison. -/
private theorem reservation_le_of_sub_super {S : Type*} [Fintype S]
    (d : FinDist S) (e₁ e₂ : S → ℝ) (c₁ c₂ β x y : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc : c₁ ≤ c₂)
    (he : ∀ s, e₁ s ≤ e₂ s)
    (hx : x ≤ c₁ + β * d.expect (fun s ↦ max (e₁ s) x))
    (hy : c₂ + β * d.expect (fun s ↦ max (e₂ s) y) ≤ y) :
    x ≤ y := by
  by_contra! h
  have hd : 0 < x - y := sub_pos.mpr h
  have hpoint (s : S) : max (e₁ s) x ≤ (x - y) + max (e₂ s) y := by
    apply max_le
    · have hleft := (he s).trans (le_max_left (e₂ s) y)
      linarith
    · have hright := le_max_right (e₂ s) y
      linarith
  have hmean := d.expect_mono (fun s ↦ max (e₁ s) x)
    (fun s ↦ (x - y) + max (e₂ s) y) hpoint
  rw [d.expect_const_add] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean hβ₀
  have hstrict := mul_pos (sub_pos.mpr hβ₁) hd
  nlinarith

/-- The scalar IID reservation equation has at most one solution. -/
example {S : Type*} [Fintype S] (d : FinDist S) (e : S → ℝ)
    (c β x y : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hx : x = c + β * d.expect (fun s ↦ max (e s) x))
    (hy : y = c + β * d.expect (fun s ↦ max (e s) y)) :
    x = y := by
  apply le_antisymm
  · exact reservation_le_of_sub_super d e e c c β x y hβ₀ hβ₁ le_rfl
      (fun _ ↦ le_rfl) hx.le hy.ge
  · exact reservation_le_of_sub_super d e e c c β y x hβ₀ hβ₁ le_rfl
      (fun _ ↦ le_rfl) hy.le hx.ge

/-- With fixed exit values and discount, raising the continuation reward
weakly raises the reservation value and weakly shrinks the stop-on-ties region.
Only supplied scalar solutions are used; existence is a separate result. -/
example {S : Type*} [Fintype S] (d : FinDist S) (e : S → ℝ)
    (c₁ c₂ β x y : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc : c₁ ≤ c₂)
    (hx : x = c₁ + β * d.expect (fun s ↦ max (e s) x))
    (hy : y = c₂ + β * d.expect (fun s ↦ max (e s) y)) :
    x ≤ y ∧ {s | y ≤ e s} ⊆ {s | x ≤ e s} := by
  have hxy := reservation_le_of_sub_super d e e c₁ c₂ β x y hβ₀ hβ₁ hc
    (fun _ ↦ le_rfl) hx.le hy.ge
  exact ⟨hxy, fun ⦃_⦄ hs ↦ hxy.trans hs⟩

/-- Exact example: the old continuation value is 4/3. Raising the flow
continuation reward from 0 to 1 gives continuation value 8/3, while the
high offer is still worth 4. -/
example :
    (4 : ℝ) / 3 ≤ 8 / 3 := by
  have hmean (x : ℝ) (hx₀ : 0 ≤ x) (hx₄ : x ≤ 4) :
      jobOffers.expect (fun s ↦ max (if s then (4 : ℝ) else 0) x) =
        (x + 4) / 2 := by
    rw [jobOffers, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
    change (1 / 2 : ℝ) * max 0 x + (1 - 1 / 2) * max 4 x = (x + 4) / 2
    rw [max_eq_right hx₀, max_eq_left hx₄]
    ring
  apply reservation_le_of_sub_super jobOffers
    (fun s ↦ if s then 4 else 0) (fun s ↦ if s then 4 else 0)
    0 1 (1 / 2) _ _ (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
  · rw [hmean _ (by norm_num) (by norm_num)]
    norm_num
  · rw [hmean _ (by norm_num) (by norm_num)]
    norm_num

/-- At discount one, even a single zero-payoff offer admits every nonnegative
scalar reservation value: the strict-discount comparison cannot extend there. -/
example (x : ℝ) (hx : 0 ≤ x) :
    x = (1 : ℝ) * (FinDist.pure ()).expect (fun _ ↦ max (0 : ℝ) x) := by
  simp only [FinDist.expect_pure, max_eq_right hx, one_mul]
