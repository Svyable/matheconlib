/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.RobustBeliefState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Lossless compression of signals is sufficiency on reachable cells

`BeliefState.compress_massValue_eq` shows that a garbling `κ` of the signal loses nothing when
the original signal is in turn a garbling of the compressed one (Blackwell sufficiency).
`Unreachable.lossless_not_sufficient` shows that the converse fails as stated, because the signal
at a hidden state that no transition reaches never matters. This file proves the exact converse.

Call `x'` **reachable under `a`** when some hidden state moves to `x'` with positive probability
under `a`. If the menu has at least two actions, the following are equivalent:

* the compressed problem has the same value as the original for every reward, discount, horizon
  and nonnegative prior mass;
* for every menu action `a` there is a kernel `ρ` with `ρ ∘ κ a ∘ P.signal a x' = P.signal a x'`
  at every `x'` reachable under `a` (**reachable sufficiency**).

The forward direction needs only horizon two and the uniform prior mass.

## Method

Reachable sufficiency implies losslessness because the value reads the signal only on reachable
cells (`massValue_withSignal_eq`): recompressing by `ρ` gives back a problem with the same value
as the original, and compression never helps.

For the converse, fix a menu action `a`, another action `a'` and a payoff `f`. The **act-or-pass
test reward** pays `f` for `a` and nothing otherwise. With a small discount the controller takes
`a` first whenever `∑ f > 0`, so equal values force equal two-action values
`∑ y, actOrPass f (joint a y 1)` before and after compression. The identity
`actOrPass f u - actOrPass (-f) u = ∑ u • f` and a perturbation `f + t` extend this to every
payoff. Sublinearity of `actOrPass` then forces equality cell by cell of the compressed signal,
so by the exact merge criterion `mergeLoss_eq_zero_iff` every original cell feeding a compressed
cell has the same posterior. The Bayes reverse kernel `ρ z y ∝ κ a y z · P(y)` then recovers the
original signal at every reachable state.

## Main statements

* `Model.compress_massValue_eq_of_reachable`: reachable sufficiency makes compression lossless.
* `Model.reachableSufficient_of_lossless_two`: losslessness at horizon two and the uniform prior
  mass, for every reward and discount, gives reachable sufficiency at each menu action that has a
  rival in the menu.
* `Model.lossless_iff_reachableSufficient`: the exact equivalence when the menu has at least two
  actions.
* `OneAction.lossless_not_sufficient`: the two-action hypothesis cannot be dropped. With a single
  action, dropping a perfectly revealing signal at reachable states loses nothing.

## References

* David Blackwell (1953), *Equivalent comparisons of experiments*, Ann. Math. Statist. 24,
  265–272. <https://doi.org/10.1214/aoms/1177729032>. Garbling, sufficiency, and comparison by
  decision problems.
* Karl J. Åström (1965), *Optimal control of Markov processes with incomplete state
  information*, J. Math. Anal. Appl. 10, 174–205.
  <https://doi.org/10.1016/0022-247X(65)90154-X>. Belief-state reduction.

## Tags

partially observed Markov decision process, sufficiency, garbling, Blackwell order, reachability
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.BeliefState

variable {X A Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-! ### The act-or-pass value -/

theorem actOrPass_nonneg (f u : X → ℝ) : 0 ≤ actOrPass f u := le_max_right _ _

theorem actOrPass_add_le (f u v : X → ℝ) :
    actOrPass f (u + v) ≤ actOrPass f u + actOrPass f v := by
  have h := mergeLoss_nonneg f u v
  unfold mergeLoss at h
  linarith

theorem actOrPass_smul (f u : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    actOrPass f (c • u) = c * actOrPass f u := by
  unfold actOrPass
  rw [mul_max_of_nonneg _ _ hc, mul_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype W] in
/-- Sublinearity of the act-or-pass value. -/
theorem actOrPass_sum_le (f : X → ℝ) (s : Finset W) (c : W → ℝ) (hc : ∀ w, 0 ≤ c w)
    (u : W → X → ℝ) :
    actOrPass f (∑ w ∈ s, c w • u w) ≤ ∑ w ∈ s, c w * actOrPass f (u w) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [actOrPass]
  · intro w t hw ih
    rw [Finset.sum_insert hw, Finset.sum_insert hw]
    exact (actOrPass_add_le _ _ _).trans
      (add_le_add (actOrPass_smul f (u w) (hc w)).le ih)

theorem actOrPass_sub_neg (f u : X → ℝ) :
    actOrPass f u - actOrPass (-f) u = ∑ x, u x * f x := by
  unfold actOrPass
  have h : ∑ x, u x * (-f) x = -∑ x, u x * f x := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [h]
  rcases le_total 0 (∑ x, u x * f x) with hs | hs
  · rw [max_eq_left hs, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right hs, max_eq_left (by linarith)]
    ring

/-- Shifting the payoff by `t ≥ 0` moves the act-or-pass value by at most `t` times the mass. -/
theorem abs_sum_actOrPass_shift_sub_le (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (u : W → X → ℝ)
    (hu : ∀ w x, 0 ≤ u w x) :
    |∑ w, actOrPass (fun x ↦ f x + t) (u w) - ∑ w, actOrPass f (u w)| ≤
      t * ∑ w, ∑ x, u w x := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  unfold actOrPass
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  have h : ∑ x, u w x * (f x + t) - ∑ x, u w x * f x = t * ∑ x, u w x := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h, abs_of_nonneg (mul_nonneg ht (Finset.sum_nonneg fun x _ ↦ hu w x))]

/-- **Equal two-action values force equal posteriors.** If merging the weighted cells `c y • u y`
into one cell never changes the act-or-pass value, every cell with positive weight has the same
posterior as the merged cell. -/
theorem cross_of_actOrPass_sum_eq (u : W → X → ℝ) (hu : ∀ w x, 0 ≤ u w x) (c : W → ℝ)
    (hc : ∀ w, 0 ≤ c w)
    (h : ∀ f : X → ℝ, actOrPass f (∑ w, c w • u w) = ∑ w, c w * actOrPass f (u w))
    (w₀ : W) (hw₀ : 0 < c w₀) (x x' : X) :
    u w₀ x * (∑ w, c w • u w) x' = u w₀ x' * (∑ w, c w • u w) x := by
  classical
  set v : X → ℝ := ∑ w ∈ Finset.univ.erase w₀, c w • u w with hv
  have hsplit : ∑ w, c w • u w = c w₀ • u w₀ + v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ w₀)).symm
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ by
    rw [hv, Finset.sum_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hc w) (hu w x)
  have hu0 : ∀ x, 0 ≤ (c w₀ • u w₀) x := fun x ↦ mul_nonneg (hc w₀) (hu w₀ x)
  have hmerge : ∀ f, mergeLoss f (c w₀ • u w₀) v = 0 := by
    intro f
    refine le_antisymm ?_ (mergeLoss_nonneg _ _ _)
    unfold mergeLoss
    have h1 := actOrPass_smul f (u w₀) (hc w₀)
    have h2 := actOrPass_sum_le f (Finset.univ.erase w₀) c hc u
    have h3 := h f
    rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)] at h3
    rw [← hv] at h2
    linarith
  have hcross := (mergeLoss_eq_zero_iff _ _ hu0 hv0).1 hmerge x x'
  simp only [Pi.smul_apply, smul_eq_mul] at hcross
  have hc' : u w₀ x * v x' = u w₀ x' * v x :=
    mul_left_cancel₀ hw₀.ne' (by linear_combination hcross)
  rw [hsplit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hc'

omit [Fintype X] in
/-- **Bayes reverse kernel.** If every original cell feeding a merged cell has the posterior of
that merged cell, a kernel from merged cells back to original cells recovers every original mass
exactly. -/
theorem exists_reverse_kernel [Finite X] [Nonempty W] (u : W → X → ℝ) (hu : ∀ w x, 0 ≤ u w x)
    (k : W → FinDist Z)
    (hcross : ∀ w z, 0 < (k w).pmf z → ∀ x x',
      u w x * (∑ w', (k w').pmf z • u w') x' = u w x' * (∑ w', (k w').pmf z • u w') x) :
    ∃ ρ : Z → FinDist W, ∀ w x',
      ∑ z, (∑ w', (k w').pmf z • u w') x' * (ρ z).pmf w = u w x' := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hWx : ∀ z x, (∑ w', (k w').pmf z • u w') x = ∑ w', (k w').pmf z * u w' x := by
    intro z x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  set Pw : W → ℝ := fun w ↦ ∑ x, u w x with hPw
  set Pz : Z → ℝ := fun z ↦ ∑ x, (∑ w', (k w').pmf z • u w') x with hPz
  have hPz' : ∀ z, Pz z = ∑ w, (k w).pmf z * Pw w := by
    intro z
    simp only [hPz, hPw, hWx, Finset.mul_sum]
    exact Finset.sum_comm
  have hWnn : ∀ z x, 0 ≤ (∑ w', (k w').pmf z • u w') x := fun z x ↦ by
    rw [hWx]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg ((k w).nonneg z) (hu w x)
  let ρ : Z → FinDist W := fun z ↦
    if h : 0 < Pz z then
      ⟨fun w ↦ (k w).pmf z * Pw w / Pz z,
        fun w ↦ div_nonneg (mul_nonneg ((k w).nonneg z)
          (Finset.sum_nonneg fun x _ ↦ hu w x)) h.le,
        by rw [← Finset.sum_div, ← hPz', div_self h.ne']⟩
    else FinDist.pure w₀
  refine ⟨ρ, fun w x' ↦ ?_⟩
  have hterm : ∀ z, (∑ w', (k w').pmf z • u w') x' * (ρ z).pmf w = (k w).pmf z * u w x' := by
    intro z
    by_cases h : 0 < Pz z
    · have hρ : (ρ z).pmf w = (k w).pmf z * Pw w / Pz z := by
        simp only [ρ, h, ↓reduceDIte]
      rw [hρ]
      rcases ((k w).nonneg z).eq_or_lt with h0 | hk
      · rw [← h0]
        ring
      · have hc : Pw w * (∑ w', (k w').pmf z • u w') x' = u w x' * Pz z := by
          simp only [hPw, hPz, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ hcross w z hk x x'
        rw [mul_div_assoc', div_eq_iff h.ne']
        linear_combination (k w).pmf z * hc
    · have hPz0 : Pz z = 0 :=
        le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun x _ ↦ hWnn z x)
      have hW0 : (∑ w', (k w').pmf z • u w') x' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hWnn z x).1 hPz0 x' (Finset.mem_univ x')
      have hkw : (k w).pmf z * u w x' = 0 := by
        rw [hWx] at hW0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦
          mul_nonneg ((k w').nonneg z) (hu w' x')).1 hW0 w (Finset.mem_univ w)
      rw [hW0, hkw, zero_mul]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_mul, (k w).sum_one, one_mul]

namespace Model

variable (P : Model X A Y)

/-! ### Reward replacement and reachability -/

/-- The same decision problem with the reward replaced by `r`. -/
def withReward (r : X → A → ℝ) : Model X A Y where
  menu := P.menu
  available := P.available
  reward := r
  row := P.row
  signal := P.signal

@[simp] theorem withReward_reward (r : X → A → ℝ) (x : X) (a : A) :
    (P.withReward r).reward x a = r x a := rfl

@[simp] theorem withReward_joint (r : X → A → ℝ) (a : A) (y : Y) (m : X → ℝ) :
    (P.withReward r).joint a y m = P.joint a y m := rfl

theorem withReward_compress (r : X → A → ℝ) (κ : A → Y → FinDist Z) :
    (P.withReward r).compress κ = (P.compress κ).withReward r := rfl

/-- `x'` follows action `a` with positive probability from some hidden state. -/
def Reachable (a : A) (x' : X) : Prop := ∃ x, 0 < (P.row x a).pmf x'

theorem row_eq_zero_of_not_reachable {a : A} {x' : X} (h : ¬ P.Reachable a x') (x : X) :
    (P.row x a).pmf x' = 0 :=
  le_antisymm (not_lt.1 fun hx ↦ h ⟨x, hx⟩) ((P.row x a).nonneg x')

/-! ### Reachable sufficiency implies losslessness -/

theorem joint_withSignal_eq (Q : A → X → FinDist Y) (a : A)
    (hQ : ∀ x', P.Reachable a x' → Q a x' = P.signal a x') (y : Y) (m : X → ℝ) :
    (P.withSignal Q).joint a y m = P.joint a y m := by
  funext x'
  simp only [joint, withSignal_row, withSignal_signal]
  by_cases h : P.Reachable a x'
  · rw [hQ x' h]
  · have h0 : ∀ x, (P.row x a).pmf x' = 0 := P.row_eq_zero_of_not_reachable h
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_mul]

/-- The value reads the signal only on reachable cells of menu actions. -/
theorem massValue_withSignal_eq (β : ℝ≥0) (Q : A → X → FinDist Y)
    (hQ : ∀ a ∈ P.menu, ∀ x', P.Reachable a x' → Q a x' = P.signal a x') (n : ℕ)
    (m : X → ℝ) : (P.withSignal Q).massValue β n m = P.massValue β n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [massValue_succ, massValue_succ]
    refine Finset.sup'_congr P.available rfl fun a ha ↦ ?_
    simp only [massQ, withSignal_reward, P.joint_withSignal_eq Q a (hQ a ha), ih]

/-- **Reachable sufficiency makes compression lossless.** If at every menu action the original
signal is a garbling of the compressed one on reachable states, the compressed recursion equals
the original for every nonnegative mass and horizon. -/
theorem compress_massValue_eq_of_reachable [Nonempty Y] (β : ℝ≥0) (κ : A → Y → FinDist Z)
    (hρ : ∀ a ∈ P.menu, ∃ ρ : Z → FinDist Y, ∀ x', P.Reachable a x' →
      FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) ρ = P.signal a x')
    (n : ℕ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (P.compress κ).massValue β n m = P.massValue β n m := by
  classical
  refine le_antisymm (P.compress_massValue_le β κ n m hm) ?_
  have : Nonempty (FinDist Y) := ⟨FinDist.pure (Classical.arbitrary Y)⟩
  choose! ρ hρ' using hρ
  have hcomp : (P.compress κ).compress ρ = P.withSignal fun a x' ↦
      FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) (ρ a) := rfl
  have h := (P.compress κ).compress_massValue_le β ρ n m hm
  rwa [hcomp, P.massValue_withSignal_eq β _ hρ' n m] at h

/-! ### The act-or-pass test reward -/

/-- Pay `f` for action `a` and nothing for any other action. -/
def testReward [DecidableEq A] (a : A) (f : X → ℝ) : X → A → ℝ :=
  fun x b ↦ if b = a then f x else 0

/-- Total joint mass is the prior mass. -/
theorem sum_sum_joint (M : Model X A W) (b : A) (m : X → ℝ) :
    ∑ w, ∑ x', M.joint b w m x' = ∑ x, m x := by
  simp only [joint]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, FinDist.sum_one, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, FinDist.sum_one, mul_one]

theorem sum_actOrPass_joint_le (M : Model X A W) (b : A) (f m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :
    ∑ w, actOrPass f (M.joint b w m) ≤ (∑ x, m x) * ∑ x, |f x| := by
  calc ∑ w, actOrPass f (M.joint b w m)
      ≤ ∑ w, ∑ x', M.joint b w m x' * ∑ x, |f x| := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        unfold actOrPass
        refine max_le (Finset.sum_le_sum fun x' _ ↦ ?_) (Finset.sum_nonneg fun x' _ ↦ ?_)
        · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ x')))
            (M.joint_nonneg b w hm x')
        · exact mul_nonneg (M.joint_nonneg b w hm x')
            (Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i))
    _ = (∑ w, ∑ x', M.joint b w m x') * ∑ x, |f x| := by
        simp only [← Finset.sum_mul]
    _ = (∑ x, m x) * ∑ x, |f x| := by rw [sum_sum_joint]

theorem massValue_one_testReward [DecidableEq A] (M : Model X A W) {a a' : A}
    (ha : a ∈ M.menu) (ha' : a' ∈ M.menu) (hne : a' ≠ a) (f : X → ℝ) (β : ℝ≥0)
    (u : X → ℝ) : (M.withReward (testReward a f)).massValue β 1 u = actOrPass f u := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, massValue_succ]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    simp only [massQ, massValue_zero, Finset.sum_const_zero, mul_zero, add_zero,
      withReward_reward, testReward, actOrPass]
    by_cases hb : b = a
    · simp only [hb, ↓reduceIte]
      exact le_max_left _ _
    · simp only [hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact le_max_right _ _
  · unfold actOrPass
    refine max_le (Finset.le_sup'_of_le _ ha ?_) (Finset.le_sup'_of_le _ ha' ?_)
    · simp [massQ, testReward]
    · simp [massQ, testReward, hne]

theorem massValue_two_testReward [DecidableEq A] (M : Model X A W) {a a' : A}
    (ha : a ∈ M.menu) (ha' : a' ∈ M.menu) (hne : a' ≠ a) (f : X → ℝ) (β : ℝ≥0) :
    (M.withReward (testReward a f)).massValue β 2 (fun _ ↦ 1) =
      M.menu.sup' M.available fun b ↦ (if b = a then ∑ x, f x else 0) +
        (β : ℝ) * ∑ w, actOrPass f (M.joint b w fun _ ↦ 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, massValue_succ]
  refine Finset.sup'_congr M.available rfl fun b _ ↦ ?_
  simp only [massQ, withReward_joint, M.massValue_one_testReward ha ha' hne f β]
  congr 1
  by_cases hb : b = a <;> simp [testReward, hb]

private theorem sup'_test_eq (M : Model X A W) {a : A} (ha : a ∈ M.menu) {s K : ℝ}
    (β : ℝ≥0) (hs : 0 < s) (hK : (β : ℝ) * K ≤ s / 2) (V : A → ℝ) (hV0 : ∀ b, 0 ≤ V b)
    (hVK : ∀ b, V b ≤ K) [DecidableEq A] :
    M.menu.sup' M.available (fun b ↦ (if b = a then s else 0) + (β : ℝ) * V b) =
      s + β * V a := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    by_cases hb : b = a
    · subst hb
      simp
    · simp only [hb, ↓reduceIte, zero_add]
      have h1 : (β : ℝ) * V b ≤ β * K := mul_le_mul_of_nonneg_left (hVK b) β.coe_nonneg
      have h2 : 0 ≤ (β : ℝ) * V a := mul_nonneg β.coe_nonneg (hV0 a)
      linarith
  · exact Finset.le_sup'_of_le _ ha (by simp)

/-- **Positive payoffs.** Losslessness at horizon two forces equal act-or-pass values after the
first action `a`, for every payoff with positive total. -/
theorem sum_actOrPass_eq_of_pos (κ : A → Y → FinDist Z) {a a' : A} (ha : a ∈ P.menu)
    (ha' : a' ∈ P.menu) (hne : a' ≠ a)
    (hloss : ∀ (r : X → A → ℝ) (β : ℝ≥0),
      ((P.withReward r).compress κ).massValue β 2 (fun _ ↦ 1) =
        (P.withReward r).massValue β 2 (fun _ ↦ 1))
    (f : X → ℝ) (hf : 0 < ∑ x, f x) :
    ∑ z, actOrPass f ((P.compress κ).joint a z fun _ ↦ 1) =
      ∑ y, actOrPass f (P.joint a y fun _ ↦ 1) := by
  classical
  set s := ∑ x, f x with hs
  set K : ℝ := (∑ _x : X, (1 : ℝ)) * ∑ x, |f x| with hK
  have hK0 : 0 ≤ K := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
    (Finset.sum_nonneg fun x _ ↦ abs_nonneg (f x))
  have hboundP : ∀ b, ∑ w, actOrPass f (P.joint b w fun _ ↦ 1) ≤ K :=
    fun b ↦ P.sum_actOrPass_joint_le b f _ fun _ ↦ zero_le_one
  have hboundC : ∀ b, ∑ w, actOrPass f ((P.compress κ).joint b w fun _ ↦ 1) ≤ K :=
    fun b ↦ (P.compress κ).sum_actOrPass_joint_le b f _ fun _ ↦ zero_le_one
  have hpos : 0 < 2 * (K + 1) := by linarith
  set β : ℝ≥0 := ⟨s / (2 * (K + 1)), div_nonneg hf.le hpos.le⟩ with hβdef
  have hβ : (β : ℝ) = s / (2 * (K + 1)) := rfl
  have hβK : (β : ℝ) * K ≤ s / 2 := by
    rw [hβ, div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  have hβpos : (0 : ℝ) < β := by rw [hβ]; exact div_pos hf hpos
  have e1 := P.massValue_two_testReward ha ha' hne f β
  have e2 := (P.compress κ).massValue_two_testReward ha ha' hne f β
  rw [sup'_test_eq P ha β hf hβK _ (fun b ↦ Finset.sum_nonneg fun _ _ ↦ actOrPass_nonneg _ _)
    hboundP] at e1
  rw [sup'_test_eq (P.compress κ) ha β hf hβK _
    (fun b ↦ Finset.sum_nonneg fun _ _ ↦ actOrPass_nonneg _ _) hboundC] at e2
  have h := hloss (testReward a f) β
  rw [withReward_compress, e1, e2] at h
  exact mul_left_cancel₀ hβpos.ne' (by linarith)

theorem sum_sum_compress_joint_mul (κ : A → Y → FinDist Z) (a : A) (m f : X → ℝ) :
    ∑ z, ∑ x, (P.compress κ).joint a z m x * f x = ∑ y, ∑ x, P.joint a y m x * f x := by
  calc ∑ z, ∑ x, (P.compress κ).joint a z m x * f x
      = ∑ z, ∑ x, ∑ y, (κ a y).pmf z * (P.joint a y m x * f x) := by
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [joint_compress, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = ∑ x, ∑ z, ∑ y, (κ a y).pmf z * (P.joint a y m x * f x) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, (κ a y).pmf z * (P.joint a y m x * f x) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ y, P.joint a y m x * f x :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.sum_mul, (κ a y).sum_one, one_mul]
    _ = ∑ y, ∑ x, P.joint a y m x * f x := Finset.sum_comm

/-- **Every payoff.** Losslessness at horizon two forces equal act-or-pass values after `a` for
every payoff. -/
theorem sum_actOrPass_eq_of_lossless (κ : A → Y → FinDist Z) {a a' : A} (ha : a ∈ P.menu)
    (ha' : a' ∈ P.menu) (hne : a' ≠ a)
    (hloss : ∀ (r : X → A → ℝ) (β : ℝ≥0),
      ((P.withReward r).compress κ).massValue β 2 (fun _ ↦ 1) =
        (P.withReward r).massValue β 2 (fun _ ↦ 1))
    (f : X → ℝ) :
    ∑ z, actOrPass f ((P.compress κ).joint a z fun _ ↦ 1) =
      ∑ y, actOrPass f (P.joint a y fun _ ↦ 1) := by
  have hpos := P.sum_actOrPass_eq_of_pos κ ha ha' hne hloss
  rcases lt_trichotomy (∑ x, f x) 0 with hf | hf | hf
  · have hneg := hpos (-f) (by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; linarith)
    have hc : ∑ z, actOrPass f ((P.compress κ).joint a z fun _ ↦ 1) -
        ∑ z, actOrPass (-f) ((P.compress κ).joint a z fun _ ↦ 1) =
        ∑ z, ∑ x, (P.compress κ).joint a z (fun _ ↦ 1) x * f x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ actOrPass_sub_neg _ _
    have ho : ∑ y, actOrPass f (P.joint a y fun _ ↦ 1) -
        ∑ y, actOrPass (-f) (P.joint a y fun _ ↦ 1) =
        ∑ y, ∑ x, P.joint a y (fun _ ↦ 1) x * f x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ actOrPass_sub_neg _ _
    rw [sum_sum_compress_joint_mul] at hc
    linarith
  · rcases isEmpty_or_nonempty X with hX | hX
    · simp [actOrPass]
    set c : ℝ := ∑ _x : X, (1 : ℝ) with hcdef
    have hc0 : 0 < c := by
      rw [hcdef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_pos
    set D := ∑ z, actOrPass f ((P.compress κ).joint a z fun _ ↦ 1) -
      ∑ y, actOrPass f (P.joint a y fun _ ↦ 1) with hD
    have hmassC : ∑ z, ∑ x, (P.compress κ).joint a z (fun _ ↦ 1) x = c :=
      (P.compress κ).sum_sum_joint a _
    have hmassP : ∑ y, ∑ x, P.joint a y (fun _ ↦ 1) x = c := P.sum_sum_joint a _
    have key : ∀ t > 0, |D| ≤ 2 * t * c := by
      intro t ht
      have hg := hpos (fun x ↦ f x + t) (by
        rw [Finset.sum_add_distrib, hf, zero_add, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact mul_pos (by exact_mod_cast Fintype.card_pos) ht)
      have h1 := abs_sum_actOrPass_shift_sub_le f ht.le
        (fun z ↦ (P.compress κ).joint a z fun _ ↦ 1)
        (fun z x ↦ (P.compress κ).joint_nonneg a z (fun _ ↦ zero_le_one) x)
      have h2 := abs_sum_actOrPass_shift_sub_le f ht.le (fun y ↦ P.joint a y fun _ ↦ 1)
        (fun y x ↦ P.joint_nonneg a y (fun _ ↦ zero_le_one) x)
      rw [hmassC] at h1
      rw [hmassP] at h2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    by_contra hne0
    have hDpos : 0 < |D| := abs_pos.2 (sub_ne_zero.2 hne0)
    have h4 : 0 < 4 * (c + 1) := by linarith
    set t := |D| / (4 * (c + 1)) with htdef
    have ht0 : 0 < t := div_pos hDpos h4
    have ht : t * (4 * (c + 1)) = |D| := div_mul_cancel₀ _ h4.ne'
    have := key t ht0
    nlinarith [mul_pos ht0 hc0]
  · exact hpos f hf

/-- **Reachable sufficiency from horizon-two losslessness.** If compressing the signal never
changes the horizon-two value at the uniform prior mass, for every reward and discount, then at
every menu action `a` that has a rival in the menu, the original signal is a garbling of the
compressed one at every state reachable under `a`. -/
theorem reachableSufficient_of_lossless_two [Nonempty Y] (κ : A → Y → FinDist Z) {a a' : A}
    (ha : a ∈ P.menu) (ha' : a' ∈ P.menu) (hne : a' ≠ a)
    (hloss : ∀ (r : X → A → ℝ) (β : ℝ≥0),
      ((P.withReward r).compress κ).massValue β 2 (fun _ ↦ 1) =
        (P.withReward r).massValue β 2 (fun _ ↦ 1)) :
    ∃ ρ : Z → FinDist Y, ∀ x', P.Reachable a x' →
      FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) ρ = P.signal a x' := by
  set u : Y → X → ℝ := fun y ↦ P.joint a y fun _ ↦ 1 with hudef
  have hu : ∀ y x, 0 ≤ u y x := fun y x ↦ P.joint_nonneg a y (fun _ ↦ zero_le_one) x
  have hall : ∀ f, ∑ z, actOrPass f (∑ y, (κ a y).pmf z • u y) = ∑ y, actOrPass f (u y) := by
    intro f
    have h := P.sum_actOrPass_eq_of_lossless κ ha ha' hne hloss f
    simp only [joint_compress] at h
    exact h
  have hz : ∀ f z, actOrPass f (∑ y, (κ a y).pmf z • u y) =
      ∑ y, (κ a y).pmf z * actOrPass f (u y) := by
    intro f
    have hle : ∀ z ∈ Finset.univ, actOrPass f (∑ y, (κ a y).pmf z • u y) ≤
        ∑ y, (κ a y).pmf z * actOrPass f (u y) :=
      fun z _ ↦ actOrPass_sum_le f Finset.univ (fun y ↦ (κ a y).pmf z) (fun y ↦ (κ a y).nonneg z) u
    have hsum : ∑ z, actOrPass f (∑ y, (κ a y).pmf z • u y) =
        ∑ z, ∑ y, (κ a y).pmf z * actOrPass f (u y) := by
      rw [hall f, Finset.sum_comm]
      simp only [← Finset.sum_mul, FinDist.sum_one, one_mul]
    exact fun z ↦ (Finset.sum_eq_sum_iff_of_le hle).1 hsum z (Finset.mem_univ z)
  have hcross : ∀ y z, 0 < (κ a y).pmf z → ∀ x x',
      u y x * (∑ y', (κ a y').pmf z • u y') x' = u y x' * (∑ y', (κ a y').pmf z • u y') x :=
    fun y z hk x x' ↦ cross_of_actOrPass_sum_eq u hu (fun y ↦ (κ a y).pmf z)
      (fun y ↦ (κ a y).nonneg z) (fun f ↦ hz f z) y hk x x'
  obtain ⟨ρ, hρ⟩ := exists_reverse_kernel u hu (κ a) hcross
  refine ⟨ρ, fun x' hx' ↦ FinDist.ext _ _ fun y ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hx'
  set p := ∑ x, (P.row x a).pmf x' with hpdef
  have hp : 0 < p := lt_of_lt_of_le hx₀
    (Finset.single_le_sum (fun i _ ↦ (P.row i a).nonneg x') (Finset.mem_univ x₀))
  have huy : ∀ y, u y x' = p * (P.signal a x').pmf y := by
    intro y
    simp only [hudef, joint, one_mul, hpdef]
  have hw : ∀ z, (∑ y', (κ a y').pmf z • u y') x' =
      p * ∑ y', (P.signal a x').pmf y' * (κ a y').pmf z := by
    intro z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h := hρ y x'
  simp only [hw, huy, mul_assoc] at h
  rw [← Finset.mul_sum] at h
  have h' := mul_left_cancel₀ hp.ne' h
  simp only [FinDist.finMixture_pmf]
  exact h'

/-- **Lossless compression is reachable sufficiency.** When the menu has at least two actions, a
garbling of the signal loses nothing for every reward, discount, horizon and nonnegative prior
mass exactly when, at every menu action, the original signal is a garbling of the compressed one
on the states reachable under that action. -/
theorem lossless_iff_reachableSufficient [Nonempty Y] (κ : A → Y → FinDist Z)
    (hmenu : 1 < P.menu.card) :
    (∀ (r : X → A → ℝ) (β : ℝ≥0) (n : ℕ) (m : X → ℝ), (∀ x, 0 ≤ m x) →
      ((P.withReward r).compress κ).massValue β n m = (P.withReward r).massValue β n m) ↔
    ∀ a ∈ P.menu, ∃ ρ : Z → FinDist Y, ∀ x', P.Reachable a x' →
      FinDist.finMixture (FinDist.finMixture (P.signal a x') (κ a)) ρ = P.signal a x' := by
  constructor
  · intro H a ha
    obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne hmenu a
    exact P.reachableSufficient_of_lossless_two κ ha ha' hne
      fun r β ↦ H r β 2 _ fun _ ↦ zero_le_one
  · intro hρ r β n m hm
    exact (P.withReward r).compress_massValue_eq_of_reachable β κ hρ n m hm

end Model

/-! ### The two-action hypothesis is needed -/

namespace OneAction

open Model

/-- One action, a static hidden state, and a signal that reveals it. -/
def model (r : Bool → Unit → ℝ) : Model Bool Unit Bool where
  menu := Finset.univ
  available := Finset.univ_nonempty
  reward := r
  row := fun x _ ↦ FinDist.pure x
  signal := fun _ x' ↦ FinDist.pure x'

/-- Compression to no signal at all. -/
def blindKernel : Unit → Bool → FinDist Unit := fun _ _ ↦ FinDist.pure ()

/-- Value of staying put for `n` periods at each state. -/
def stay (r : Bool → Unit → ℝ) (β : ℝ≥0) : ℕ → Bool → ℝ
  | 0, _ => 0
  | n + 1, x => r x () + β * stay r β n x

private theorem sup'_unit (s : Finset Unit) (H : s.Nonempty) (g : Unit → ℝ) :
    s.sup' H g = g () :=
  le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by cases b; exact le_rfl)
    (Finset.le_sup' g (by obtain ⟨b, hb⟩ := H; cases b; exact hb))

private theorem unit_eq' (d e : FinDist Unit) : d = e :=
  FinDist.ext _ _ fun u ↦ by
    have h1 := d.sum_one
    have h2 := e.sum_one
    rw [Fintype.sum_unique] at h1 h2
    cases u
    exact h1.trans h2.symm

private theorem pure_true_false : (FinDist.pure true).pmf false = 0 :=
  FinDist.pure_pmf_of_ne (by decide)

private theorem pure_false_true : (FinDist.pure false).pmf true = 0 :=
  FinDist.pure_pmf_of_ne (by decide)

theorem joint_model (r : Bool → Unit → ℝ) (y : Bool) (m : Bool → ℝ) :
    (model r).joint () y m = m y • (FinDist.pure y).pmf := by
  funext x'
  simp only [Model.joint, model, Pi.smul_apply, smul_eq_mul]
  cases y <;> cases x' <;> simp

theorem joint_blind (r : Bool → Unit → ℝ) (u : Unit) (m : Bool → ℝ) :
    ((model r).compress blindKernel).joint () u m = m := by
  rw [joint_compress, Fintype.sum_bool, joint_model, joint_model]
  have h1 : ∀ y, (blindKernel () y).pmf u = 1 := fun y ↦ by cases u; exact FinDist.pure_pmf_self ()
  rw [h1, h1, one_smul, one_smul]
  funext x
  cases x <;> simp

theorem massValue_model (r : Bool → Unit → ℝ) (β : ℝ≥0) (n : ℕ) (m : Bool → ℝ) :
    (model r).massValue β n m = ∑ x, m x * stay r β n x := by
  induction n generalizing m with
  | zero => simp [stay]
  | succ n ih =>
    rw [massValue_succ]
    unfold massQ
    rw [sup'_unit]
    have hr : (model r).reward = r := rfl
    simp only [Fintype.sum_bool, joint_model, ih, stay, hr, Pi.smul_apply, smul_eq_mul,
      FinDist.pure_pmf_self, pure_true_false, pure_false_true]
    ring

theorem massValue_blind (r : Bool → Unit → ℝ) (β : ℝ≥0) (n : ℕ) (m : Bool → ℝ) :
    ((model r).compress blindKernel).massValue β n m = ∑ x, m x * stay r β n x := by
  induction n generalizing m with
  | zero => simp [stay]
  | succ n ih =>
    rw [massValue_succ]
    unfold massQ
    rw [sup'_unit]
    have hr : ((model r).compress blindKernel).reward = r := rfl
    simp only [Fintype.sum_unique, joint_blind, ih, Fintype.sum_bool, stay, hr]
    ring

/-- **The two-action hypothesis cannot be dropped.** With a single action, dropping a perfectly
revealing signal loses nothing for every reward, discount, horizon and mass, yet every state is
reachable and no kernel recovers the signal. -/
theorem lossless_not_sufficient :
    (∀ (r : Bool → Unit → ℝ) (β : ℝ≥0) (n : ℕ) (m : Bool → ℝ),
      ((model r).compress blindKernel).massValue β n m = (model r).massValue β n m) ∧
    ∀ r : Bool → Unit → ℝ, (∀ x', (model r).Reachable () x') ∧
      ¬ ∃ ρ : Unit → FinDist Bool, ∀ x', (model r).Reachable () x' →
        FinDist.finMixture (FinDist.finMixture ((model r).signal () x') (blindKernel ()))
          ρ = (model r).signal () x' := by
  refine ⟨fun r β n m ↦ by rw [massValue_blind, massValue_model], fun r ↦ ⟨?_, ?_⟩⟩
  · intro x'
    exact ⟨x', by simp [model]⟩
  · rintro ⟨ρ, hρ⟩
    have reach : ∀ x', (model r).Reachable () x' := fun x' ↦ ⟨x', by simp [model]⟩
    have ht := hρ true (reach true)
    have hf := hρ false (reach false)
    rw [unit_eq' (FinDist.finMixture ((model r).signal () true) (blindKernel ()))
      (FinDist.finMixture ((model r).signal () false) (blindKernel ()))] at ht
    have heq : (model r).signal () true = (model r).signal () false := ht.symm.trans hf
    have h := congrArg (fun d : FinDist Bool ↦ d.pmf true) heq
    simp [model] at h

end OneAction

end MathEconLib.DynamicProgramming.BeliefState
