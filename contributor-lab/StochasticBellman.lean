/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.Bellman
import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite stochastic Bellman certificates

TV is half the L1 distance. We separate the two actions being compared from
the rows propagating the error. All comparisons use feasible menus.
-/
noncomputable section
open MathEconLib.Probability NNReal
namespace StochasticBellman
variable {S A : Type*} [Fintype S]

def tv (p q : FinDist S) : ℝ := (∑ x, |p.pmf x - q.pmf x|) / 2

theorem tv_nonneg (p q : FinDist S) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_le_one (p q : FinDist S) : tv p q ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    (show |p.pmf x - q.pmf x| ≤ p.pmf x + q.pmf x from
      abs_le.mpr ⟨by linarith [p.nonneg x], by linarith [q.nonneg x]⟩)
  rw [Finset.sum_add_distrib, p.sum_one, q.sum_one] at h
  unfold tv
  linarith

theorem tv_span (p q : FinDist S) (f : S → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : p.expect f - q.expect f ≤ tv p q * d := by
  obtain ⟨z, _⟩ := p.exists_pmf_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨z, Finset.mem_univ _⟩
  let c := f i + d / 2
  let g := fun x => f x - c
  have shift (D : FinDist S) : D.expect g = D.expect f - c := by
    change D.expect (fun x => f x - (fun _ : S => c) x) = _
    rw [D.expect_sub, D.expect_const]
  rw [show p.expect f - q.expect f = p.expect g - q.expect g by
    rw [shift, shift]; ring]
  unfold tv
  rw [show (∑ x, |p.pmf x - q.pmf x|) / 2 * d =
      (∑ x, |p.pmf x - q.pmf x|) * (d / 2) by ring]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hx : |g x| ≤ d / 2 := by
    dsimp only [g, c]
    exact abs_le.mpr ⟨by linarith [hi x (Finset.mem_univ _)], by linarith [h x i]⟩
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))

structure Model (S A : Type*) [Fintype S] where
  menu : S → Finset A
  available : ∀ s, (menu s).Nonempty
  reward : S → A → ℝ
  row : S → A → FinDist S

variable (M : Model S A) (β : ℝ≥0)

def score (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + (β : ℝ) * (M.row s a).expect v

def T (v : S → ℝ) (s : S) : ℝ :=
  (M.menu s).sup' (M.available s) (score M β v s)

theorem le_T (v : S → ℝ) (s : S) {a : A} (ha : a ∈ M.menu s) :
    score M β v s a ≤ T M β v s :=
  Finset.le_sup' (score M β v s) ha

theorem attained (v : S → ℝ) (s : S) :
    ∃ a ∈ M.menu s, T M β v s = score M β v s a := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ (score M β v s) (M.available s)
  exact ⟨a, ha, le_antisymm (Finset.sup'_le _ _ hm) (le_T M β v s ha)⟩

private theorem T_sub (v w : S → ℝ) (s : S) :
    T M β v s - T M β w s ≤ (β : ℝ) * ‖v - w‖ := by
  obtain ⟨a, ha, he⟩ := attained M β v s
  have hh := (M.row s a).abs_expect_sub_le_of_forall v w (C := ‖v - w‖)
    (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i)
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) β.coe_nonneg
  have hl := le_T M β w s ha
  unfold score at he hl
  linarith only [h, he, hl]

theorem contracts (hβ : β < 1) : ContractingWith β (T M β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h := T_sub M β w v s
  rw [norm_sub_rev w v] at h
  exact ⟨by linarith, T_sub M β v w s⟩

def V (hβ : β < 1) : S → ℝ := ContractingWith.fixedPoint (T M β) (contracts M β hβ)

theorem fixed (hβ : β < 1) : T M β (V M β hβ) = V M β hβ :=
  (contracts M β hβ).fixedPoint_isFixedPt

def residual (v : S → ℝ) (s : S) := v s - T M β v s

def slack (v : S → ℝ) (s : S) (a : A) := T M β v s - score M β v s a

/-- A local certificate. At each possible high-error state choose one feasible
witness. A rival at the low-error state pays its entire observed slack. -/
theorem local_span (hβ : β < 1) (v : S → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (test : ∀ i j, i ≠ j → ∃ a ∈ M.menu i, ∀ b ∈ M.menu j,
      residual M β v i - residual M β v j + slack M β v i a - slack M β v j b +
        (β : ℝ) * tv (M.row i a) (M.row j b) * d ≤ d)
    (x y : S) :
    (v x - V M β hβ x) - (v y - V M β hβ y) ≤ d := by
  let w := V M β hβ
  let e := fun i => v i - w i
  let diff := fun p : S × S => e p.1 - e p.2
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ diff
    ⟨(x,y), Finset.mem_univ _⟩
  refine (hm (x,y) (Finset.mem_univ _)).trans ?_
  change e i - e j ≤ d
  by_cases hij : i = j
  · simpa only [hij, sub_self] using hd
  obtain ⟨a, ha, ht⟩ := test i j hij
  obtain ⟨b, hb, hj⟩ := attained M β w j
  have hi := le_T M β w i ha
  have hw : T M β w = w := fixed M β hβ
  rw [hw] at hj hi
  have he := tv_span (M.row i a) (M.row j b) e (d := e i - e j)
    (fun k l => hm (k,l) (Finset.mem_univ _))
  have hh := mul_le_mul_of_nonneg_left he β.coe_nonneg
  have htest := ht b hb
  have hpos : 0 < 1 - (β : ℝ) * tv (M.row i a) (M.row j b) :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg (tv_le_one _ _))
      (show (β : ℝ) < 1 from hβ))
  apply le_of_mul_le_mul_left _ hpos
  dsimp only [e] at hh ⊢
  rw [FinDist.expect_sub, FinDist.expect_sub] at hh
  unfold residual slack at htest
  unfold score at htest hi hj
  linarith only [htest, hi, hj, hh]

#print axioms tv_nonneg
#print axioms tv_le_one
#print axioms tv_span
#print axioms le_T
#print axioms attained
#print axioms contracts
#print axioms fixed
#print axioms local_span

end StochasticBellman
