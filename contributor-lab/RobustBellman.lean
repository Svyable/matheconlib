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
# Robust action certification for deterministic Bellman problems

D is the computed model and E a possible true model. On their common menus the
one-step objective error at v may have arbitrary level. Only its spread matters.
For equal rewards the error is the discounted change in successor value.
-/

open NNReal
namespace MathEconLib.DynamicProgramming.FiniteDecisionProblem

variable {S A : Type*} (D E : FiniteDecisionProblem S A)

/-- Transfer a nominal residual span using only errors on feasible pairs. -/
theorem residual_span_transfer (β : ℝ≥0) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε) :
    ∀ x y, (v x - E.bellman β v x) - (v y - E.bellman β v y) ≤ δ + ε := by
  intro x y
  obtain ⟨a, ha, hxa⟩ := D.exists_bellman_eq β v x
  obtain ⟨b, hb, hyb⟩ := E.exists_bellman_eq β v y
  have hb' : b ∈ D.feasible y := by rwa [hm y]
  have ha' : a ∈ E.feasible x := by rwa [← hm x]
  linarith only [hr x y, he x y a b ha hb', hxa, hyb,
    E.objective_le_bellman β v x ha', D.objective_le_bellman β v y hb']

variable [Fintype S]

/-- A nominal gap certifies a true optimal action before convergence.
The error budget covers both the local comparison and residual transfer.
A common successor in the true model permits exact cancellation. -/
theorem robust_action_of_gap (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) {δ ε : ℝ}
    (hm : ∀ s, D.feasible s = E.feasible s)
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (he : ∀ x y a b, a ∈ D.feasible x → b ∈ D.feasible y →
      (E.objective β v y b - D.objective β v y b) -
      (E.objective β v x a - D.objective β v x a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ D.feasible s)
    (hg : ∀ b ∈ D.feasible s,
      (E.transition s a = E.transition s b ∧ E.reward s b ≤ E.reward s a) ∨
      ε + (β : ℝ) * ((δ + ε) / (1 - (β : ℝ))) ≤
        D.objective β v s a - D.objective β v s b) :
    E.valueFunction β hβ s = E.objective β (E.valueFunction β hβ) s a := by
  refine E.valueFunction_eq_objective_of_gap β hβ v
    (D.residual_span_transfer E β v hm hr he) s (a := a) (by rwa [← hm s]) ?_
  intro b hb
  rw [← hm s] at hb
  rcases hg b hb with h | h
  · exact Or.inl h
  · right
    linarith only [h, he s s a b ha hb]

#print axioms residual_span_transfer
#print axioms robust_action_of_gap

end MathEconLib.DynamicProgramming.FiniteDecisionProblem

namespace RobustBellman

open MathEconLib.Probability

variable {S A : Type*} [Fintype S]

/-- Expectations under two arbitrary rows differ by at most the span. -/
theorem row_span (P Q : FinDist S) (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) :
    (P.expect v - P.expect w) - (Q.expect v - Q.expect w) ≤ d := by
  let f := fun i ↦ v i - w i
  have hi (i : S) : f i ≤ d + Q.expect f := by
    have hh := Q.expect_mono (fun _ ↦ f i) (fun j ↦ d + f j)
      (fun j ↦ sub_le_iff_le_add.mp (h i j))
    rwa [Q.expect_const, Q.expect_const_add] at hh
  have hh := P.expect_mono f (fun _ ↦ d + Q.expect f) hi
  rw [P.expect_const] at hh
  rw [← P.expect_sub, ← Q.expect_sub]
  exact sub_le_iff_le_add.mpr hh

/-- The observed table q may use any approximate transition model. Its row maxima
are m. For every stochastic model whose one-step errors have spread at most ε,
certify the selected action at any Bellman solution w. No error bound on w is assumed. -/
theorem stochastic_action_of_gap (β : ℝ≥0) (hβ : β < 1)
    (F : S → Finset A) (P : S → A → FinDist S) (r q : S → A → ℝ)
    (v m w : S → ℝ) {δ ε : ℝ}
    (hm : ∀ i, (∃ a ∈ F i, m i = q i a) ∧ ∀ a ∈ F i, q i a ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (he : ∀ i j a b, a ∈ F i → b ∈ F j →
      (r j b + (β : ℝ) * (P j b).expect v - q j b) -
      (r i a + (β : ℝ) * (P i a).expect v - q i a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, (P s a = P s b ∧ r s b ≤ r s a) ∨
      ε + (β : ℝ) * ((δ + ε) / (1 - (β : ℝ))) ≤ q s a - q s b) :
    w s = r s a + (β : ℝ) * (P s a).expect w := by
  let e := fun p : S × S ↦ (v p.1 - w p.1) - (v p.2 - w p.2)
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ e
    ⟨(s, s), Finset.mem_univ _⟩
  have bound (p t : FinDist S) := mul_le_mul_of_nonneg_left
    (row_span p t v w (d := e (i, j)) (fun x y ↦ hmax (x, y) (Finset.mem_univ _)))
    β.coe_nonneg
  have hs : e (i, j) ≤ (δ + ε) / (1 - (β : ℝ)) := by
    obtain ⟨c, hc, hci⟩ := (hm i).1
    obtain ⟨d, hd, hdj⟩ := (hw j).1
    have h := bound (P i c) (P j d)
    apply (le_div_iff₀ (sub_pos.mpr (show (β : ℝ) < 1 from hβ))).2
    dsimp only [e] at h ⊢
    linarith only [h, hr i j, he i j c d hc hd, hci, hdj, (hw i).2 c hc, (hm j).2 d hd]
  refine le_antisymm ?_ ((hw s).2 a ha)
  obtain ⟨b, hb, hsb⟩ := (hw s).1
  rw [hsb]
  rcases hg b hb with ⟨hp, hreward⟩ | hgap
  · rw [hp]
    linarith only [hreward]
  · have h := (bound (P s a) (P s b)).trans (mul_le_mul_of_nonneg_left hs β.coe_nonneg)
    linarith only [h, hgap, he s s a b ha hb]

#print axioms row_span
#print axioms stochastic_action_of_gap


/-- Half the L1 distance between two signed row errors. A common perturbation cancels. -/
noncomputable def errorDistance (P Q R T : FinDist S) : ℝ :=
  (∑ x, |(P.pmf x - Q.pmf x) - (R.pmf x - T.pmf x)|) / 2

/-- Bound the difference of expectation errors using the midpoint of the value range. -/
theorem error_spread (P Q R T : FinDist S) (v : S → ℝ) {l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u) :
    (P.expect v - Q.expect v) - (R.expect v - T.expect v) ≤
      errorDistance P Q R T * (u - l) := by
  let c := (u + l) / 2
  let f := fun x ↦ v x - c
  have shift (D : FinDist S) : D.expect f = D.expect v - c := by
    change D.expect (fun x ↦ v x - (fun _ : S ↦ c) x) = _
    rw [D.expect_sub, D.expect_const]
  have hc : (P.expect v - Q.expect v) - (R.expect v - T.expect v) =
      (P.expect f - Q.expect f) - (R.expect f - T.expect f) := by
    rw [shift, shift, shift, shift]
    ring
  rw [hc]
  unfold errorDistance
  rw [show (∑ x, |(P.pmf x - Q.pmf x) - (R.pmf x - T.pmf x)|) / 2 * (u - l) =
      (∑ x, |(P.pmf x - Q.pmf x) - (R.pmf x - T.pmf x)|) * ((u - l) / 2) by ring]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hf : |f x| ≤ (u - l) / 2 := by
    dsimp only [f, c]
    exact abs_le.mpr ⟨by linarith [(hv x).1], by linarith [(hv x).2]⟩
  rw [← sub_mul, ← sub_mul, ← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _))

/-- Uniform row TV radius ρ implies signed error diameter at most 2ρ. -/
theorem diameter_of_tv (P Q R T : FinDist S) {ρ : ℝ}
    (hp : (∑ x, |P.pmf x - Q.pmf x|) / 2 ≤ ρ)
    (hr : (∑ x, |R.pmf x - T.pmf x|) / 2 ≤ ρ) :
    errorDistance P Q R T ≤ 2 * ρ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦
    abs_sub (P.pmf x - Q.pmf x) (R.pmf x - T.pmf x))
  rw [Finset.sum_add_distrib] at h
  unfold errorDistance
  linarith only [h, hp, hr]

/-- A computable certificate with common rewards, nominal rows Q and true rows P.
Use the diameter of the signed errors, or twice the uniform TV radius. -/
theorem action_of_error_diameter (β : ℝ≥0) (hβ : β < 1)
    (F : S → Finset A) (P Q : S → A → FinDist S) (r : S → A → ℝ)
    (v m w : S → ℝ) {δ d l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u)
    (hd : ∀ i j a b, a ∈ F i → b ∈ F j →
      errorDistance (P j b) (Q j b) (P i a) (Q i a) ≤ d)
    (hm : ∀ i, (∃ a ∈ F i, m i = r i a + (β : ℝ) * (Q i a).expect v) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (Q i a).expect v ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, (P s a = P s b ∧ r s b ≤ r s a) ∨
      (β : ℝ) * (d * (u - l)) + (β : ℝ) * ((δ + (β : ℝ) * (d * (u - l))) /
        (1 - (β : ℝ))) ≤ (r s a + (β : ℝ) * (Q s a).expect v) -
        (r s b + (β : ℝ) * (Q s b).expect v)) :
    w s = r s a + (β : ℝ) * (P s a).expect w := by
  refine stochastic_action_of_gap β hβ F P r (fun i c ↦ r i c + (β : ℝ) * (Q i c).expect v)
    v m w (ε := (β : ℝ) * (d * (u - l))) hm hw hr ?_ s ha hg
  intro i j c b hc hb
  have h := (error_spread (P j b) (Q j b) (P i c) (Q i c) v hv).trans
    (mul_le_mul_of_nonneg_right (hd i j c b hc hb) (sub_nonneg.mpr ((hv s).1.trans (hv s).2)))
  linarith only [mul_le_mul_of_nonneg_left h β.coe_nonneg]

#print axioms error_spread
#print axioms diameter_of_tv
#print axioms action_of_error_diameter

/-- The row TV rule only uses observable nominal gaps against distinct rivals. -/
theorem action_of_tv (β : ℝ≥0) (hβ : β < 1)
    (F : S → Finset A) (P Q : S → A → FinDist S) (r : S → A → ℝ)
    (v m w : S → ℝ) {δ ρ l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u)
    (htv : ∀ i a, a ∈ F i →
      (∑ x, |(P i a).pmf x - (Q i a).pmf x|) / 2 ≤ ρ)
    (hm : ∀ i, (∃ a ∈ F i, m i = r i a + (β : ℝ) * (Q i a).expect v) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (Q i a).expect v ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, b ≠ a →
      (β : ℝ) * (δ + 2 * ρ * (u - l)) / (1 - (β : ℝ)) ≤ (r s a + (β : ℝ) * (Q s a).expect v) -
        (r s b + (β : ℝ) * (Q s b).expect v)) :
    w s = r s a + (β : ℝ) * (P s a).expect w := by
  refine action_of_error_diameter β hβ F P Q r v m w (d := 2 * ρ) hv ?_ hm hw hr s ha ?_
  · intro i j c b hc hb
    exact diameter_of_tv _ _ _ _ (htv j b hb) (htv i c hc)
  · intro b hb
    by_cases hba : b = a
    · subst b
      exact Or.inl ⟨rfl, le_rfl⟩
    right
    refine le_trans ?_ (hg b hb hba)
    have hp : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (show (β : ℝ) < 1 from hβ)
    apply le_of_eq
    apply (eq_div_iff hp.ne').2
    rw [add_mul, mul_assoc (β : ℝ) ((_ + _) / _) _, div_mul_cancel₀ _ hp.ne']
    ring

/-- Identical signed errors incur zero model penalty even when every row moves. -/
theorem common_error_zero (P Q R T : FinDist S)
    (h : ∀ x, P.pmf x - Q.pmf x = R.pmf x - T.pmf x) :
    errorDistance P Q R T = 0 := by
  unfold errorDistance
  simp only [h, sub_self, abs_zero, Finset.sum_const_zero, zero_div]

#print axioms action_of_tv
#print axioms common_error_zero

/-- Two opposite point-mass moves attain the factor two in the TV diameter bound
and the expectation spread bound together, already on two states. -/
theorem opposite_moves :
    let p := FinDist.pure true
    let q := FinDist.pure false
    let f := fun x : Bool ↦ if x then (1 : ℝ) else 0
    (∑ x, |p.pmf x - q.pmf x|) / 2 = 1 ∧
    (∑ x, |q.pmf x - p.pmf x|) / 2 = 1 ∧
    errorDistance p q q p = 2 ∧
    (p.expect f - q.expect f) - (q.expect f - p.expect f) = 2 := by
  norm_num [errorDistance, Fintype.sum_bool, FinDist.pure_pmf, FinDist.expect_pure]

#print axioms opposite_moves


/-- Total variation between finite transition laws. -/
noncomputable def rowTV (p q : FinDist S) : ℝ :=
  (∑ x, |p.pmf x - q.pmf x|) / 2

theorem rowTV_nonneg (p q : FinDist S) : 0 ≤ rowTV p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

/-- The pair's own TV controls its continuation error. -/
theorem rowTV_span (p q : FinDist S) (v w : S → ℝ) {l u : ℝ}
    (h : ∀ x, l ≤ v x - w x ∧ v x - w x ≤ u) :
    (p.expect v - p.expect w) - (q.expect v - q.expect w) ≤ rowTV p q * (u - l) := by
  have ht := error_spread p q q q (fun x ↦ v x - w x) h
  rw [p.expect_sub, q.expect_sub, sub_self, sub_zero] at ht
  have he : errorDistance p q q q = rowTV p q := by
    simp only [errorDistance, rowTV, sub_self, sub_zero]
  rwa [he] at ht

/-- A global mixing bound controls propagation. Each rival pays only its local row TV.
The gain g cancels, allowing the average reward equation at unit discount. -/
theorem mixing_action (β : ℝ≥0) {κ : ℝ} (hκ : (β : ℝ) * κ < 1)
    (F : S → Finset A) (P : S → A → FinDist S) (r q : S → A → ℝ)
    (v m w : S → ℝ) (g : ℝ) {δ ε : ℝ}
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ)
    (hm : ∀ i, (∃ a ∈ F i, m i = q i a) ∧ ∀ a ∈ F i, q i a ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i + g = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i + g)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (he : ∀ i j a b, a ∈ F i → b ∈ F j →
      (r j b + (β : ℝ) * (P j b).expect v - q j b) -
      (r i a + (β : ℝ) * (P i a).expect v - q i a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, b ≠ a →
      ε + (β : ℝ) * rowTV (P s a) (P s b) * ((δ + ε) / (1 - (β : ℝ) * κ)) ≤
        q s a - q s b) :
    w s + g = r s a + (β : ℝ) * (P s a).expect w := by
  let e := fun p : S × S ↦ (v p.1 - w p.1) - (v p.2 - w p.2)
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ e
    ⟨(s, s), Finset.mem_univ _⟩
  have hext (x : S) : v j - w j ≤ v x - w x ∧ v x - w x ≤ v i - w i := by
    have hx := hmax (x, j) (Finset.mem_univ _)
    have hy := hmax (i, x) (Finset.mem_univ _)
    dsimp only [e] at hx hy
    constructor <;> linarith only [hx, hy]
  have hn : 0 ≤ e (i, j) := sub_nonneg.mpr (hext i).1
  have bound (p t : FinDist S) :
      (β : ℝ) * ((p.expect v - p.expect w) - (t.expect v - t.expect w)) ≤
        (β : ℝ) * rowTV p t * e (i, j) := by
    rw [mul_assoc (β : ℝ) (rowTV p t)]
    exact mul_le_mul_of_nonneg_left (rowTV_span p t v w hext) β.coe_nonneg
  have hs : e (i, j) ≤ (δ + ε) / (1 - (β : ℝ) * κ) := by
    obtain ⟨c, hc, hci⟩ := (hm i).1
    obtain ⟨d, hd, hdj⟩ := (hw j).1
    have h := (bound (P i c) (P j d)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmix i j c d hc hd) β.coe_nonneg) hn)
    apply (le_div_iff₀ (sub_pos.mpr hκ)).2
    dsimp only [e] at h ⊢
    linarith only [h, hr i j, he i j c d hc hd, hci, hdj, (hw i).2 c hc, (hm j).2 d hd]
  refine le_antisymm ?_ ((hw s).2 a ha)
  obtain ⟨b, hb, hsb⟩ := (hw s).1
  by_cases hba : b = a
  · exact le_of_eq (hba ▸ hsb)
  have h := (bound (P s a) (P s b)).trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg β.coe_nonneg (rowTV_nonneg _ _)))
  linarith only [h, hg b hb hba, he s s a b ha hb, hsb]

#print axioms rowTV_nonneg
#print axioms rowTV_span
#print axioms mixing_action

/-- Transport a nominal row distance using the signed error diameter. -/
theorem rowTV_transport (p q r t : FinDist S) :
    rowTV p r ≤ rowTV q t + errorDistance p q r t := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦
    show |p.pmf x - r.pmf x| ≤ |q.pmf x - t.pmf x| +
      |(p.pmf x - q.pmf x) - (r.pmf x - t.pmf x)| from by
        have he : p.pmf x - r.pmf x = q.pmf x - t.pmf x +
            ((p.pmf x - q.pmf x) - (r.pmf x - t.pmf x)) := by ring
        rw [he]
        exact abs_add_le _ _)
  rw [Finset.sum_add_distrib] at h
  unfold rowTV errorDistance
  linarith only [h]

/-- A nominal-only gap check. The same diameter d controls both the model error
and the possible increase in row TV. The witness w and gain g occur only in the
Bellman equation and the conclusion. For a uniform TV radius ρ take d = 2ρ. -/
theorem nominal_mixing_action (β : ℝ≥0) {κ d : ℝ} (hκ : (β : ℝ) * (κ + d) < 1)
    (F : S → Finset A) (P Q : S → A → FinDist S) (r : S → A → ℝ)
    (v m w : S → ℝ) (g : ℝ) {δ l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (Q i a) (Q j b) ≤ κ)
    (hd : ∀ i j a b, a ∈ F i → b ∈ F j →
      errorDistance (P i a) (Q i a) (P j b) (Q j b) ≤ d)
    (hm : ∀ i, (∃ a ∈ F i, m i = r i a + (β : ℝ) * (Q i a).expect v) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (Q i a).expect v ≤ m i)
    (hw : ∀ i, (∃ a ∈ F i, w i + g = r i a + (β : ℝ) * (P i a).expect w) ∧
      ∀ a ∈ F i, r i a + (β : ℝ) * (P i a).expect w ≤ w i + g)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, b ≠ a →
      (β : ℝ) * (d * (u - l)) + (β : ℝ) * (rowTV (Q s a) (Q s b) + d) *
        ((δ + (β : ℝ) * (d * (u - l))) / (1 - (β : ℝ) * (κ + d))) ≤
      (r s a + (β : ℝ) * (Q s a).expect v) - (r s b + (β : ℝ) * (Q s b).expect v)) :
    w s + g = r s a + (β : ℝ) * (P s a).expect w := by
  have transport (i j : S) (c b : A) (hc : c ∈ F i) (hb : b ∈ F j) :
      rowTV (P i c) (P j b) ≤ rowTV (Q i c) (Q j b) + d :=
    (rowTV_transport _ (Q i c) _ (Q j b)).trans (add_le_add le_rfl (hd i j c b hc hb))
  have hu := sub_nonneg.mpr ((hv s).1.trans (hv s).2)
  refine mixing_action β hκ F P r (fun i c ↦ r i c + (β : ℝ) * (Q i c).expect v)
    v m w g (ε := (β : ℝ) * (d * (u - l))) ?_ hm hw hr ?_ s ha ?_
  · intro i j c b hc hb
    exact (transport i j c b hc hb).trans (add_le_add (hmix i j c b hc hb) le_rfl)
  · intro i j c b hc hb
    have h := (error_spread (P j b) (Q j b) (P i c) (Q i c) v hv).trans
      (mul_le_mul_of_nonneg_right (hd j i b c hb hc) hu)
    linarith only [mul_le_mul_of_nonneg_left h β.coe_nonneg]
  · intro b hb hba
    have hn : 0 ≤ d := by
      refine le_trans ?_ (hd s s a a ha ha)
      unfold errorDistance
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
    have hδ : 0 ≤ δ := by linarith only [hr s s]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (transport s s a b ha hb) β.coe_nonneg)
      (div_nonneg (add_nonneg hδ (mul_nonneg β.coe_nonneg (mul_nonneg hn hu)))
        (sub_pos.mpr hκ).le))) (hg b hb hba)

#print axioms rowTV_transport
#print axioms nominal_mixing_action

end RobustBellman
