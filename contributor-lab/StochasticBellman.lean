/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.DynamicProgramming.Bellman
import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Basic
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

theorem mixing_span (hβ : β < 1) (v : S → ℝ) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hk : κ ≤ 1)
    (hr : ∀ i j, residual M β v i - residual M β v j ≤ δ)
    (mix : ∀ i j, i ≠ j → ∀ a ∈ M.menu i, ∀ b ∈ M.menu j,
      tv (M.row i a) (M.row j b) ≤ κ)
    (x y : S) :
    (v x - V M β hβ x) - (v y - V M β hβ y) ≤ δ / (1 - (β : ℝ) * κ) := by
  have hp : 0 < 1 - (β : ℝ) * κ :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg hk)
      (show (β : ℝ) < 1 from hβ))
  have hd := div_nonneg hδ hp.le
  refine local_span M β hβ v hd ?_ x y
  intro i j hij
  obtain ⟨a, ha, he⟩ := attained M β v i
  refine ⟨a, ha, ?_⟩
  intro b hb
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mix i j hij a ha b hb) β.coe_nonneg) hd
  unfold slack
  linarith only [he, hr i j, le_T M β v j hb, ht, div_mul_cancel₀ δ hp.ne']

def gap (v : S → ℝ) (s : S) (a b : A) := score M β v s a - score M β v s b

theorem gap_loss (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) (s : S) (a b : A) :
    gap M β v s a b - gap M β w s a b ≤ (β : ℝ) * tv (M.row s a) (M.row s b) * d := by
  have ht := tv_span (M.row s a) (M.row s b) (fun i => v i - w i) h
  rw [FinDist.expect_sub, FinDist.expect_sub] at ht
  unfold gap score
  linarith only [mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/-- The TV between the candidate and its rival controls the numerator.
Only rows in distinct states enter the denominator. -/
theorem sharp_tv (hβ : β < 1) (v : S → ℝ) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hk : κ ≤ 1)
    (hr : ∀ i j, residual M β v i - residual M β v j ≤ δ)
    (mix : ∀ i j, i ≠ j → ∀ a ∈ M.menu i, ∀ b ∈ M.menu j,
      tv (M.row i a) (M.row j b) ≤ κ)
    (s : S) (a b : A) :
    |gap M β v s a b - gap M β (V M β hβ) s a b| ≤
      (β : ℝ) * tv (M.row s a) (M.row s b) * (δ / (1 - (β : ℝ) * κ)) := by
  have h := mixing_span M β hβ v hδ hk hr mix
  refine abs_le.mpr ⟨?_, gap_loss M β v _ h s a b⟩
  have rev := gap_loss M β (V M β hβ) v (d := δ / (1 - (β : ℝ) * κ))
    (fun i j => by linarith only [h j i]) s a b
  linarith only [rev]

theorem tv_certificate (hβ : β < 1) (v : S → ℝ) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hk : κ ≤ 1)
    (hr : ∀ i j, residual M β v i - residual M β v j ≤ δ)
    (mix : ∀ i j, i ≠ j → ∀ a ∈ M.menu i, ∀ b ∈ M.menu j,
      tv (M.row i a) (M.row j b) ≤ κ)
    (s : S) {a : A} (ha : a ∈ M.menu s)
    (hg : ∀ b ∈ M.menu s, (β : ℝ) * tv (M.row s a) (M.row s b) *
      (δ / (1 - (β : ℝ) * κ)) ≤ gap M β v s a b) :
    V M β hβ s = score M β (V M β hβ) s a := by
  have hl := le_T M β (V M β hβ) s ha
  obtain ⟨b, hb, he⟩ := attained M β (V M β hβ) s
  rw [fixed] at hl he
  have h := (abs_le.mp (sharp_tv M β hβ v hδ hk hr mix s a b)).2.trans (hg b hb)
  unfold gap at h
  linarith only [h, he, hl]

/- The extremal family. At the high state stay with probability k or q.
Low is absorbing. All rewards vanish. The true scores tie, but the
approximation assigns a positive advantage when k > q and β > 0. -/
abbrev Prob := Set.Icc (0 : ℝ) 1

def coin (p : Prob) : FinDist Bool :=
  ⟨fun x => if x then p.val else 1 - p.val,
    by
      constructor
      · intro x
        cases x
        · exact sub_nonneg.mpr p.property.2
        · exact p.property.1
      · simp⟩

def zeroProb : Prob := ⟨0, le_rfl, zero_le_one⟩

def high : Bool → ℝ := fun x => if x then 1 else 0

def two (k q : Prob) : Model Bool Bool where
  menu := fun _ => Finset.univ
  available := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun _ _ => 0
  row := fun x a => coin (if x then (if a then k else q) else zeroProb)

theorem tv_coin (p q : Prob) : tv (coin p) (coin q) = |p.val - q.val| := by
  simp only [tv, Fintype.sum_bool, FinDist.pmf, coin, ite_true, Bool.false_eq_true, ite_false]
  rw [show 1 - p.val - (1 - q.val) = -(p.val - q.val) by ring, abs_neg]
  ring

theorem coin_high (p : Prob) : (coin p).expect high = p.val := by
  simp [FinDist.expect_eq_sum, FinDist.pmf, coin, high]

theorem two_mixes (k q : Prob) (hq : q.val ≤ k.val) :
    ∀ i j, i ≠ j → ∀ a ∈ (two k q).menu i, ∀ b ∈ (two k q).menu j,
      tv ((two k q).row i a) ((two k q).row j b) ≤ k.val := by
  intro i j hij a _ b _
  cases i <;> cases j <;> first
    | exact (hij rfl).elim
    | cases a <;> cases b <;>
        simp [two, tv_coin, zeroProb, abs_of_nonneg k.property.1, abs_of_nonneg q.property.1, hq]

theorem two_residual (k q : Prob) (hq : q.val ≤ k.val) (i : Bool) :
    residual (two k q) β high i = if i then 1 - (β : ℝ) * k.val else 0 := by
  have he : T (two k q) β high i = score (two k q) β high i true := by
    refine le_antisymm (Finset.sup'_le _ _ ?_) (le_T _ _ _ _ (Finset.mem_univ _))
    intro a _
    cases i <;> cases a <;> simp [score, two, coin_high, mul_le_mul_of_nonneg_left hq β.coe_nonneg]
  unfold residual
  rw [he]
  cases i <;> simp [score, two, coin_high, high, zeroProb]

theorem two_zero (hβ : β < 1) (k q : Prob) : V (two k q) β hβ = 0 := by
  have h : T (two k q) β 0 = 0 := by
    funext i
    obtain ⟨a, _, he⟩ := attained (two k q) β 0 i
    rw [he]
    change score _ _ (fun _ => 0) _ _ = (0 : ℝ)
    rw [score, FinDist.expect_const]
    simp [two]
  exact ((contracts (two k q) β hβ).fixedPoint_unique h).symm

/-- Simultaneous equality in numerator and denominator for all 0 ≤ q ≤ k ≤ 1.
The observed gap is exactly the certificate threshold and the true gap is zero. -/
theorem sharp_family (hβ : β < 1) (k q : Prob) (hq : q.val ≤ k.val) :
    let D := two k q
    let δ := 1 - (β : ℝ) * k.val
    (∀ i j, residual D β high i - residual D β high j ≤ δ) ∧
    (∀ i j, i ≠ j → ∀ a ∈ D.menu i, ∀ b ∈ D.menu j, tv (D.row i a) (D.row j b) ≤ k.val) ∧
    tv (D.row true true) (D.row true false) = k.val - q.val ∧
    gap D β high true true false =
      (β : ℝ) * tv (D.row true true) (D.row true false) * (δ / (1 - (β : ℝ) * k.val)) ∧
    gap D β (V D β hβ) true true false = 0 := by
  dsimp only
  have hp : 0 < 1 - (β : ℝ) * k.val := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg k.property.2)
      (show (β : ℝ) < 1 from hβ))
  have ht : tv ((two k q).row true true) ((two k q).row true false) = k.val - q.val :=
    (tv_coin k q).trans (abs_of_nonneg (sub_nonneg.mpr hq))
  refine ⟨?_, two_mixes k q hq, ht, ?_, ?_⟩
  · intro i j
    rw [two_residual β k q hq, two_residual β k q hq]
    cases i <;> cases j <;> simp <;> linarith
  · rw [ht, div_self hp.ne']
    simp [gap, score, two, coin_high, mul_sub]
  · rw [two_zero]
    simp [gap, score, two, FinDist.expect_eq_sum]

/- Exact signed pair bounds. No metric, positivity or symmetry is required.
This uses a product coupling, so the test needs only iterated FinDist expectations. -/
def liftPair (p q : FinDist S) (d : S → S → ℝ) :=
  p.expect fun x => q.expect (d x)

def difference (f : S → ℝ) (x y : S) := f x - f y

theorem lift_difference (p q : FinDist S) (f : S → ℝ) :
    liftPair p q (difference f) = p.expect f - q.expect f := by
  have he (x : S) : q.expect (difference f x) = f x - q.expect f := by
    change q.expect (fun y => (fun _ : S => f x) y - f y) = _
    rw [FinDist.expect_sub, FinDist.expect_const]
  unfold liftPair
  simp only [he]
  change p.expect (fun x => f x - (fun _ : S => q.expect f) x) = _
  rw [FinDist.expect_sub, FinDist.expect_const]

theorem lift_upper (p q : FinDist S) (d f : S → S → ℝ) (c : ℝ)
    (h : ∀ i j, f i j ≤ c + d i j) :
    liftPair p q f ≤ c + liftPair p q d := by
  unfold liftPair
  rw [← p.expect_const_add]
  apply FinDist.expect_mono
  intro i
  rw [← q.expect_const_add]
  exact q.expect_mono _ _ (h i)

def Envelope (v : S → ℝ) (d : S → S → ℝ) : Prop :=
  ∀ i j, ∃ a ∈ M.menu i, ∀ b ∈ M.menu j,
    (v i - score M β v i a) - (v j - score M β v j b) +
      (β : ℝ) * liftPair (M.row i a) (M.row j b) d ≤ d i j

/-- Maximum principle on ordered pairs. The right side of the test uses no V. -/
theorem envelope_bound (hβ : β < 1) (v : S → ℝ) {d : S → S → ℝ}
    (hd : Envelope M β v d) (x y : S) :
    difference (v - V M β hβ) x y ≤ d x y := by
  let w := V M β hβ
  let f := difference (v - w)
  let excess := fun p : S × S => f p.1 p.2 - d p.1 p.2
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ excess
    ⟨(x,y), Finset.mem_univ _⟩
  apply sub_nonpos.mp
  refine (hm (x,y) (Finset.mem_univ _)).trans ?_
  obtain ⟨a, ha, ht⟩ := hd i j
  obtain ⟨b, hb, hj⟩ := attained M β w j
  have hi := le_T M β w i ha
  have hw : T M β w = w := fixed M β hβ
  rw [hw] at hj hi
  have hl := lift_upper (M.row i a) (M.row j b) d f (excess (i,j))
    (fun k l => sub_le_iff_le_add.mp (hm (k,l) (Finset.mem_univ _)))
  have hu := ht b hb
  unfold f at hl
  rw [lift_difference] at hl
  change (M.row i a).expect (fun t => v t - w t) -
    (M.row j b).expect (fun t => v t - w t) ≤ _ at hl
  rw [FinDist.expect_sub, FinDist.expect_sub] at hl
  have hp := sub_pos.mpr (show (β : ℝ) < 1 from hβ)
  apply le_of_mul_le_mul_left _ hp
  have he := mul_le_mul_of_nonneg_left hl β.coe_nonneg
  dsimp only [excess, f, difference, Pi.sub_apply] at he ⊢
  unfold score at hi hj hu
  linarith only [he, hi, hj, hu]

theorem exact_envelope (hβ : β < 1) (v : S → ℝ) :
    Envelope M β v (difference (v - V M β hβ)) := by
  intro i j
  obtain ⟨a, ha, hi⟩ := attained M β (V M β hβ) i
  rw [fixed] at hi
  refine ⟨a, ha, ?_⟩
  intro b hb
  have hj := le_T M β (V M β hβ) j hb
  rw [fixed] at hj
  rw [lift_difference]
  change _ + (β : ℝ) * ((M.row i a).expect (fun t => v t - V M β hβ t) -
      (M.row j b).expect (fun t => v t - V M β hβ t)) ≤ _
  rw [FinDist.expect_sub, FinDist.expect_sub]
  dsimp only [score, difference, Pi.sub_apply] at hi hj ⊢
  linarith only [hi, hj]

theorem gap_identity (v w : S → ℝ) (s : S) (a b : A) :
    gap M β v s a b - gap M β w s a b =
      (β : ℝ) * liftPair (M.row s a) (M.row s b) (difference (v - w)) := by
  rw [lift_difference]
  change _ = (β : ℝ) * ((M.row s a).expect (fun t => v t - w t) -
    (M.row s b).expect (fun t => v t - w t))
  rw [FinDist.expect_sub, FinDist.expect_sub]
  unfold gap score
  ring

/-- Exact simultaneous certification of arbitrary margins. One table suffices
for all comparisons. Checking it uses only finite inequalities at v. -/
theorem margins_iff (hβ : β < 1) (v : S → ℝ) (target : S → A → A → ℝ) :
    (∀ s a b, target s a b ≤ gap M β (V M β hβ) s a b) ↔
    ∃ d : S → S → ℝ, Envelope M β v d ∧ ∀ s a b,
      target s a b + (β : ℝ) * liftPair (M.row s a) (M.row s b) d ≤ gap M β v s a b := by
  constructor
  · intro h
    refine ⟨_, exact_envelope M β hβ v, ?_⟩
    intro s a b
    rw [← gap_identity]
    linarith only [h s a b]
  · rintro ⟨d, hd, hg⟩ s a b
    have ht := lift_upper (M.row s a) (M.row s b) d (difference (v - V M β hβ)) 0
      (fun i j => by rw [zero_add]; exact envelope_bound M β hβ v hd i j)
    rw [zero_add] at ht
    have hh := mul_le_mul_of_nonneg_left ht β.coe_nonneg
    rw [← gap_identity] at hh
    linarith only [hh, hg s a b]

/- Passing to discount one by iterating the anchored Bellman operator. -/
def Mix (k : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ M.menu i, ∀ b ∈ M.menu j,
    tv (M.row i a) (M.row j b) ≤ k

def anchor (o : S) (v : S → ℝ) (i : S) := T M 1 v i - T M 1 v o

theorem span_step {k : ℝ} (hk : 0 ≤ k) (mix : Mix M k)
    (v w : S → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) (i j : S) :
    (T M 1 v i - T M 1 w i) - (T M 1 v j - T M 1 w j) ≤ k * d := by
  by_cases hij : i = j
  · rw [hij, sub_self]
    exact mul_nonneg hk hd
  obtain ⟨a, ha, hi⟩ := attained M 1 v i
  obtain ⟨b, hb, hj⟩ := attained M 1 w j
  have ha' := le_T M 1 w i ha
  have hb' := le_T M 1 v j hb
  have ht := (tv_span (M.row i a) (M.row j b) (fun t => v t - w t) h).trans
    (mul_le_mul_of_nonneg_right (mix i j hij a ha b hb) hd)
  rw [FinDist.expect_sub, FinDist.expect_sub] at ht
  simp only [score, NNReal.coe_one, one_mul] at hi hj ha' hb'
  linarith only [ht, hi, hj, ha', hb']

theorem anchor_power (o : S) {k : ℝ} (hk : 0 ≤ k) (mix : Mix M k)
    (v w : S → ℝ) (n : ℕ) (i j : S) :
    ((anchor M o)^[n] v i - (anchor M o)^[n] w i) -
    ((anchor M o)^[n] v j - (anchor M o)^[n] w j) ≤ k ^ n * (2 * ‖v - w‖) := by
  induction n generalizing i j with
  | zero =>
    have h (s : S) := norm_le_pi_norm (v - w) s
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    linarith only [(h i).2, (h j).1]
  | succ n ih =>
    have hh := span_step M hk mix _ _ (mul_nonneg (pow_nonneg hk n)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (v - w)))) ih i j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    unfold anchor at hh ⊢
    linarith only [hh]

/-- Existence of the average-reward optimality equation, even when distinct
rows overlap pairwise but have no global minorizing distribution. -/
theorem bias_exists (o : S) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (mix : Mix M k) :
    ∃ w : S → ℝ, ∃ g : ℝ, ∀ i, T M 1 w i = w i + g := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hk1
  let K : ℝ≥0 := ⟨k ^ (n+1) * 2, mul_nonneg (pow_nonneg hk _) (by norm_num)⟩
  have hK : K < 1 := by
    change k ^ (n+1) * 2 < (1 : ℝ)
    rw [pow_succ]
    linarith only [hn, mul_le_of_le_one_right (pow_nonneg hk n) hk1.le]
  have hc : ContractingWith K ((anchor M o)^[n+1]) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
      (mul_nonneg K.coe_nonneg (norm_nonneg _))]
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hz (u : S → ℝ) : (anchor M o)^[n+1] u o = 0 := by
      rw [Function.iterate_succ_apply']
      exact sub_self _
    have h := anchor_power M o hk mix v w (n+1) s o
    have h' := anchor_power M o hk mix v w (n+1) o s
    rw [hz, hz] at h h'
    rw [show (K : ℝ) = k ^ (n+1) * 2 from rfl]
    constructor <;> linarith only [h, h']
  let w := ContractingWith.fixedPoint _ hc
  have hw : anchor M o w = w := hc.isFixedPt_fixedPoint_iterate
  refine ⟨w, T M 1 w o, fun i => ?_⟩
  exact sub_eq_iff_eq_add.mp (congrFun hw i)

/- One approximate continuation table, a continuum of discounts.
The endpoint tests below are affine after multiplying by 1 - βk. -/
def defect (v : S → ℝ) (t : ℝ) (i : S) := v i - t * T M 1 v i

theorem bridge_span {k : ℝ} (hk : 0 ≤ k) (mix : Mix M k)
    (v w : S → ℝ) (g : ℝ) (sol : ∀ i, T M β w i = w i + g)
    (hc : (β : ℝ) * k < 1) {d : ℝ}
    (test : ∀ i j, defect M v β i - defect M v β j ≤ d)
    (x y : S) :
    (v x - (β : ℝ) * w x) - (v y - (β : ℝ) * w y) ≤ d / (1 - (β : ℝ) * k) := by
  let z := fun i => (β : ℝ) * w i
  have hT (i : S) : T M 1 z i = w i + g := by
    rw [← sol]
    have h : score M 1 z i = score M β w i := by
      funext a
      have hh : (M.row i a).expect z = (β : ℝ) * (M.row i a).expect w :=
        (M.row i a).expect_smul (β : ℝ) w
      simp only [score, NNReal.coe_one, one_mul, hh]
    unfold T
    rw [h]
  let f := fun p : S × S => (v p.1 - z p.1) - (v p.2 - z p.2)
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(x,y), Finset.mem_univ _⟩
  refine (hm (x,y) (Finset.mem_univ _)).trans ?_
  have hpos : 0 ≤ f (i,j) := by
    simpa only [f, sub_self] using hm (i,i) (Finset.mem_univ _)
  have ht := span_step M hk mix v z hpos (fun r s => hm (r,s) (Finset.mem_univ _)) i j
  rw [hT, hT] at ht
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  have hh := mul_le_mul_of_nonneg_left ht β.coe_nonneg
  have he := test i j
  unfold defect at he
  dsimp only [f, z] at hh ⊢
  linarith only [he, hh]

theorem bridge_gap {k : ℝ} (hk : 0 ≤ k) (mix : Mix M k)
    (v w : S → ℝ) (g : ℝ) (sol : ∀ i, T M β w i = w i + g)
    (hc : (β : ℝ) * k < 1) (s : S) (a b : A) (m : ℝ)
    (test : ∀ i j, tv (M.row s a) (M.row s b) *
      (defect M v β i - defect M v β j) ≤
      (1 - (β : ℝ) * k) * (gap M 1 v s a b - m)) :
    m ≤ gap M β w s a b := by
  let f := fun p : S × S => defect M v β p.1 - defect M v β p.2
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(s,s), Finset.mem_univ _⟩
  have hb := bridge_span M β hk mix v w g sol hc (d := f (i,j))
    (fun r t => hm (r,t) (Finset.mem_univ _))
  let z := fun i => (β : ℝ) * w i
  have hscore (c : A) : score M 1 z s c = score M β w s c := by
    have hh : (M.row s c).expect z = (β : ℝ) * (M.row s c).expect w :=
      (M.row s c).expect_smul (β : ℝ) w
    simp only [score, NNReal.coe_one, one_mul, hh]
  have hg := gap_loss M 1 v z hb s a b
  have he : gap M 1 z s a b = gap M β w s a b := by rw [gap, hscore, hscore, gap]
  rw [he, NNReal.coe_one, one_mul, ← mul_div_assoc] at hg
  have h := (le_div_iff₀ (sub_pos.mpr hc)).mp hg
  dsimp only [f] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
  linarith only [h, test i j]

def Test (v : S → ℝ) (k t : ℝ) (s : S) (a b : A) (m : ℝ) : Prop :=
  ∀ i j, tv (M.row s a) (M.row s b) * (defect M v t i - defect M v t j) ≤
    (1 - t * k) * (gap M 1 v s a b - m)

theorem interpolate (v : S → ℝ) {k l t : ℝ} (hl : l < 1) (hlt : l ≤ t) (ht : t ≤ 1)
    (s : S) (a b : A) (m : ℝ) (lo : Test M v k l s a b m) (hi : Test M v k 1 s a b m) :
    Test M v k t s a b m := by
  intro i j
  have h := mul_le_mul_of_nonneg_left (lo i j) (sub_nonneg.mpr ht)
  have h' := mul_le_mul_of_nonneg_left (hi i j) (sub_nonneg.mpr hlt)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  unfold defect at h h' ⊢
  linarith only [h, h']

/-- Two endpoint checks certify a margin simultaneously for every discounted
fixed point in the interval and for a solution at discount one. -/
theorem interval_certificate (o : S) {k l : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : Mix M k) (hl : l < 1)
    (v : S → ℝ) (s : S) (a b : A) (m : ℝ)
    (lo : Test M v k l s a b m) (hi : Test M v k 1 s a b m) :
    (∀ t : ℝ≥0, l ≤ (t : ℝ) → ∀ ht : t < 1, m ≤ gap M t (V M t ht) s a b) ∧
    (∃ w : S → ℝ, ∃ g : ℝ, (∀ i, T M 1 w i = w i + g) ∧ m ≤ gap M 1 w s a b) := by
  constructor
  · intro t hlt ht
    have ht' : (t : ℝ) < 1 := ht
    exact bridge_gap M t hk mix v (V M t ht) 0
      (by intro i; rw [fixed, add_zero])
      (lt_of_le_of_lt (mul_le_of_le_one_left hk ht'.le) hk1) s a b m
      (interpolate M v hl hlt ht'.le s a b m lo hi)
  · obtain ⟨w,g,hw⟩ := bias_exists M o hk hk1 mix
    exact ⟨w,g,hw,bridge_gap M 1 hk mix v w g hw
      (by rw [NNReal.coe_one, one_mul]; exact hk1) s a b m hi⟩

/- Finite-horizon consequences. The benchmark reoptimizes at every horizon.
The competitor π uses one stationary action forever. -/
def play (π : S → A) (v : S → ℝ) (s : S) := score M β v s (π s)

theorem cross_expect (p q : FinDist S) (f g : S → ℝ) {D : ℝ}
    (h : ∀ i j, f i - g j ≤ D) : p.expect f - q.expect g ≤ D := by
  apply sub_le_iff_le_add.mpr
  rw [← p.expect_const (D + q.expect g)]
  apply FinDist.expect_mono
  intro i
  have hh := q.expect_mono (fun _ => f i) (fun j => D + g j)
    (fun j => sub_le_iff_le_add.mp (h i j))
  rwa [q.expect_const, q.expect_const_add] at hh

theorem horizon_regret (π : S → A) (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, T M β w i = w i + g)
    (opt : ∀ i, play M β π w i = w i + g)
    (span : ∀ i j, w i - w j ≤ D) (n : ℕ) (s : S) :
    (T M β)^[n] 0 s - (play M β π)^[n] 0 s ≤ (β : ℝ) ^ n * D := by
  have bound (m : ℕ) (i j : S) :
      ((T M β)^[m] 0 i - w i) - ((play M β π)^[m] 0 j - w j) ≤ (β : ℝ) ^ m * D := by
    induction m generalizing i j with
    | zero =>
      simp only [Function.iterate_zero_apply, Pi.zero_apply, pow_zero, one_mul]
      linarith only [span j i]
    | succ m ih =>
      let u := (T M β)^[m] 0
      let z := (play M β π)^[m] 0
      obtain ⟨a,ha,he⟩ := attained M β u i
      have hi := le_T M β w i ha
      rw [sol] at hi
      have hj := opt j
      have ht := cross_expect (M.row i a) (M.row j (π j))
        (fun x => u x - w x) (fun y => z y - w y) ih
      rw [FinDist.expect_sub, FinDist.expect_sub] at ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      change (T M β u i - w i) - (play M β π z j - w j) ≤ _
      rw [he]
      dsimp only [play, score] at hi hj ⊢
      linarith only [hi, hj, mul_le_mul_of_nonneg_left ht β.coe_nonneg]
  linarith only [bound n s s]

theorem bias_span {k R : ℝ} (mix : Mix M k) (hc : (β : ℝ) * k < 1)
    (hr : ∀ i j, T M 0 0 i - T M 0 0 j ≤ R)
    (w : S → ℝ) (g : ℝ) (sol : ∀ i, T M β w i = w i + g) (x y : S) :
    w x - w y ≤ R / (1 - (β : ℝ) * k) := by
  let f := fun p : S × S => w p.1 - w p.2
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(x,y), Finset.mem_univ _⟩
  refine (hm (x,y) (Finset.mem_univ _)).trans ?_
  change w i - w j ≤ _
  by_cases hij : i = j
  · rw [hij, sub_self]
    exact div_nonneg (by simpa using hr i i) (sub_pos.mpr hc).le
  obtain ⟨a, ha, hi⟩ := attained M β w i
  obtain ⟨b, hb, hj⟩ := attained M 0 0 j
  have hia := le_T M 0 0 i ha
  have hjb := le_T M β w j hb
  rw [sol] at hi hjb
  have hp : 0 ≤ w i - w j := by simpa only [f, sub_self] using hm (i,i) (Finset.mem_univ _)
  have ht := (tv_span (M.row i a) (M.row j b) w (d := w i - w j)
    (fun r t => hm (r,t) (Finset.mem_univ _))).trans
    (mul_le_mul_of_nonneg_right (mix i j hij a ha b hb) hp)
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  simp only [score, NNReal.coe_zero, zero_mul, add_zero] at hi hj hia hjb
  linarith only [hr i j, hi, hj, hia, hjb, mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/-- Two endpoint tests, one feasible stationary policy, every horizon.
The benchmark is the optimal n-step value starting with zero terminal reward.
At β = 1 regret remains bounded independently of n. -/
theorem uniform_policy (o : S) {k l R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : Mix M k) (hl : l < 1)
    (hr : ∀ i j, T M 0 0 i - T M 0 0 j ≤ R)
    (v : S → ℝ) (π : S → A) (ha : ∀ s, π s ∈ M.menu s)
    (lo : ∀ s b, b ∈ M.menu s → Test M v k l s (π s) b 0)
    (hi : ∀ s b, b ∈ M.menu s → Test M v k 1 s (π s) b 0)
    (hlβ : l ≤ (β : ℝ)) (hb : β ≤ 1) :
    ∃ w : S → ℝ, ∃ g : ℝ, (∀ s, T M β w s = w s + g) ∧
      (∀ s, play M β π w s = w s + g) ∧
      ∀ n : ℕ, ∀ s, (T M β)^[n] 0 s - (play M β π)^[n] 0 s ≤
        (β : ℝ) ^ n * (R / (1 - (β : ℝ) * k)) := by
  have hc : (β : ℝ) * k < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_left hk (show (β : ℝ) ≤ 1 from hb)) hk1
  have ex : ∃ w : S → ℝ, ∃ g : ℝ, ∀ s, T M β w s = w s + g := by
    rcases hb.eq_or_lt with h | h
    · rw [h]
      exact bias_exists M o hk hk1 mix
    · exact ⟨V M β h, 0, by intro s; rw [fixed, add_zero]⟩
  obtain ⟨w, g, sol⟩ := ex
  have opt (s : S) : play M β π w s = w s + g := by
    rw [← sol]
    refine le_antisymm (le_T M β w s (ha s)) ?_
    obtain ⟨b, hb', he⟩ := attained M β w s
    rw [he]
    exact sub_nonneg.mp (bridge_gap M β hk mix v w g sol hc s (π s) b 0
      (interpolate M v hl hlβ (show (β : ℝ) ≤ 1 from hb) s (π s) b 0
        (lo s b hb') (hi s b hb')))
  exact ⟨w, g, sol, opt, horizon_regret M β π w g _ sol opt (bias_span M β mix hc hr w g sol)⟩

/- Harvest or continue. A productive asset pays 1 and survives with probability
one half if continued. Harvest pays 3/2 once. The exhausted state pays zero. -/
def half : Prob := ⟨1/2, by norm_num, by norm_num⟩

def asset : Model Bool Bool :=
  {two half zeroProb with
    reward := fun s a => if s then (if a then 1 else 3/2) else 0}

def keep : Bool → Bool := fun _ => true
def bias : Bool → ℝ := fun s => if s then 2 else 0

theorem asset_score (v : Bool → ℝ) (s a : Bool) :
    score asset β v s a =
      if s then
        (if a then 1 + (β : ℝ) * ((v true + v false) / 2)
        else 3/2 + (β : ℝ) * v false)
      else (β : ℝ) * v false := by
  cases s <;> cases a <;>
    norm_num [score, asset, two, FinDist.expect_eq_sum, FinDist.pmf, coin, zeroProb, half] <;> ring
  all_goals exact Or.inl trivial

theorem asset_backup (s : Bool) : T asset 1 bias s = bias s := by
  obtain ⟨a, _, ha⟩ := attained asset 1 bias s
  have ht := le_T asset 1 bias s (a := true) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, asset_score]
  cases s <;> cases a <;> norm_num [bias] at ht <;> norm_num [bias]

theorem asset_immediate (s : Bool) :
    T asset 0 0 s = if s then (3/2 : ℝ) else 0 := by
  obtain ⟨a, _, ha⟩ := attained asset 0 0 s
  have ht := le_T asset 0 0 s (a := false) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, asset_score]
  cases s <;> cases a <;> norm_num at ht <;> norm_num

theorem asset_test (t : ℝ) (ht : t = 2/3 ∨ t = 1) (s b : Bool) :
    Test asset bias (1/2) t s (keep s) b 0 := by
  intro i j
  simp only [defect, asset_backup, gap, asset_score]
  rcases ht with rfl | rfl <;> cases s <;> cases b <;> cases i <;> cases j <;>
    norm_num [asset, two, tv_coin, half, zeroProb, keep, bias]

/-- The cutoff certified by the endpoint test is exact, including the tie.
The right side requires a Bellman solution and the same policy at every horizon
with bounded regret, even at unit discount. -/
theorem asset_cutoff (hb : β ≤ 1) :
    2/3 ≤ (β : ℝ) ↔
    ∃ w : Bool → ℝ, ∃ g : ℝ, (∀ s, T asset β w s = w s + g) ∧
      (∀ s, play asset β keep w s = w s + g) ∧
      ∀ n : ℕ, ∀ s, (T asset β)^[n] 0 s - (play asset β keep)^[n] 0 s ≤
        (β : ℝ) ^ n * ((3/2) / (1 - (β : ℝ) * (1/2))) := by
  constructor
  · intro h
    have hm : Mix asset (1/2) := two_mixes half zeroProb (by norm_num [half, zeroProb])
    refine uniform_policy asset β false (k := 1/2) (l := 2/3) (R := 3/2)
      (by norm_num) (by norm_num) hm (by norm_num) ?_ bias keep
      (fun _ => Finset.mem_univ _) (fun s b _ => asset_test _ (.inl rfl) s b)
      (fun s b _ => asset_test _ (.inr rfl) s b) h hb
    intro i j
    rw [asset_immediate, asset_immediate]
    cases i <;> cases j <;> norm_num
  · rintro ⟨w,g,hs,hπ,_⟩
    have h0 := hπ false
    have h1 := hπ true
    have hh := le_T asset β w true (a := false) (Finset.mem_univ _)
    rw [hs] at hh
    simp only [play, keep, asset_score, ite_true, Bool.false_eq_true, ite_false] at h0 h1 hh
    have he : (3/2 : ℝ) ≤ w true - w false := by linarith only [h0, hh]
    have hp : 0 ≤ 1 - (β : ℝ) / 2 := by linarith only [show (β : ℝ) ≤ 1 from hb]
    linarith only [mul_le_mul_of_nonneg_left he hp, h0, h1]

theorem asset_tie :
    gap asset (2/3) (V asset (2/3) (by norm_num)) true true false = 0 := by
  let w : Bool → ℝ := fun s => if s then 3/2 else 0
  have hw : T asset (2/3) w = w := by
    funext s
    obtain ⟨a, _, ha⟩ := attained asset (2/3) w s
    rw [ha, asset_score]
    cases s <;> cases a <;> norm_num [w]
  have he : w = V asset (2/3) (by norm_num) :=
    (contracts asset (2/3) (by norm_num)).fixedPoint_unique hw
  rw [← he, gap, asset_score, asset_score]
  norm_num [w]

#print axioms tv_nonneg
#print axioms tv_le_one
#print axioms tv_span
#print axioms le_T
#print axioms attained
#print axioms contracts
#print axioms fixed
#print axioms local_span
#print axioms mixing_span
#print axioms gap_loss
#print axioms sharp_tv
#print axioms tv_certificate
#print axioms tv_coin
#print axioms coin_high
#print axioms two_mixes
#print axioms two_residual
#print axioms two_zero
#print axioms sharp_family
#print axioms lift_difference
#print axioms lift_upper
#print axioms envelope_bound
#print axioms exact_envelope
#print axioms gap_identity
#print axioms margins_iff
#print axioms span_step
#print axioms anchor_power
#print axioms bias_exists
#print axioms bridge_span
#print axioms bridge_gap
#print axioms interpolate
#print axioms interval_certificate
#print axioms cross_expect
#print axioms horizon_regret
#print axioms bias_span
#print axioms uniform_policy
#print axioms asset_score
#print axioms asset_backup
#print axioms asset_immediate
#print axioms asset_test
#print axioms asset_cutoff
#print axioms asset_tie

end StochasticBellman
