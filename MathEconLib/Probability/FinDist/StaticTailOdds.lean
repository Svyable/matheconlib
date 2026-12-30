/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sharp static odds-range bound for clipped upper-tail probabilities

If the ratio of any two likelihood weights lies within k², then
the odds of any event can change by at most k². The truncated upper-tail
probability min(p(E),τ)/τ consequently changes by at most the sharp
two-branch expression below. This is a **static** comparison of the same
event under two laws. It is not a dynamic policy-restarting bound and does
not assume independent conditional tilts at multiple observations.

The square-root scale k is an input, so no differentiability argument is
needed. The extremum occurs at event probability min(τ,k/(1+k)).
For τ=1 the bound reduces to the classical sharp Hilbert-distance total
variation bound.

## References

Samuel N. Cohen and Eliana Fausti (2024), *Hyperbolic contractivity and the
Hilbert metric on probability measures*, arXiv:2309.02413v2, Theorem 5.1
and Corollary 5.2.1 (total variation case).
https://arxiv.org/abs/2309.02413

R. T. Rockafellar and S. Uryasev (2000), *Optimization of Conditional
Value-at-Risk*, Journal of Risk 2(3), 21–41, DOI:10.21314/JOR.2000.038.
The clipped threshold calculation here is independent of any claim about
novelty of static risk sensitivity.
-/

@[expose] public section

open BigOperators
namespace MathEconLib.Probability.FinDist

/-- Denominator of the extremal lower event mass under a k² odds tilt. -/
noncomputable def oddsDen (k a : ℝ) : ℝ := k ^ 2 - (k ^ 2 - 1) * a

/-- Extremal lower event mass. -/
noncomputable def oddsFloor (k a : ℝ) : ℝ := a / oddsDen k a

/-- Sharp normalized change of a clipped event probability at tail mass τ. -/
noncomputable def staticTailOddsGap (k τ : ℝ) : ℝ :=
  if τ ≤ k / (k + 1) then 1 - 1 / oddsDen k τ else (k - 1) / (τ * (k + 1))

private theorem square_one_le (k : ℝ) (hk : 1 ≤ k) : 1 ≤ k ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k + 1 by linarith)]

private theorem oddsDen_ge_one (k a : ℝ) (hk : 1 ≤ k) (ha : a ≤ 1) :
    1 ≤ oddsDen k a := by
  unfold oddsDen
  nlinarith only [mul_nonneg (sub_nonneg.mpr (square_one_le k hk)) (sub_nonneg.mpr ha)]

private theorem oddsDen_pos (k a : ℝ) (hk : 1 ≤ k) (ha : a ≤ 1) :
    0 < oddsDen k a := zero_lt_one.trans_le (oddsDen_ge_one k a hk ha)

theorem oddsFloor_le_self (k a : ℝ) (hk : 1 ≤ k) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    oddsFloor k a ≤ a := by
  unfold oddsFloor
  apply (div_le_iff₀ (oddsDen_pos k a hk ha1)).2
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr (oddsDen_ge_one k a hk ha1))]

/-- The extremal event mass is nonnegative for a nonnegative unit event mass. -/
theorem oddsFloor_nonneg (k a : ℝ) (hk : 1 ≤ k) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ oddsFloor k a := div_nonneg ha (oddsDen_pos k a hk ha1).le

/-- At the extremal tilt the complementary mass equals the correspondingly
weighted complement of the original law. -/
theorem one_sub_oddsFloor (k a : ℝ) (hk : 1 ≤ k) (ha : a ≤ 1) :
    1 - oddsFloor k a = (k ^ 2 * (1 - a)) / oddsDen k a := by
  unfold oddsFloor
  field_simp [(oddsDen_pos k a hk ha).ne']
  unfold oddsDen
  ring

/-- The extremal lower event mass is nondecreasing on [0,1]. -/
theorem oddsFloor_mono (k a b : ℝ) (hk : 1 ≤ k) (hab : a ≤ b) (hb : b ≤ 1) :
    oddsFloor k a ≤ oddsFloor k b := by
  unfold oddsFloor
  apply (div_le_div_iff₀ (oddsDen_pos k a hk (hab.trans hb)) (oddsDen_pos k b hk hb)).2
  unfold oddsDen
  nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hab)]

private theorem oddsDen_ge_k (k a : ℝ) (hk : 1 ≤ k) (ha : a ≤ k / (k + 1)) :
    k ≤ oddsDen k a := by
  have h := (le_div_iff₀ (show 0 < k + 1 by linarith)).1 ha
  unfold oddsDen
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]

private theorem gap_as_fraction (k a : ℝ) (h : 0 < oddsDen k a) :
    a - oddsFloor k a = (a * oddsDen k a - a) / oddsDen k a := by
  unfold oddsFloor
  field_simp [h.ne']

/-- The raw mass gap increases up to the square-root turning point. -/
theorem oddsGap_mono_to_pivot (k a b : ℝ) (hk : 1 ≤ k) (hab : a ≤ b)
    (hb : b ≤ k / (k + 1)) : a - oddsFloor k a ≤ b - oddsFloor k b := by
  have hka := oddsDen_ge_k k a hk (hab.trans hb)
  have hkb := oddsDen_ge_k k b hk hb
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have ha0 := hk0.trans_le hka
  have hb0 := hk0.trans_le hkb
  rw [gap_as_fraction k a ha0, gap_as_fraction k b hb0]
  apply (div_le_div_iff₀ ha0 hb0).2
  have hprod : k ^ 2 ≤ oddsDen k a * oddsDen k b := by
    rw [pow_two]
    exact mul_le_mul hka hkb hk0.le ha0.le
  apply sub_nonneg.mp
  rw [show (b * oddsDen k b - b) * oddsDen k a -
      (a * oddsDen k a - a) * oddsDen k b =
      (b - a) * (oddsDen k a * oddsDen k b - k ^ 2) by unfold oddsDen; ring]
  exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hprod)

/-- A square certificate proves the global raw mass-gap maximum. -/
theorem oddsGap_le_pivot (k a : ℝ) (hk : 1 ≤ k) (ha : a ≤ 1) :
    a - oddsFloor k a ≤ (k - 1) / (k + 1) := by
  have hd := oddsDen_pos k a hk ha
  have hkp : 0 < k + 1 := by linarith
  rw [gap_as_fraction k a hd]
  apply (div_le_div_iff₀ hd hkp).2
  apply sub_nonneg.mp
  rw [show (k - 1) * oddsDen k a - (a * oddsDen k a - a) * (k + 1) =
      (k - 1) * (k - (k + 1) * a) ^ 2 by unfold oddsDen; ring]
  exact mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg _)

/-- A one-sided clipped mass gap is bounded by the sharp branch formula. -/
theorem clipped_oddsGap_le (k τ a b : ℝ) (hk : 1 ≤ k) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : oddsFloor k a ≤ b) :
    min a τ - min b τ ≤ τ * staticTailOddsGap k τ := by
  let x := min a τ
  have hx0 : 0 ≤ x := le_min ha hτ.le
  have hxa : x ≤ a := min_le_left _ _
  have hxτ : x ≤ τ := min_le_right _ _
  have hx1 := hxτ.trans hτ1
  have hfx := oddsFloor_le_self k x hk hx0 hx1
  have hfb : oddsFloor k x ≤ min b τ := le_min
    ((oddsFloor_mono k x a hk hxa ha1).trans hb) (hfx.trans hxτ)
  have hred : min a τ - min b τ ≤ x - oddsFloor k x := sub_le_sub_left hfb _
  apply hred.trans
  unfold staticTailOddsGap
  split_ifs with h
  · calc
      _ ≤ τ - oddsFloor k τ := oddsGap_mono_to_pivot k x τ hk hxτ h
      _ = τ * (1 - 1 / oddsDen k τ) := by unfold oddsFloor; ring
  · calc
      _ ≤ (k - 1) / (k + 1) := oddsGap_le_pivot k x hk hx1
      _ = τ * ((k - 1) / (τ * (k + 1))) := by
        have hp : k + 1 ≠ 0 := by linarith
        field_simp [hτ.ne', hp]

/-- The extremal event mass min(τ,k / (k + 1)) exactly attains the formula. -/
theorem clipped_oddsGap_attained (k τ : ℝ) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    let a := min τ (k / (k + 1))
    min a τ - min (oddsFloor k a) τ = τ * staticTailOddsGap k τ := by
  have hp : 0 < k + 1 := by linarith
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hpiv0 : 0 ≤ k / (k + 1) := div_nonneg hk0.le hp.le
  dsimp only
  have haτ : min τ (k / (k + 1)) ≤ τ := min_le_left _ _
  have ha0 : 0 ≤ min τ (k / (k + 1)) := le_min hτ.le hpiv0
  rw [min_eq_left haτ, min_eq_left ((oddsFloor_le_self k _ hk ha0 (haτ.trans hτ1)).trans haτ)]
  unfold staticTailOddsGap
  split_ifs with h
  · rw [min_eq_left h]
    unfold oddsFloor
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    have hd : oddsDen k (k / (k + 1)) = k := by
      unfold oddsDen
      field_simp [hp.ne']
      ring
    rw [oddsFloor, hd]
    field_simp [hτ.ne', hp.ne', hk0.ne']

section Events
variable {S : Type*} [Fintype S]

/-- Complement probability identity, including zero-mass events. -/
theorem probEvent_compl_eq_one_sub (p : FinDist S) (E : Set S)
    [DecidablePred (· ∈ E)] [DecidablePred (· ∈ Eᶜ)] :
    p.probEvent Eᶜ = 1 - p.probEvent E := by
  have h : p.probEvent E + p.probEvent Eᶜ = 1 := by
    rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite, ← Finset.sum_add_distrib, ← p.sum_one]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∈ E
    · simp [Set.mem_compl_iff, hs]
    · simp [Set.mem_compl_iff, hs]
  linarith

open Classical in
/-- Cross-multiplied likelihood ratio range bounds event odds without dividing
by any atom mass. It therefore works even with null atoms. -/
theorem event_odds_cross (p q : FinDist S) (k : ℝ) (E : Set S)
    (h : ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t) :
    p.probEvent E * (1 - q.probEvent E) ≤ k ^ 2 * q.probEvent E * (1 - p.probEvent E) := by
  classical
  rw [← probEvent_compl_eq_one_sub q E, ← probEvent_compl_eq_one_sub p E]
  simp only [probEvent_eq_sum_filter]
  calc
    _ = ∑ s ∈ Finset.univ.filter (· ∈ E), ∑ t ∈ Finset.univ.filter (· ∈ Eᶜ),
        p.pmf s * q.pmf t := by rw [Finset.sum_mul]; simp only [Finset.mul_sum, pmf_eq_coe]
    _ ≤ ∑ s ∈ Finset.univ.filter (· ∈ E), ∑ t ∈ Finset.univ.filter (· ∈ Eᶜ),
        k ^ 2 * q.pmf s * p.pmf t := by
          exact Finset.sum_le_sum (fun s _ ↦ Finset.sum_le_sum (fun t _ ↦ h s t))
    _ = (∑ s ∈ Finset.univ.filter (· ∈ E), k ^ 2 * q.pmf s) *
        (∑ t ∈ Finset.univ.filter (· ∈ Eᶜ), p.pmf t) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
    _ = _ := by rw [← Finset.mul_sum]; simp only [pmf_eq_coe]

open Classical in
/-- Event mass is bounded below by the extremal odds tilt formula. -/
theorem event_oddsFloor_le (p q : FinDist S) (k : ℝ) (hk : 1 ≤ k) (E : Set S)
    (h : ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t) :
    oddsFloor k (p.probEvent E) ≤ q.probEvent E := by
  classical
  have he := event_odds_cross p q k E h
  unfold oddsFloor
  apply (div_le_iff₀ (oddsDen_pos k _ hk (p.probEvent_le_one E))).2
  unfold oddsDen
  nlinarith only [he]

/-- A normalized positive tilt with weights in [1,k²] provides the cross-odds
hypothesis, with no positivity requirement on the prior atoms. -/
theorem cross_of_normalized_tilt (p q : FinDist S) (w : S → ℝ) (k : ℝ)
    (hw : ∀ s, 1 ≤ w s ∧ w s ≤ k ^ 2)
    (hq : ∀ s, q.pmf s = p.pmf s * w s / p.expect w) :
    ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t := by
  have hpos : 0 < p.expect w := by
    have hc := p.expect_mono (fun _ ↦ (1 : ℝ)) w (fun s ↦ (hw s).1)
    rw [expect_const] at hc
    exact zero_lt_one.trans_le hc
  intro s t
  rw [hq, hq]
  have hh : w t ≤ k ^ 2 * w s :=
    (hw t).2.trans (by nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (hw s).1)])
  have hprod : p.pmf s * p.pmf t * w t ≤ p.pmf s * p.pmf t * (k ^ 2 * w s) :=
    mul_le_mul_of_nonneg_left hh (mul_nonneg (p.nonneg s) (p.nonneg t))
  calc
    _ = (p.pmf s * p.pmf t * w t) / p.expect w := by ring
    _ ≤ (p.pmf s * p.pmf t * (k ^ 2 * w s)) / p.expect w :=
      div_le_div_of_nonneg_right hprod hpos.le
    _ = _ := by ring

open Classical in
/-- For a finite pair of laws, the same sharp bound controls clipped upper-tail
event probabilities in either direction. This is the pointwise envelope
estimate required by the layer-cake identity for bounded losses. -/
theorem clipped_event_odds_abs_le (p q : FinDist S) (k τ : ℝ)
    (hk : 1 ≤ k) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (E : Set S)
    (h : ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t) :
    |min (p.probEvent E) τ - min (q.probEvent E) τ| ≤ τ * staticTailOddsGap k τ := by
  classical
  have hrev (s t : S) : q.pmf s * p.pmf t ≤ k ^ 2 * p.pmf s * q.pmf t := by
    calc
      _ = p.pmf t * q.pmf s := mul_comm _ _
      _ ≤ k ^ 2 * q.pmf t * p.pmf s := h t s
      _ = _ := by ring
  apply abs_le.mpr
  constructor
  · linarith only [clipped_oddsGap_le k τ (q.probEvent E) (p.probEvent E) hk hτ hτ1
      (q.probEvent_nonneg E) (q.probEvent_le_one E) (event_oddsFloor_le q p k hk E hrev)]
  · exact clipped_oddsGap_le k τ (p.probEvent E) (q.probEvent E) hk hτ hτ1
      (p.probEvent_nonneg E) (p.probEvent_le_one E) (event_oddsFloor_le p q k hk E h)

open Classical in
/-- A finite nonnegative sum of clipped event masses inherits the same
sharp normalized bound. The layer weights need not be equal. -/
theorem clipped_layer_sum_abs_le {I : Type*} [Fintype I]
    (p q : FinDist S) (k τ : ℝ) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (A : I → Set S) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t) :
    |(∑ i, c i * min (p.probEvent (A i)) τ) -
      (∑ i, c i * min (q.probEvent (A i)) τ)| ≤
      τ * staticTailOddsGap k τ * ∑ i, c i := by
  classical
  have hi (i : I) := abs_le.mp (clipped_event_odds_abs_le p q k τ hk hτ hτ1 (A i) h)
  rw [← Finset.sum_sub_distrib, abs_le, Finset.mul_sum]
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = c i * -(τ * staticTailOddsGap k τ) := by ring
      _ ≤ c i * (min (p.probEvent (A i)) τ - min (q.probEvent (A i)) τ) :=
        mul_le_mul_of_nonneg_left (hi i).1 (hc i)
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro i _
    calc
      _ = c i * (min (p.probEvent (A i)) τ - min (q.probEvent (A i)) τ) := by ring
      _ ≤ c i * (τ * staticTailOddsGap k τ) :=
        mul_le_mul_of_nonneg_left (hi i).2 (hc i)
      _ = _ := by ring

open Classical in
/-- Expectation of a finite nonnegative layer representation. No layer-cake
integrability assumption or additional probability representation is needed. -/
theorem expect_finite_layers {I : Type*} [Fintype I] (u : FinDist S)
    (L : ℝ) (A : I → Set S) (c : I → ℝ) :
    u.expect (fun s ↦ L + ∑ i, if s ∈ A i then c i else 0) =
      L + ∑ i, c i * u.probEvent (A i) := by
  classical
  rw [expect_const_add]
  congr 1
  simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [probEvent_eq_sum_ite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ A i
  · simp [hs, mul_comm]
  · simp [hs]

open Classical in
/-- Finite-layer tail certificate: when two tail laws saturate each supplied
layer's capped probability, their expected losses satisfy the sharp static
bound. This lemma does not assert that such saturating tail laws exist;
a downstream ordered - loss representation supplies the layer certificate. -/
theorem static_tail_of_saturated_layers {I : Type*} [Fintype I]
    (p q u v : FinDist S) (k τ L : ℝ) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (A : I → Set S) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ s t, p.pmf s * q.pmf t ≤ k ^ 2 * q.pmf s * p.pmf t)
    (hu : ∀ i, τ * u.probEvent (A i) = min (p.probEvent (A i)) τ)
    (hv : ∀ i, τ * v.probEvent (A i) = min (q.probEvent (A i)) τ) :
    |u.expect (fun s ↦ L + ∑ i, if s ∈ A i then c i else 0) -
      v.expect (fun s ↦ L + ∑ i, if s ∈ A i then c i else 0)| ≤
      staticTailOddsGap k τ * ∑ i, c i := by
  classical
  rw [expect_finite_layers, expect_finite_layers, add_sub_add_left_eq_sub]
  have hsum := clipped_layer_sum_abs_le p q k τ hk hτ hτ1 A c hc h
  simp_rw [← hu, ← hv] at hsum
  have he (z : FinDist S) : (∑ i, c i * (τ * z.probEvent (A i))) =
      τ * ∑ i, c i * z.probEvent (A i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he u, he v, ← mul_sub, abs_mul, abs_of_pos hτ] at hsum
  exact (mul_le_mul_iff_right₀ hτ).mp (by simpa only [mul_assoc] using hsum)

end Events
end MathEconLib.Probability.FinDist
