/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The general Golden Rule and dynamic inefficiency

Capital is measured per worker (or per unit of effective labor). With gross
production `f`, population/effective-labor growth rate `n` and depreciation
rate `δ`, holding capital constant at `k` requires break-even investment
`(n + δ) * k`, so constant ("steady") consumption is

`c(k) = f k - (n + δ) * k`.

A Golden Rule stock maximizes `c` over nonnegative capital. This module proves
the general characterization, conditional on a supplied candidate stock:

* under concavity of `f` on nonnegative capital, the first-order condition
  `f'(k*) = n + δ` is sufficient for `k*` to be a Golden Rule stock, and
  under strict concavity the maximizer is unique;
* at a positive Golden Rule stock where `f` is differentiable, the
  first-order condition is also necessary, giving an exact `↔`
  characterization under concavity;
* a Golden Rule stock with nonnegative steady consumption is implemented by
  an admissible saving share in `[0, 1]`;
* dynamic inefficiency: if `f'(k) < n + δ` at a positive stock `k`
  (overaccumulation), some smaller positive stock supports strictly higher
  steady consumption, and an explicit feasible path consumes strictly more
  than the original steady level in every period, with nonnegative gross
  investment throughout;
* Cobb–Douglas production `f k = A * k ^ α`, `A > 0`, `0 < α < 1`, has the
  explicit Golden Rule stock `(α * A / (n + δ)) ^ (1 / (1 - α))`, implemented
  by saving share `α`;
* on any finite nonempty menu of capital stocks a Golden Rule stock exists.

No general existence theorem for a positive interior maximizer, convergence
claim, or transition-welfare comparison is asserted. This is the general
theory requested in MathEconLib issue #563; it is independent of the
square-root Solow example in upstream PR #453, whose discrete-time step map
and saving-share branch analysis are not reproduced here.

## References

* Robert M. Solow (1956), *A Contribution to the Theory of Economic Growth*,
  *Quarterly Journal of Economics* **70**(1), 65–94.
  <https://doi.org/10.2307/1884513>
* Edmund S. Phelps (1961), *The Golden Rule of Accumulation: A Fable for
  Growthmen*, *American Economic Review* **51**(4), 638–643.
  [Stable link](https://www.jstor.org/stable/1812790)
-/

@[expose] public section

namespace MathEconLib.Macroeconomics.GoldenRule

open scoped Topology

/-- Steady (constant-capital) consumption per worker: output less the
break-even investment `(n + δ) * k` needed to offset growth `n` and
depreciation `δ`. -/
def steadyConsumption (f : ℝ → ℝ) (n δ k : ℝ) : ℝ :=
  f k - (n + δ) * k

/-- A Golden Rule stock maximizes steady consumption over all nonnegative
capital. -/
def IsGoldenRule (f : ℝ → ℝ) (n δ kStar : ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k →
    steadyConsumption f n δ k ≤ steadyConsumption f n δ kStar

/-- Consumption when moving from capital `k` to capital `k'` in one period:
output plus undepreciated capital, less the gross investment `(1 + n) * k'`
needed to equip the (grown) workforce at `k'` per worker. Holding capital
constant recovers `steadyConsumption`. -/
def transitionConsumption (f : ℝ → ℝ) (n δ k k' : ℝ) : ℝ :=
  f k + (1 - δ) * k - (1 + n) * k'

theorem transitionConsumption_self (f : ℝ → ℝ) (n δ k : ℝ) :
    transitionConsumption f n δ k k = steadyConsumption f n δ k := by
  unfold transitionConsumption steadyConsumption
  ring

/-- Reducing capital from `k` to `k'` releases `(1 + n) * (k - k')` of
first-period consumption relative to holding `k` constant. -/
theorem transitionConsumption_eq_steady_add_release (f : ℝ → ℝ) (n δ k k' : ℝ) :
    transitionConsumption f n δ k k' =
      steadyConsumption f n δ k + (1 + n) * (k - k') := by
  unfold transitionConsumption steadyConsumption
  ring

section FirstOrderCondition

variable {f : ℝ → ℝ} {n δ : ℝ}

/-- Sufficiency of the first-order condition: for concave production, a
nonnegative stock whose marginal product equals `n + δ` is a Golden Rule
stock. Only differentiability at the candidate is required. -/
theorem isGoldenRule_of_concaveOn_hasDerivAt
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {kStar : ℝ} (hkStar : 0 ≤ kStar)
    (hd : HasDerivAt f (n + δ) kStar) :
    IsGoldenRule f n δ kStar := by
  intro k hk
  unfold steadyConsumption
  rcases lt_trichotomy k kStar with hlt | heq | hgt
  · have h := hf.le_slope_of_hasDerivAt hk hkStar hlt hd
    rw [slope_def_field] at h
    have hb := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith only [hb]
  · rw [heq]
  · have h := hf.slope_le_of_hasDerivAt hkStar hk hgt hd
    rw [slope_def_field] at h
    have hb := (div_le_iff₀ (sub_pos.mpr hgt)).mp h
    linarith only [hb]

/-- Strict concavity upgrades the first-order condition to a strict global
consumption advantage over every other nonnegative stock. -/
theorem steadyConsumption_lt_of_strictConcaveOn_hasDerivAt
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {kStar k : ℝ}
    (hkStar : 0 ≤ kStar) (hk : 0 ≤ k)
    (hd : HasDerivAt f (n + δ) kStar) (hne : k ≠ kStar) :
    steadyConsumption f n δ k < steadyConsumption f n δ kStar := by
  unfold steadyConsumption
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hf.lt_slope_of_hasDerivAt hk hkStar hlt hd
    rw [slope_def_field] at h
    have hb := (lt_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith only [hb]
  · have h := hf.slope_lt_of_hasDerivAt hkStar hk hgt hd
    rw [slope_def_field] at h
    have hb := (div_lt_iff₀ (sub_pos.mpr hgt)).mp h
    linarith only [hb]

/-- Under strict concavity, a stock satisfying the first-order condition is
the unique Golden Rule stock: any nonnegative stock attaining the same steady
consumption equals it. -/
theorem eq_of_steadyConsumption_eq_of_strictConcaveOn_hasDerivAt
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {kStar k : ℝ}
    (hkStar : 0 ≤ kStar) (hk : 0 ≤ k)
    (hd : HasDerivAt f (n + δ) kStar)
    (heq : steadyConsumption f n δ k = steadyConsumption f n δ kStar) :
    k = kStar := by
  by_contra hne
  have hlt := steadyConsumption_lt_of_strictConcaveOn_hasDerivAt hf hkStar hk hd hne
  linarith only [hlt, heq]

/-- Necessity of the first-order condition: at a positive Golden Rule stock
where production is differentiable, the marginal product equals `n + δ`.
No concavity is needed for this direction. -/
theorem hasDerivAt_eq_of_isGoldenRule
    {kStar d : ℝ} (hkStar : 0 < kStar)
    (hmax : IsGoldenRule f n δ kStar) (hd : HasDerivAt f d kStar) :
    d = n + δ := by
  have hlocal : IsLocalMax (steadyConsumption f n δ) kStar := by
    show ∀ᶠ x in 𝓝 kStar,
      steadyConsumption f n δ x ≤ steadyConsumption f n δ kStar
    filter_upwards [eventually_gt_nhds hkStar] with x hx
    exact hmax x hx.le
  have hdsteady : HasDerivAt (steadyConsumption f n δ) (d - (n + δ)) kStar := by
    have hlin : HasDerivAt (fun k : ℝ => (n + δ) * k) (n + δ) kStar := by
      simpa using (hasDerivAt_id kStar).const_mul (n + δ)
    show HasDerivAt (fun k : ℝ => f k - (n + δ) * k) (d - (n + δ)) kStar
    exact hd.sub hlin
  have hzero := hlocal.hasDerivAt_eq_zero hdsteady
  linarith only [hzero]

/-- Exact first-order characterization of an interior Golden Rule stock
under concavity: a positive stock at which `f` has derivative `d` is a
Golden Rule stock if and only if `d = n + δ`. -/
theorem isGoldenRule_iff_hasDerivAt_eq
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {kStar d : ℝ} (hkStar : 0 < kStar)
    (hd : HasDerivAt f d kStar) :
    IsGoldenRule f n δ kStar ↔ d = n + δ := by
  constructor
  · intro hmax
    exact hasDerivAt_eq_of_isGoldenRule hkStar hmax hd
  · intro hdeq
    exact isGoldenRule_of_concaveOn_hasDerivAt hf hkStar.le (by simpa [hdeq] using hd)

/-- A positive stock with nonnegative steady consumption and positive
break-even cost `n + δ` is implemented by an admissible saving share
`s ∈ [0, 1]`: saving `s * f k` exactly finances break-even investment, and
steady consumption is the unsaved share of output. -/
theorem exists_saving_share_balance
    {k : ℝ} (hk : 0 < k) (hm : 0 < n + δ)
    (hc : 0 ≤ steadyConsumption f n δ k) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * f k = (n + δ) * k ∧
      steadyConsumption f n δ k = (1 - s) * f k := by
  have hi := mul_pos hm hk
  have hy : 0 < f k := by
    unfold steadyConsumption at hc
    linarith only [hi, hc]
  refine ⟨(n + δ) * k / f k, div_nonneg hi.le hy.le, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hy).2
    unfold steadyConsumption at hc
    linarith only [hc]
  · exact div_mul_cancel₀ _ (ne_of_gt hy)
  · unfold steadyConsumption
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hy)]

end FirstOrderCondition

section DynamicInefficiency

variable {f : ℝ → ℝ} {n δ : ℝ}

/-- Overaccumulation criterion: if the marginal product at a positive stock
is below break-even cost, `f'(k) < n + δ`, then some smaller positive stock
supports strictly higher steady consumption, while the reduction still
leaves strictly positive gross investment. No concavity is required; this is
a purely local test. -/
theorem exists_lower_capital_of_hasDerivAt_lt
    {k d : ℝ} (hk : 0 < k) (hn : -1 < n) (hm : 0 < n + δ)
    (hd : HasDerivAt f d k) (hbelow : d < n + δ) :
    ∃ k' : ℝ, 0 < k' ∧ k' < k ∧ (1 - δ) * k < (1 + n) * k' ∧
      steadyConsumption f n δ k < steadyConsumption f n δ k' := by
  have h1n : 0 < 1 + n := by linarith only [hn]
  let b : ℝ := max 0 ((1 - δ) * k / (1 + n))
  have hb : b < k := by
    refine max_lt_iff.mpr ⟨hk, ?_⟩
    apply (div_lt_iff₀ h1n).2
    have hp := mul_pos hm hk
    nlinarith only [hp]
  have hleft : ∀ᶠ x in 𝓝[Set.Iio k] k,
      slope f k x < n + δ :=
    (hd.hasDerivWithinAt (s := Set.Iio k)).limsup_slope_le'
      (lt_irrefl k) hbelow
  have habove : ∀ᶠ x in 𝓝[Set.Iio k] k, b < x :=
    (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ x in 𝓝[Set.Iio k] k,
      b < x ∧ x < k ∧ slope f k x < n + δ := by
    filter_upwards [habove, self_mem_nhdsWithin, hleft] with x hx hlt hs
    exact ⟨hx, hlt, hs⟩
  obtain ⟨k', hbk, hk'k, hslope⟩ := hnear.exists
  have hk' : 0 < k' := lt_of_le_of_lt (le_max_left _ _) hbk
  have hi : (1 - δ) * k < (1 + n) * k' := by
    have hi' : (1 - δ) * k / (1 + n) < k' :=
      lt_of_le_of_lt (le_max_right _ _) hbk
    have hdiv := (div_lt_iff₀ h1n).1 hi'
    linarith only [hdiv]
  rw [slope_def_field] at hslope
  have hdiff := (div_lt_iff_of_neg (sub_neg.mpr hk'k)).1 hslope
  refine ⟨k', hk', hk'k, hi, ?_⟩
  unfold steadyConsumption
  linarith only [hdiff]

/-- Dynamic inefficiency as consumption dominance: from an overaccumulated
stock (`f'(k) < n + δ`) with nonnegative steady consumption, there is an
explicit feasible path — release capital once to a smaller stock `k'`, then
hold `k'` constant — that consumes strictly more than the original steady
level in every period. Feasibility is the resource identity, nonnegative
capital and consumption, consumption no greater than output (nonnegative
gross investment) at every date. -/
theorem exists_consumption_dominating_path_of_hasDerivAt_lt
    {k d : ℝ} (hk : 0 < k) (hn : -1 < n) (hm : 0 < n + δ)
    (hd : HasDerivAt f d k) (hbelow : d < n + δ)
    (hc : 0 ≤ steadyConsumption f n δ k) :
    ∃ k' : ℝ, 0 < k' ∧ k' < k ∧
      ∃ K C : ℕ → ℝ,
        K 0 = k ∧ (∀ t : ℕ, K (t + 1) = k') ∧
        ∀ t : ℕ, 0 ≤ K t ∧ 0 ≤ C t ∧
          steadyConsumption f n δ k < C t ∧ C t ≤ f (K t) ∧
          (1 + n) * K (t + 1) = (1 - δ) * K t + f (K t) - C t := by
  obtain ⟨k', hk', hk'k, hi, hbetter⟩ :=
    exists_lower_capital_of_hasDerivAt_lt hk hn hm hd hbelow
  have h1n : 0 < 1 + n := by linarith only [hn]
  let K : ℕ → ℝ := fun
    | 0 => k
    | _ + 1 => k'
  let C : ℕ → ℝ := fun t => transitionConsumption f n δ (K t) (K (t + 1))
  have hbudget (t : ℕ) :
      (1 + n) * K (t + 1) = (1 - δ) * K t + f (K t) - C t := by
    change (1 + n) * K (t + 1) = (1 - δ) * K t + f (K t) -
      transitionConsumption f n δ (K t) (K (t + 1))
    unfold transitionConsumption
    ring
  refine ⟨k', hk', hk'k, K, C, rfl, fun t => rfl, ?_⟩
  intro t
  have hinv : (1 - δ) * K t ≤ (1 + n) * K (t + 1) := by
    cases t with
    | zero => exact hi.le
    | succ t =>
      have hp := mul_nonneg hm.le hk'.le
      change (1 - δ) * k' ≤ (1 + n) * k'
      nlinarith only [hp]
  have hdom : steadyConsumption f n δ k < C t := by
    cases t with
    | zero =>
      have hrelease := transitionConsumption_eq_steady_add_release f n δ k k'
      have hp := mul_pos h1n (sub_pos.mpr hk'k)
      change steadyConsumption f n δ k <
        transitionConsumption f n δ k k'
      linarith only [hrelease, hp]
    | succ t =>
      change steadyConsumption f n δ k <
        transitionConsumption f n δ k' k'
      rw [transitionConsumption_self]
      exact hbetter
  have hk_nonneg : 0 ≤ K t := by
    cases t with
    | zero => exact hk.le
    | succ t => exact hk'.le
  refine ⟨hk_nonneg, le_trans hc hdom.le, hdom, ?_, hbudget t⟩
  have hb := hbudget t
  linarith only [hb, hinv]

end DynamicInefficiency

section CobbDouglas

/-- The Golden Rule capital for Cobb–Douglas production `f k = A * k ^ α`
with break-even cost `m = n + δ`. -/
noncomputable def cobbDouglasGoldenCapital (A α m : ℝ) : ℝ :=
  (α * A / m) ^ (1 / (1 - α))

/-- The explicit Cobb–Douglas candidate is positive, and saving the capital
elasticity `α` exactly finances its break-even investment. -/
theorem cobbDouglasGoldenCapital_balance (A α m : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 < cobbDouglasGoldenCapital A α m ∧
      α * (A * cobbDouglasGoldenCapital A α m ^ α) =
        m * cobbDouglasGoldenCapital A α m := by
  let b : ℝ := α * A / m
  let k : ℝ := b ^ (1 / (1 - α))
  change 0 < k ∧ α * (A * k ^ α) = m * k
  have hb : 0 < b := div_pos (mul_pos hα hA) hm
  have hk : 0 < k := Real.rpow_pos_of_pos hb _
  have hpow : k ^ (1 - α) = b := by
    dsimp only [k]
    rw [← Real.rpow_mul hb.le]
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hα1)), Real.rpow_one]
  have hprod : k ^ α * b = k := by
    rw [← hpow, ← Real.rpow_add hk, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hbm : b * m = α * A := div_mul_cancel₀ _ (ne_of_gt hm)
  refine ⟨hk, ?_⟩
  calc
    α * (A * k ^ α) = (b * m) * k ^ α := by rw [hbm]; ring
    _ = m * (k ^ α * b) := by ring
    _ = m * k := by rw [hprod]

/-- Cobb–Douglas Golden Rule: for `A > 0`, `0 < α < 1` and `n + δ > 0`, the
explicit stock `cobbDouglasGoldenCapital A α (n + δ)` is the unique Golden
Rule stock, saving share `α` implements it, and steady consumption there is
the unsaved share `(1 - α)` of output. -/
theorem cobbDouglas_isGoldenRule (A α n δ : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hm : 0 < n + δ) :
    let k := cobbDouglasGoldenCapital A α (n + δ)
    let f : ℝ → ℝ := fun x => A * x ^ α
    0 < k ∧ IsGoldenRule f n δ k ∧ α * f k = (n + δ) * k ∧
      steadyConsumption f n δ k = (1 - α) * f k ∧
      ∀ j : ℝ, 0 ≤ j →
        steadyConsumption f n δ j ≤ steadyConsumption f n δ k ∧
        (steadyConsumption f n δ j = steadyConsumption f n δ k ↔ j = k) := by
  dsimp only
  let k := cobbDouglasGoldenCapital A α (n + δ)
  let f : ℝ → ℝ := fun x => A * x ^ α
  obtain ⟨hk, hbal⟩ := cobbDouglasGoldenCapital_balance A α (n + δ) hA hα hα1 hm
  change 0 < k at hk
  change α * f k = (n + δ) * k at hbal
  have hdval : A * (α * k ^ (α - 1)) = n + δ := by
    rw [Real.rpow_sub hk, Real.rpow_one]
    calc
      A * (α * (k ^ α / k)) = α * f k / k := by unfold f; ring
      _ = n + δ := (div_eq_iff (ne_of_gt hk)).2 hbal
  have hd : HasDerivAt f (n + δ) k := by
    rw [← hdval]
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hk))).const_mul A
  have hstrict : StrictConcaveOn ℝ (Set.Ici 0) f := by
    have hp := Real.strictConcaveOn_rpow hα hα1
    refine ⟨hp.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := hp.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    unfold f
    calc
      a * (A * x ^ α) + b * (A * y ^ α) = A * (a * x ^ α + b * y ^ α) := by ring
      _ < A * (a * x + b * y) ^ α := mul_lt_mul_of_pos_left h hA
  have hgolden : IsGoldenRule f n δ k :=
    isGoldenRule_of_concaveOn_hasDerivAt hstrict.concaveOn hk.le hd
  refine ⟨hk, hgolden, hbal, ?_, ?_⟩
  · unfold steadyConsumption
    linarith only [hbal]
  · intro j hj
    refine ⟨hgolden j hj, ⟨fun heq => ?_, fun hjeq => by rw [hjeq]⟩⟩
    exact eq_of_steadyConsumption_eq_of_strictConcaveOn_hasDerivAt
      hstrict hk.le hj hd heq

end CobbDouglas

section FiniteMenu

/-- Discrete Golden Rule: on any finite nonempty menu of capital stocks, a
stock maximizing steady consumption over the menu exists exactly — no
concavity or differentiability needed. -/
theorem exists_maximizer_on_finset (f : ℝ → ℝ) (n δ : ℝ)
    (s : Finset ℝ) (hs : s.Nonempty) :
    ∃ k ∈ s, ∀ j ∈ s,
      steadyConsumption f n δ j ≤ steadyConsumption f n δ k :=
  Finset.exists_max_image s (steadyConsumption f n δ) hs

end FiniteMenu

end MathEconLib.Macroeconomics.GoldenRule
