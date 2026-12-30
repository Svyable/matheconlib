/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.HistoryMaximal
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary report prediction: martingale fluctuations and aggregation drift

On a nonempty binary report fibre, the midpoint of the smallest and largest
next-one probabilities is a minimax constant forecast. Its exact error is half
the within-fibre TV row diameter. This takes the numeric row bound from
MathEconLib #2044 at 093337c897f77ca737055ed49ead0da199a7b783, rather than
importing that open Coupling stack into Arthur Freitas Ramos's History API
(#2016 at f9933148d1a26801e2d2a3a80800eeda542423be, stacked on #2011).

Along a native full-state finite history, a report-based forecast error is the
sum of a conditionally centered increment and a predictable aggregation drift.
The maximal inequality controls crossings after subtracting the realized
prefix drift budget. No Markov property of the reported labels is assumed.
This uses Arthur's actual finite maximal inequality; no alternate path law,
martingale, or TV carrier is introduced.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S]

/-- Binary observation on the real scale. -/
def reportBit (b : Bool) : ℝ := if b then 1 else 0

/-- Probability of a next report equal to one. -/
def binaryProb (d : FinDist S) (q : S → Bool) : ℝ :=
  (d.map q).pmf true

/-- The expected binary report equals its next-one probability. -/
theorem expect_reportBit (d : FinDist S) (q : S → Bool) :
    d.expect (fun a ↦ reportBit (q a)) = binaryProb d q := by
  change d.expect (reportBit ∘ q) = _
  rw [← expect_map]
  simp only [binaryProb, expect_eq_sum, smul_eq_mul, Fintype.sum_bool]
  norm_num [reportBit]

/-- For binary laws, TV is exactly the absolute difference in next-one mass. -/
theorem tv_bool_eq_abs_pmf (d e : FinDist Bool) :
    d.tv e = |d.pmf true - e.pmf true| := by
  have hd := d.sum_one
  have he := e.sum_one
  rw [Fintype.sum_bool] at hd he
  have h : d.pmf false - e.pmf false = -(d.pmf true - e.pmf true) := by linarith
  rw [tv, Fintype.sum_bool, h, abs_neg]
  ring

/-- Centered binary observations have the exact Bernoulli variance. -/
theorem report_variance (d : FinDist S) (q : S → Bool) :
    d.expect (fun a ↦ ‖reportBit (q a) - binaryProb d q‖ ^ 2) =
      binaryProb d q * (1 - binaryProb d q) := by
  have h := expect_norm_sub_expect_sq d (fun a ↦ reportBit (q a)) (0 : ℝ)
  rw [expect_reportBit] at h
  simp only [sub_zero] at h
  have hs (a : S) : ‖reportBit (q a)‖ ^ 2 = reportBit (q a) := by
    cases q a <;> norm_num [reportBit]
  simp only [hs, expect_reportBit] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h]
  ring

/-- Each nonempty fibre has two attaining endpoints. Half its exact TV
diameter is achieved by their midpoint and cannot be improved by another
constant forecast. -/
theorem exists_class_midpoint (P : S → FinDist S) (q : S → Bool) (c : Bool)
    (hc : ∃ s, q s = c) :
    ∃ lo hi : S, ∃ m r : ℝ,
      q lo = c ∧ q hi = c ∧
      m = (binaryProb (P lo) q + binaryProb (P hi) q) / 2 ∧
      r = ((P hi).map q).tv ((P lo).map q) / 2 ∧
      (∀ s t, q s = c → q t = c → ((P s).map q).tv ((P t).map q) ≤ 2*r) ∧
      (∀ s, q s = c → |binaryProb (P s) q - m| ≤ r) ∧
      |binaryProb (P lo) q - m| = r ∧ |binaryProb (P hi) q - m| = r ∧
      ∀ z : ℝ, ∃ s, q s = c ∧ r ≤ |binaryProb (P s) q - z| := by
  classical
  let A : Finset S := Finset.univ.filter fun s ↦ q s = c
  obtain ⟨s, hs⟩ := hc
  have hA : A.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let p : S → ℝ := fun s ↦ binaryProb (P s) q
  obtain ⟨lo, hlo, hmin⟩ := A.exists_min_image p hA
  obtain ⟨hi, hhi, hmax⟩ := A.exists_max_image p hA
  have hloc : q lo = c := (Finset.mem_filter.mp hlo).2
  have hhic : q hi = c := (Finset.mem_filter.mp hhi).2
  have he : p lo ≤ p hi := hmin hi hhi
  have hbounds (s : S) (hs : q s = c) : p lo ≤ p s ∧ p s ≤ p hi :=
    ⟨hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩),
      hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩
  let m := (p lo + p hi) / 2
  let r := (p hi - p lo) / 2
  refine ⟨lo, hi, m, r, hloc, hhic, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tv_bool_eq_abs_pmf]
    change r = |p hi - p lo| / 2
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
  · intro s t hsc htc
    rw [tv_bool_eq_abs_pmf]
    change |p s - p t| ≤ 2*r
    have h1 := hbounds s hsc
    have h2 := hbounds t htc
    dsimp [r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro s hs'
    have hb := hbounds s hs'
    change |p s - m| ≤ r
    dsimp [m, r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |p lo - m| = r
    rw [abs_of_nonpos (by dsimp [m]; linarith : p lo - m ≤ 0)]
    dsimp [m, r]
    ring
  · change |p hi - m| = r
    rw [abs_of_nonneg (by dsimp [m]; linarith : 0 ≤ p hi - m)]
    dsimp [m, r]
    ring
  · intro z
    by_cases hz : z ≤ m
    · refine ⟨hi, hhic, ?_⟩
      change r ≤ |p hi - z|
      exact (show r ≤ p hi - z by dsimp [r, m] at *; linarith).trans (le_abs_self _)
    · refine ⟨lo, hloc, ?_⟩
      change r ≤ |p lo - z|
      exact (show r ≤ -(p lo - z) by dsimp [r, m] at *; linarith).trans (neg_le_abs _)

/-- The row-TV condition in #2044 supplies a single report forecast with half
the given within-class diameter bound, including unused report classes. -/
theorem exists_binary_forecast (P : S → FinDist S) (q : S → Bool) (δ : Bool → ℝ)
    (hrow : ∀ s t, q s = q t → ((P s).map q).tv ((P t).map q) ≤ δ (q s)) :
    ∃ m : Bool → ℝ, ∀ s, |binaryProb (P s) q - m (q s)| ≤ δ (q s) / 2 := by
  classical
  have H (c : Bool) : ∃ m : ℝ, ∀ s, q s = c →
      |binaryProb (P s) q - m| ≤ δ c / 2 := by
    by_cases hc : ∃ s, q s = c
    · obtain ⟨lo,hi,m,r,hlo,hhi,_,hr,_,hb,_,_,_⟩ := exists_class_midpoint P q c hc
      refine ⟨m,fun s hs ↦ (hb s hs).trans ?_⟩
      rw [hr]
      have hh := hrow hi lo (hhi.trans hlo.symm)
      rw [hhi] at hh
      exact div_le_div_of_nonneg_right hh (by norm_num)
    · exact ⟨0,fun s hs ↦ (hc ⟨s,hs⟩).elim⟩
  choose m hm using H
  exact ⟨m,fun s ↦ hm (q s) s rfl⟩

namespace History

omit [Fintype S] in
/-- State before the next draw: initial state at time zero, otherwise the last
full-state observation. -/
def currentState (s₀ : S) : ∀ n, History S n → S
  | 0, _ => s₀
  | _ + 1, h => h.2

/-- Native full-state path kernel of a Markov chain with fixed initial state. -/
def markovKernel (P : S → FinDist S) (s₀ : S) : Kernel S :=
  fun n h ↦ P (currentState s₀ n h)

/-- True next-one probability at the full-state prefix. -/
def nextOne (P : S → FinDist S) (q : S → Bool) (s₀ : S) (n : ℕ) (h : History S n) : ℝ :=
  binaryProb (markovKernel P s₀ n h) q

/-- Conditionally centered innovation in the full-state filtration. -/
def reportInnovation (P : S → FinDist S) (q : S → Bool) (s₀ : S)
    (n : ℕ) (h : History S n) (a : S) : ℝ :=
  reportBit (q a) - nextOne P q s₀ n h

omit [Fintype S] in
/-- Report-only forecast error, with no Markov assumption on report labels. -/
def reportResidual (q : S → Bool) (s₀ : S) (m : Bool → ℝ)
    (n : ℕ) (h : History S n) (a : S) : ℝ :=
  reportBit (q a) - m (q (currentState s₀ n h))

omit [Fintype S] in
/-- Predictable per-step bias allowance; accumulated using the native history
cumulative operator. -/
def reportBiasAllowance (q : S → Bool) (s₀ : S) (δ : Bool → ℝ)
    (n : ℕ) (h : History S n) (_ : S) : ℝ :=
  δ (q (currentState s₀ n h)) / 2

/-- Innovations are conditionally centered, including unused histories. -/
theorem reportInnovation_centered (P : S → FinDist S) (q : S → Bool) (s₀ : S)
    (n : ℕ) (h : History S n) :
    (markovKernel P s₀ n h).expect (reportInnovation P q s₀ n h) = 0 := by
  unfold reportInnovation nextOne
  rw [expect_sub _ (fun a ↦ reportBit (q a)) (fun _ ↦
    binaryProb (markovKernel P s₀ n h) q), expect_const, expect_reportBit, sub_self]

/-- The conditional energy is exactly p(1-p) at the full-state prefix. -/
theorem reportInnovation_variance (P : S → FinDist S) (q : S → Bool) (s₀ : S)
    (n : ℕ) (h : History S n) :
    (markovKernel P s₀ n h).expect (fun a ↦ ‖reportInnovation P q s₀ n h a‖ ^ 2) =
      nextOne P q s₀ n h * (1 - nextOne P q s₀ n h) := by
  exact report_variance (markovKernel P s₀ n h) q

/-- The cumulative report error differs from the martingale sum by at most
the pathwise predictable bias budget. -/
theorem report_drift_le (P : S → FinDist S) (q : S → Bool) (s₀ : S)
    (m δ : Bool → ℝ)
    (hm : ∀ s, |binaryProb (P s) q - m (q s)| ≤ δ (q s) / 2)
    (n : ℕ) (h : History S n) :
    |cumulative (reportResidual q s₀ m) n h -
      cumulative (reportInnovation P q s₀) n h| ≤
      cumulative (reportBiasAllowance q s₀ δ) n h := by
  induction n with
  | zero => simp [cumulative]
  | succ n ih =>
    obtain ⟨h,a⟩ := h
    simp only [cumulative]
    rw [show cumulative (reportResidual q s₀ m) n h + reportResidual q s₀ m n h a -
        (cumulative (reportInnovation P q s₀) n h + reportInnovation P q s₀ n h a) =
        (cumulative (reportResidual q s₀ m) n h -
          cumulative (reportInnovation P q s₀) n h) +
          (reportResidual q s₀ m n h a - reportInnovation P q s₀ n h a) by ring]
    refine (abs_add_le _ _).trans (add_le_add (ih h) ?_)
    unfold reportResidual reportInnovation reportBiasAllowance nextOne markovKernel
    rw [show reportBit (q a) - m (q (currentState s₀ n h)) -
      (reportBit (q a) - binaryProb (P (currentState s₀ n h)) q) =
      binaryProb (P (currentState s₀ n h)) q - m (q (currentState s₀ n h)) by ring]
    exact hm (currentState s₀ n h)

open Classical in
/-- A prefix crossing after subtraction of its own realized bias budget is
bounded by the sum of expected conditional Bernoulli variances divided by b².
This calls Arthur's native maximal inequality and exact energy identity. -/
theorem probEvent_reportCrossing_le (P : S → FinDist S) (q : S → Bool) (s₀ : S)
    (m δ : Bool → ℝ)
    (hm : ∀ s, |binaryProb (P s) q - m (q s)| ≤ δ (q s) / 2)
    {b : ℝ} (hb : 0 < b) (T : ℕ) :
    (law (markovKernel P s₀) T).probEvent
      {h | ∃ t : ℕ, ∃ ht : t ≤ T,
        b + cumulative (reportBiasAllowance q s₀ δ) t (takePrefix ht h) ≤
          ‖cumulative (reportResidual q s₀ m) t (takePrefix ht h)‖} ≤
      (∑ t ∈ Finset.range T, (law (markovKernel P s₀) t).expect (fun h ↦
        nextOne P q s₀ t h * (1 - nextOne P q s₀ t h))) / b ^ 2 := by
  classical
  let k := markovKernel P s₀
  let f := reportInnovation P q s₀
  have hc : ∀ n h, h ∈ (law k n).support → (k n h).expect (f n h) = 0 :=
    fun n h _ ↦ reportInnovation_centered P q s₀ n h
  have hmax := probEvent_reaches_le k f hc hb T
  rw [expect_norm_cumulative_sq_eq_sum k f hc] at hmax
  have hv (n : ℕ) (h : History S n) :
      (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2) =
        nextOne P q s₀ n h * (1-nextOne P q s₀ n h) :=
    reportInnovation_variance P q s₀ n h
  simp only [hv] at hmax
  have hsub : {h : History S T | ∃ t : ℕ, ∃ ht : t ≤ T,
        b + cumulative (reportBiasAllowance q s₀ δ) t (takePrefix ht h) ≤
          ‖cumulative (reportResidual q s₀ m) t (takePrefix ht h)‖} ⊆ reaches f b T := by
    rintro h ⟨t,ht,hcross⟩
    refine ⟨t,ht,?_⟩
    let u := takePrefix ht h
    let R := cumulative (reportResidual q s₀ m) t u
    let M := cumulative f t u
    have hd := report_drift_le P q s₀ m δ hm t u
    change |R - M| ≤ _ at hd
    have htriangle : |R| ≤ |M| + |R-M| := by
      calc
        _ = |M + (R-M)| := by rw [show M+(R-M) = R by ring]
        _ ≤ _ := abs_add_le _ _
    rw [Real.norm_eq_abs] at hcross ⊢
    change b ≤ |M|
    change b + cumulative (reportBiasAllowance q s₀ δ) t u ≤ |R| at hcross
    linarith
  exact (probEvent_mono (law (markovKernel P s₀) T) hsub).trans hmax

end History

section Deterministic

open Classical in
/-- A deterministic next-state draw has zero innovation variance. -/
theorem report_variance_pure (q : S → Bool) (a : S) :
    (FinDist.pure a).expect (fun x ↦ ‖reportBit (q x) -
      binaryProb (FinDist.pure a) q‖ ^ 2) = 0 := by
  classical
  simp only [← expect_reportBit, expect_pure, sub_self, norm_zero]
  norm_num

open Classical in
/-- Deterministic next states with opposite binary reports have zero
innovation variance but the minimax half-unit prediction bias. -/
theorem deterministic_opposite_reports (q : S → Bool) (a b : S)
    (ha : q a = false) (hb : q b = true) :
    |binaryProb (FinDist.pure a) q - 1/2| = 1/2 ∧
      |binaryProb (FinDist.pure b) q - 1/2| = 1/2 := by
  classical
  rw [← expect_reportBit, ← expect_reportBit, expect_pure, expect_pure, ha, hb]
  norm_num [reportBit]

end Deterministic

end MathEconLib.Probability.FinDist
