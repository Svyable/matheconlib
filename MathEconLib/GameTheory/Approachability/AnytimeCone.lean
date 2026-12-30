/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Approachability.Cone
public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approaching a cone at every later round at once

A learner with a mixed response to every polar direction of a closed convex cone `K` can keep the
realized average payoff close to `K` from some round on. This file bounds the probability that the
average is at least `ε` away from `K` at any round `n ≥ N`. The bound falls exponentially in `N`
and does not depend on the last round. It has the exponent of the fixed-round bound, so covering
all later rounds costs nothing in the rate.

The opponent is fully adaptive. `IsSampledPlay` asks that each draw follow the learner's rule
conditionally on the whole record of draws and moves. `exists_isSampledPlay` shows that such a law
exists for every pair of rules.

## Main statements

* `expect_cosh_norm_add_le`: A draw with nonpositive mean along `v` raises `cosh (l * ‖v‖)` by at
  most the factor `cosh (l * R)` in expectation.
* `exists_anytime_strategy`: One feedback rule bounds the probability of an escape at any round
  from `N` on by `2 * exp (-(N * ε ^ 2) / (2 * R ^ 2))`, and by an entropy bound that is smaller.
* `exists_opponent_ge_fair`: In matching pennies, every learner rule meets an opponent who does at
  least as well as a fair coin.
* `exists_opponent_escapes`: The entropy bound is within the factor `N + 1` of what every rule must
  concede, at each level a fair coin can reach. It is attained at the level `ε = R`.

## Implementation notes

The potential `cosh (l * d) / cosh (l * R) ^ n`, with `d` the distance of the cumulative payoff
from `K`, is a supermartingale. This is the method of Pinelis for vector martingales, applied to
the distance from a cone. The passage to all later rounds is Ville's maximal inequality, written
here as an induction on finite path laws. Both the projection step and the statement that all
later rounds can be covered are due to Blackwell. Perchet's survey gives explicit constants. The
quadratic exponent is Hoeffding's and the entropy exponent is Cramér's.

The last round `T` is finite but arbitrary. Laws on infinite paths are not constructed here.

## References

* [David Blackwell, *An analog of the minimax theorem for vector payoffs*, Pacific Journal of
  Mathematics 6(1), 1956, 1-8](https://doi.org/10.2140/pjm.1956.6.1)
* [Iosif Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*, Annals of
  Probability 22(4), 1994, 1679-1706](https://doi.org/10.1214/aop/1176988477)
* [Vianney Perchet, *Approachability, regret and calibration; implications and
  equivalences*](https://arxiv.org/abs/1301.2663)
* [Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon, *Time-uniform Chernoff bounds
  via nonnegative supermartingales*, Probability Surveys 17, 2020,
  257-317](https://doi.org/10.1214/18-PS321)

## Tags

approachability, repeated games, vector payoffs, maximal inequality
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Approachability

open MathEconLib.Probability Real

/-! ## One draw -/

/-- Comparison of the Euclidean and hyperbolic laws of cosines. -/
theorem cosh_le_of_sq_le {a b r t : ℝ} (ht : |t| ≤ 1)
    (h : r ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * t * (a * b)) :
    cosh r ≤ cosh a * cosh b + t * (sinh a * sinh b) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ht
  have hs := ((hasSum_cosh (a - b)).mul_left ((1 - t) / 2)).add
    ((hasSum_cosh (a + b)).mul_left ((1 + t) / 2))
  have he : (1 - t) / 2 * cosh (a - b) + (1 + t) / 2 * cosh (a + b) =
      cosh a * cosh b + t * (sinh a * sinh b) := by
    rw [cosh_sub, cosh_add]
    ring
  rw [← he]
  refine hasSum_le (fun n ↦ ?_) (hasSum_cosh r) hs
  have hc := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.2 (sq_nonneg (a - b)))
    (Set.mem_Ici.2 (sq_nonneg (a + b))) (by linarith : 0 ≤ (1 - t) / 2)
    (by linarith : 0 ≤ (1 + t) / 2) (by ring)
  simp only [smul_eq_mul] at hc
  have hr : (r ^ 2) ^ n ≤ ((1 - t) / 2 * (a - b) ^ 2 + (1 + t) / 2 * (a + b) ^ 2) ^ n :=
    pow_le_pow_left₀ (sq_nonneg r) (by linarith) n
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [pow_mul] using hr.trans hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {A B Ω : Type*} [Fintype A] [Fintype Ω] {R : ℝ}

/-- A draw of radius `R` with nonpositive mean along `v` multiplies `cosh (l * ‖v‖)` by at
most `cosh (l * R)` in expectation. -/
theorem expect_cosh_norm_add_le (p : FinDist A) (x : A → E) {v : E} (hx : ∀ a, ‖x a‖ ≤ R)
    (hv : inner ℝ v (p.expect x) ≤ 0) {l : ℝ} (hl : 0 ≤ l) :
    p.expect (fun a ↦ cosh (l * ‖v + x a‖)) ≤ cosh (l * ‖v‖) * cosh (l * R) := by
  obtain ⟨a₀, _⟩ := p.exists_pmf_pos
  have hR : 0 ≤ R := (norm_nonneg _).trans (hx a₀)
  have hvR : 0 ≤ ‖v‖ * R := mul_nonneg (norm_nonneg _) hR
  let c := sinh (l * ‖v‖) * sinh (l * R) / (‖v‖ * R)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (sinh_nonneg_iff.2 (by positivity))
    (sinh_nonneg_iff.2 (by positivity))) hvR
  have point (a : A) : cosh (l * ‖v + x a‖) ≤
      cosh (l * ‖v‖) * cosh (l * R) + c * inner ℝ v (x a) := by
    have hi : |inner ℝ v (x a)| ≤ ‖v‖ * R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx a) (norm_nonneg _))
    have ht : inner ℝ v (x a) / (‖v‖ * R) * (‖v‖ * R) = inner ℝ v (x a) :=
      div_mul_cancel_of_imp fun h ↦ abs_nonpos_iff.mp (hi.trans_eq h)
    refine (cosh_le_of_sq_le (a := l * ‖v‖) (b := l * R)
      (t := inner ℝ v (x a) / (‖v‖ * R)) ?_ ?_).trans_eq ?_
    · rw [abs_div, abs_of_nonneg hvR]
      exact div_le_one_of_le₀ hi hvR
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hx a) 2
      have h2 : 2 * (inner ℝ v (x a) / (‖v‖ * R)) * (l * ‖v‖ * (l * R)) =
          l ^ 2 * (2 * inner ℝ v (x a)) := by
        calc
          _ = l ^ 2 * (2 * (inner ℝ v (x a) / (‖v‖ * R) * (‖v‖ * R))) := by ring
          _ = _ := by rw [ht]
      rw [h2, mul_pow, norm_add_sq_real]
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg l)]
    · simp only [c]
      ring
  have hm := p.expect_mono _ _ point
  have he : p.expect (fun a ↦ c * inner ℝ v (x a)) = c * inner ℝ v (p.expect x) := by
    simp only [FinDist.expect_eq_sum, inner_sum, real_inner_smul_right, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [FinDist.expect_const_add, he] at hm
  linarith [mul_nonpos_of_nonneg_of_nonpos hc hv]

/-! ## Records of play -/

/-- The cumulative payoff of a record of draws and moves. -/
def total (g : A → B → E) (h : List (A × B)) : E := (h.map fun z ↦ g z.1 z.2).sum

omit [InnerProductSpace ℝ E] [Fintype A] in
@[simp] theorem total_nil (g : A → B → E) : total g [] = 0 := rfl

omit [InnerProductSpace ℝ E] [Fintype A] in
@[simp] theorem total_append_singleton (g : A → B → E) (h : List (A × B)) (a : A) (b : B) :
    total g (h ++ [(a, b)]) = total g h + g a b := by
  simp [total]

/-- `H n` records the first `n` rounds under the learner rule `σ`, up to round `T`.
In round `n` the opponent plays `b n`, which may depend on the record and on private
randomness. The learner then draws from `σ (H n)`. Tests see the whole record. -/
structure IsSampledPlay (σ : List (A × B) → FinDist A) (μ : FinDist Ω)
    (b : ℕ → Ω → B) (H : ℕ → Ω → List (A × B)) (T : ℕ) : Prop where
  /-- Play starts from the empty record. -/
  zero : ∀ ω, H 0 ω = []
  /-- Each round adds one entry. -/
  step : ∀ n < T, ∀ ω, ∃ z, H (n + 1) ω = H n ω ++ [z]
  /-- The new draw follows the rule, conditionally on the record and the move. -/
  draw : ∀ n < T, ∀ f : List (A × B) → ℝ, μ.expect (fun ω ↦ f (H (n + 1) ω)) =
    μ.expect (fun ω ↦ (σ (H n ω)).expect fun a ↦ f (H n ω ++ [(a, b n ω)]))

namespace IsSampledPlay

variable {σ : List (A × B) → FinDist A} {μ : FinDist Ω} {b : ℕ → Ω → B}
  {H : ℕ → Ω → List (A × B)} {T : ℕ}

theorem length_eq (hH : IsSampledPlay σ μ b H T) {n : ℕ} (hn : n ≤ T) (ω : Ω) :
    (H n ω).length = n := by
  induction n with
  | zero => rw [hH.zero, List.length_nil]
  | succ n ih =>
    obtain ⟨z, hz⟩ := hH.step n hn ω
    rw [hz, List.length_append, ih (Nat.le_of_succ_le hn), List.length_singleton]

theorem take_eq (hH : IsSampledPlay σ μ b H T) {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ T) (ω : Ω) :
    (H n ω).take k = H k ω := by
  induction n, hkn using Nat.le_induction with
  | base => exact List.take_of_length_le (hH.length_eq hn ω).le
  | succ n hkn ih =>
    obtain ⟨z, hz⟩ := hH.step n hn ω
    have hn' := Nat.le_of_succ_le hn
    rw [hz, List.take_append_of_le_length (by rwa [hH.length_eq hn' ω]), ih hn']

end IsSampledPlay

/-- Every learner rule and every opponent rule on records produce a law of play. -/
theorem exists_isSampledPlay.{v} {A : Type v} [Fintype A] {B : Type*}
    (σ : List (A × B) → FinDist A) (opp : List (A × B) → B) (T : ℕ) :
    ∃ (Ω : Type v) (_ : Fintype Ω) (μ : FinDist Ω) (H : ℕ → Ω → List (A × B)),
      IsSampledPlay σ μ (fun n ω ↦ opp (H n ω)) H T := by
  classical
  induction T with
  | zero =>
    exact ⟨A, inferInstance, σ [], fun _ _ ↦ [], fun _ ↦ rfl,
      fun _ hn ↦ (Nat.not_lt_zero _ hn).elim, fun _ hn ↦ (Nat.not_lt_zero _ hn).elim⟩
  | succ T ih =>
    obtain ⟨Ω, inst, μ, H, hH⟩ := ih
    let ν := μ.finMixture fun ω ↦ (σ (H T ω)).map (Prod.mk ω)
    let U : ℕ → Ω × A → List (A × B) := fun n z ↦
      if n = T + 1 then H T z.1 ++ [(z.2, opp (H T z.1))] else H n z.1
    have old (f : Ω → ℝ) : ν.expect (fun z ↦ f z.1) = μ.expect f := by
      simp only [ν, FinDist.expect_finMixture, FinDist.expect_map, Function.comp_def,
        FinDist.expect_const]
    refine ⟨Ω × A, inferInstance, ν, U, fun z ↦ ?_, fun n hn z ↦ ?_, fun n hn f ↦ ?_⟩
    · simp [U, hH.zero]
    · rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hlt
      · exact ⟨(z.2, opp (H n z.1)), by simp [U]⟩
      · simpa [U, hlt.ne, show n ≠ T + 1 by omega] using hH.step n hlt z.1
    · rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hlt
      · simp only [U, show n ≠ n + 1 by omega, ite_false, ite_true]
        rw [old (fun ω ↦ (σ (H n ω)).expect fun a ↦ f (H n ω ++ [(a, opp (H n ω))]))]
        simp only [ν, FinDist.expect_finMixture, FinDist.expect_map, Function.comp_def]
      · simp only [U, show n ≠ T + 1 by omega, show n + 1 ≠ T + 1 by omega, ite_false]
        rw [old (fun ω ↦ f (H (n + 1) ω)),
          old (fun ω ↦ (σ (H n ω)).expect fun a ↦ f (H n ω ++ [(a, opp (H n ω))]))]
        exact hH.draw n hlt f

/-! ## All later rounds at once -/

/-- The cumulative payoff is at least `n * ε` away from `K` at some round `n` with
`N ≤ n ≤ T`. -/
def Escapes (g : A → B → E) (K : Set E) (ε : ℝ) (N T : ℕ) (h : List (A × B)) : Prop :=
  ∃ n, N ≤ n ∧ n ≤ T ∧ n * ε ≤ Metric.infDist (total g (h.take n)) K

private theorem one_le_potential {l ε d r : ℝ} (hl : 0 ≤ l) (hr : 0 < r)
    (hre : r ≤ exp (l * ε)) {N n : ℕ} (hn : N ≤ n) (hd : n * ε ≤ d) :
    1 ≤ 2 * (r / exp (l * ε)) ^ N * cosh (l * d) / r ^ n := by
  have hq : 0 < r / exp (l * ε) := div_pos hr (exp_pos _)
  have hle : (r / exp (l * ε)) ^ n ≤ (r / exp (l * ε)) ^ N :=
    pow_le_pow_of_le_one hq.le ((div_le_one (exp_pos _)).2 hre) hn
  have he : exp (l * ε) ^ n ≤ exp (l * d) := by
    rw [← exp_nat_mul]
    exact exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hd hl])
  have hc : exp (l * ε) ^ n ≤ 2 * cosh (l * d) := by
    rw [cosh_eq]
    linarith [exp_pos (-(l * d))]
  rw [le_div_iff₀ (pow_pos hr n), one_mul]
  calc
    r ^ n = (r / exp (l * ε)) ^ n * exp (l * ε) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ (exp_pos _).ne']
    _ ≤ (r / exp (l * ε)) ^ N * (2 * cosh (l * d)) := by gcongr
    _ = _ := by ring

open Classical in
/-- The maximal bound for a fixed exponential tilt `l`. -/
private theorem exists_strategy_of_tilt [CompleteSpace E] (hc : Convex ℝ K) (hcl : IsClosed K)
    (hz : 0 ∈ K) (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (g : A → B → E) (hg : ∀ a b, ‖g a b‖ ≤ R)
    (hr : ∀ r : E, (∀ k ∈ K, inner ℝ r k ≤ 0) →
      ∃ p : FinDist A, ∀ b, inner ℝ r (p.expect fun a ↦ g a b) ≤ 0) :
    ∃ play : E → FinDist A, ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (b : ℕ → Ω → B)
      (H : ℕ → Ω → List (A × B)) (T : ℕ),
      IsSampledPlay (fun h ↦ play (total g h)) μ b H T →
      ∀ (N : ℕ) {l ε : ℝ}, 0 ≤ l → cosh (l * R) ≤ exp (l * ε) →
        μ.expect (fun ω ↦ if Escapes g K ε N T (H T ω) then (1 : ℝ) else 0) ≤
          2 * (cosh (l * R) / exp (l * ε)) ^ N := by
  have step (s : E) : ∃ p : FinDist A, ∀ b, ∀ l : ℝ, 0 ≤ l →
      p.expect (fun a ↦ cosh (l * Metric.infDist (s + g a b) K)) ≤
        cosh (l * Metric.infDist s K) * cosh (l * R) := by
    obtain ⟨u, hu, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hcl.isComplete hc s
    obtain ⟨p, ht⟩ := hr _ (cone_projection_polar hc hz hs hu hp).2
    have hd : ‖s - u‖ = Metric.infDist s K := by
      simp only [hp, Metric.infDist_eq_iInf, dist_eq_norm]
    refine ⟨p, fun b l hl ↦ ?_⟩
    rw [← hd]
    refine (p.expect_mono _ _ fun a ↦ ?_).trans
      (expect_cosh_norm_add_le p (fun a ↦ g a b) (fun a ↦ hg a b) (ht b) hl)
    rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hl Metric.infDist_nonneg),
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hl
    have := Metric.infDist_le_dist_of_mem (x := s + g a b) hu
    rwa [dist_eq_norm, add_sub_right_comm] at this
  choose play hplay using step
  refine ⟨play, ?_⟩
  intro Ω _ μ b H T hH N l ε hl hle
  let r := cosh (l * R)
  let c := 2 * (r / exp (l * ε)) ^ N
  have hr0 : 0 < r := cosh_pos _
  have hc0 : 0 ≤ c := by positivity
  let V (n : ℕ) (h : List (A × B)) : ℝ := c * cosh (l * Metric.infDist (total g h) K) / r ^ n
  have hV (n : ℕ) (h) : 0 ≤ V n h :=
    div_nonneg (mul_nonneg hc0 (cosh_pos _).le) (pow_nonneg hr0.le n)
  let Φ (n : ℕ) (h : List (A × B)) : ℝ := if Escapes g K ε N n h then 1 else V n h
  have drift (n : ℕ) (hn : n ≤ T) : μ.expect (fun ω ↦ Φ n (H n ω)) ≤ c := by
    induction n with
    | zero =>
      rw [← FinDist.expect_const μ c]
      refine μ.expect_mono _ _ fun ω ↦ ?_
      simp only [Φ, hH.zero]
      split_ifs with h
      · obtain ⟨n, h₁, h₂, _⟩ := h
        obtain rfl : N = 0 := by omega
        simp only [c, pow_zero]
        norm_num
      · simp [V, Metric.infDist_zero_of_mem hz]
    | succ n ih =>
      refine le_trans ?_ (ih (Nat.le_of_succ_le hn))
      let f (h : List (A × B)) : ℝ :=
        if Escapes g K ε N n (h.take n) then 1 else V (n + 1) h
      have h₁ : μ.expect (fun ω ↦ Φ (n + 1) (H (n + 1) ω)) ≤
          μ.expect (fun ω ↦ f (H (n + 1) ω)) := by
        refine μ.expect_mono _ _ fun ω ↦ ?_
        simp only [Φ, f]
        split_ifs with h h' h'
        · exact le_rfl
        · obtain ⟨k, hk, hkn, hd⟩ := h
          rcases hkn.eq_or_lt with rfl | hlt
          · rw [List.take_of_length_le (hH.length_eq hn ω).le] at hd
            exact one_le_potential hl hr0 hle hk hd
          · have hkn' := Nat.le_of_lt_succ hlt
            exact (h' ⟨k, hk, hkn', by rwa [List.take_take, min_eq_left hkn']⟩).elim
        · obtain ⟨k, hk, hkn, hd⟩ := h'
          rw [List.take_take, min_eq_left hkn] at hd
          exact (h ⟨k, hk, hkn.trans (Nat.le_succ n), hd⟩).elim
        · exact le_rfl
      refine h₁.trans ?_
      rw [hH.draw n hn f]
      refine μ.expect_mono _ _ fun ω ↦ ?_
      have hlen := hH.length_eq (Nat.le_of_succ_le hn) ω
      have ht (z : A × B) : (H n ω ++ [z]).take n = H n ω := by
        rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
      simp only [f, Φ, ht]
      split_ifs with h
      · rw [FinDist.expect_const]
      · simp only [V, total_append_singleton]
        have hp := hplay (total g (H n ω)) (b n ω) l hl
        have hm := (play (total g (H n ω))).expect_smul (c / r ^ (n + 1))
          (fun a ↦ cosh (l * Metric.infDist (total g (H n ω) + g a (b n ω)) K))
        have he : (c / r ^ (n + 1)) • (fun a ↦
            cosh (l * Metric.infDist (total g (H n ω) + g a (b n ω)) K)) = fun a ↦
            c * cosh (l * Metric.infDist (total g (H n ω) + g a (b n ω)) K) / r ^ (n + 1) := by
          funext a
          rw [Pi.smul_apply, smul_eq_mul]
          ring
        rw [he, smul_eq_mul] at hm
        rw [hm]
        refine (mul_le_mul_of_nonneg_left hp (div_nonneg hc0 (pow_nonneg hr0.le _))).trans_eq ?_
        change c / r ^ (n + 1) * (_ * r) = _
        rw [pow_succ]
        field_simp
  refine le_trans (μ.expect_mono _ _ fun ω ↦ ?_) (drift T le_rfl)
  simp only [Φ]
  split_ifs
  · exact le_rfl
  · exact hV _ _

private theorem binEntropy_eq (p : ℝ) :
    binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

/-- The optimal tilt turns the exponential bound into the entropy bound. -/
private theorem cosh_div_exp_tilt {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    cosh ((log p - log (1 - p)) / 2) / exp ((log p - log (1 - p)) / 2 * (2 * p - 1)) =
      exp (binEntropy p) / 2 := by
  have e₁ : exp ((log p - log (1 - p)) / 2) =
      p * exp (binEntropy p) * exp ((log p - log (1 - p)) / 2 * (2 * p - 1)) := by
    calc
      _ = exp (log p + binEntropy p + (log p - log (1 - p)) / 2 * (2 * p - 1)) := by
        rw [binEntropy_eq]
        ring_nf
      _ = _ := by rw [exp_add, exp_add, exp_log h₀]
  have e₂ : exp (-((log p - log (1 - p)) / 2)) =
      (1 - p) * exp (binEntropy p) * exp ((log p - log (1 - p)) / 2 * (2 * p - 1)) := by
    calc
      _ = exp (log (1 - p) + binEntropy p + (log p - log (1 - p)) / 2 * (2 * p - 1)) := by
        rw [binEntropy_eq]
        ring_nf
      _ = _ := by rw [exp_add, exp_add, exp_log (sub_pos.2 h₁)]
  rw [div_eq_iff (exp_pos _).ne', cosh_eq, e₁, e₂]
  ring

open Classical in
/-- One feedback rule controls every round from `N` on at once. The first bound has the
fixed-horizon Hoeffding exponent. The second has the exact exponent of a fair coin.
Neither depends on the last round `T`. -/
theorem exists_anytime_strategy [CompleteSpace E] (hR : 0 < R) (hc : Convex ℝ K)
    (hcl : IsClosed K) (hz : 0 ∈ K) (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (g : A → B → E) (hg : ∀ a b, ‖g a b‖ ≤ R)
    (hr : ∀ r : E, (∀ k ∈ K, inner ℝ r k ≤ 0) →
      ∃ p : FinDist A, ∀ b, inner ℝ r (p.expect fun a ↦ g a b) ≤ 0) :
    ∃ play : E → FinDist A, ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (b : ℕ → Ω → B)
      (H : ℕ → Ω → List (A × B)) (T : ℕ),
      IsSampledPlay (fun h ↦ play (total g h)) μ b H T → ∀ (N : ℕ) {ε : ℝ}, 0 ≤ ε →
        μ.expect (fun ω ↦ if Escapes g K ε N T (H T ω) then (1 : ℝ) else 0) ≤
          2 * exp (-(N * ε ^ 2) / (2 * R ^ 2)) ∧
        (ε ≤ R → μ.expect (fun ω ↦ if Escapes g K ε N T (H T ω) then (1 : ℝ) else 0) ≤
          2 * (exp (binEntropy ((1 + ε / R) / 2)) / 2) ^ N) := by
  obtain ⟨play, h⟩ := exists_strategy_of_tilt hc hcl hz hs g hg hr
  refine ⟨play, ?_⟩
  intro Ω _ μ b H T hH N ε hε
  have hx : 0 ≤ ε / R := div_nonneg hε hR.le
  constructor
  · have hlR : ε / R ^ 2 * R = ε / R := by field_simp
    have hlε : ε / R ^ 2 * ε = (ε / R) ^ 2 := by field_simp
    have hcosh := cosh_le_exp_half_sq (ε / R)
    have hle : cosh (ε / R ^ 2 * R) ≤ exp (ε / R ^ 2 * ε) := by
      rw [hlR, hlε]
      exact hcosh.trans (exp_le_exp.2 (by linarith [sq_nonneg (ε / R)]))
    refine (h μ b H T hH N (div_nonneg hε (sq_nonneg R)) hle).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hexp : exp (-(N * ε ^ 2) / (2 * R ^ 2)) = exp (-(ε / R) ^ 2 / 2) ^ N := by
      rw [← exp_nat_mul]
      congr 1
      field_simp
    rw [hexp, hlR, hlε]
    refine pow_le_pow_left₀ (div_nonneg (cosh_pos _).le (exp_pos _).le) ?_ N
    rw [div_le_iff₀ (exp_pos _), ← exp_add]
    refine hcosh.trans_eq ?_
    ring_nf
  · intro hεR
    rcases hεR.eq_or_lt with rfl | hlt
    · have hlim : Filter.Tendsto (fun l : ℝ ↦ 2 * ((1 + exp (-(2 * ε) * l)) / 2) ^ N)
          Filter.atTop (nhds (2 * ((1 + 0) / 2) ^ N)) := by
        refine (((tendsto_const_nhds.add
          (tendsto_exp_atBot.comp ?_)).div_const 2).pow N).const_mul 2
        exact Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
      have hone : (1 + ε / ε) / 2 = 1 := by
        rw [div_self hR.ne']
        norm_num
      rw [hone, binEntropy_one, exp_zero]
      rw [add_zero] at hlim
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨0, fun l hl ↦ ?_⟩)
      have hexp : exp (-(l * ε)) ≤ exp (l * ε) := exp_le_exp.2 (by nlinarith)
      refine (h μ b H T hH N hl (by rw [cosh_eq]; linarith)).trans_eq ?_
      congr 2
      rw [cosh_eq, div_right_comm, add_div, div_self (exp_pos _).ne', ← exp_sub]
      ring_nf
    · have hx1 : ε / R < 1 := (div_lt_one hR).2 hlt
      let p := (1 + ε / R) / 2
      have hp₀ : 0 < p := by dsimp only [p]; linarith
      have hp₁ : p < 1 := by dsimp only [p]; linarith
      let θ := (log p - log (1 - p)) / 2
      have hθ : 0 ≤ θ := by
        have := log_le_log (by linarith : 0 < 1 - p) (by dsimp only [p]; linarith : 1 - p ≤ p)
        dsimp only [θ]
        linarith
      have hlR : θ / R * R = θ := div_mul_cancel₀ _ hR.ne'
      have hlε : θ / R * ε = θ * (2 * p - 1) := by
        dsimp only [p]
        ring
      have ht : cosh (θ / R * R) / exp (θ / R * ε) = exp (binEntropy p) / 2 := by
        rw [hlR, hlε]
        exact cosh_div_exp_tilt hp₀ hp₁
      have hle : cosh (θ / R * R) ≤ exp (θ / R * ε) := by
        rw [← div_le_one (exp_pos _), ht, div_le_one zero_lt_two]
        exact (exp_le_exp.2 binEntropy_le_log_two).trans_eq (exp_log zero_lt_two)
      have := h μ b H T hH N (div_nonneg hθ hR.le) hle
      rwa [ht] at this

/-! ## No rule does better

Matching pennies with target `{0}` is the extreme case. Whatever rule the learner uses,
some opponent makes the realized total at least as spread out as a fair coin does. -/

/-- Matching pennies: a match earns one and a mismatch loses one. -/
def pennies (a b : Bool) : ℝ := if a = b then 1 else -1

private def walk (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | n + 1, s => (walk f n (s + 1) + walk f n (s - 1)) / 2

private theorem walk_eq (f : ℝ → ℝ) (n : ℕ) (s : ℝ) : walk f n s =
    (∑ z ∈ Finset.antidiagonal n, (n.choose z.1 : ℝ) * f (s + z.1 - z.2)) / 2 ^ n := by
  induction n generalizing s with
  | zero => simp [walk]
  | succ n ih =>
    have h₁ : ∑ z ∈ Finset.antidiagonal n, (n.choose z.1 : ℝ) * f (s - 1 + z.1 - z.2) =
        ∑ z ∈ Finset.antidiagonal n, (n.choose z.1 : ℝ) * f (s + z.1 - (z.2 + 1 : ℕ)) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [show s - 1 + (z.1 : ℝ) - z.2 = s + z.1 - (z.2 + 1 : ℕ) by push_cast; ring]
    have h₂ : ∑ z ∈ Finset.antidiagonal n, (n.choose z.1 : ℝ) * f (s + 1 + z.1 - z.2) =
        ∑ z ∈ Finset.antidiagonal n, (n.choose z.2 : ℝ) * f (s + (z.1 + 1 : ℕ) - z.2) :=
      Finset.sum_congr rfl fun z hz ↦ by
        rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hz).symm,
          show s + 1 + (z.1 : ℝ) - z.2 = s + (z.1 + 1 : ℕ) - z.2 by push_cast; ring]
    rw [walk, ih, ih, h₁, h₂,
      Finset.sum_antidiagonal_choose_succ_mul (fun i j ↦ f (s + i - j)) n, pow_succ]
    ring

/-- Against every learner rule some opponent does at least as well as a fair coin on the
round-`N` total, for any test `f`. -/
theorem exists_opponent_ge_fair (σ : List (Bool × Bool) → FinDist Bool) (N : ℕ)
    (f : ℝ → ℝ) :
    ∃ opp : List (Bool × Bool) → Bool, ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
      (H : ℕ → Ω → List (Bool × Bool)) (T : ℕ), N ≤ T →
      IsSampledPlay σ μ (fun n ω ↦ opp (H n ω)) H T →
      (∑ z ∈ Finset.antidiagonal N, (N.choose z.1 : ℝ) * f (z.1 - z.2)) / 2 ^ N ≤
        μ.expect (fun ω ↦ f (total pennies (H N ω))) := by
  have step (h : List (Bool × Bool)) : ∃ b,
      (walk f (N - (h.length + 1)) (total pennies h + 1) +
        walk f (N - (h.length + 1)) (total pennies h - 1)) / 2 ≤
      (σ h).expect fun a ↦ walk f (N - (h.length + 1)) (total pennies h + pennies a b) := by
    by_contra! hcon
    have ht := hcon true
    have hf := hcon false
    have hone := (σ h).sum_one
    rw [Fintype.sum_bool] at hone
    rw [FinDist.expect_eq_sum, Fintype.sum_bool] at ht hf
    simp only [pennies, smul_eq_mul, ite_true, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, ← sub_eq_add_neg] at ht hf
    rw [← eq_sub_iff_add_eq'] at hone
    rw [hone] at ht hf
    linarith
  choose opp hopp using step
  refine ⟨opp, ?_⟩
  intro Ω _ μ H T hT hH
  have mono (n : ℕ) (hn : n ≤ N) :
      walk f N 0 ≤ μ.expect (fun ω ↦ walk f (N - n) (total pennies (H n ω))) := by
    induction n with
    | zero => simp only [hH.zero, total_nil, Nat.sub_zero, FinDist.expect_const, le_refl]
    | succ n ih =>
      refine (ih (Nat.le_of_succ_le hn)).trans ?_
      rw [hH.draw n (by omega) (fun h ↦ walk f (N - (n + 1)) (total pennies h))]
      refine μ.expect_mono _ _ fun ω ↦ ?_
      have h := hopp (H n ω)
      rw [hH.length_eq (by omega) ω] at h
      simp only [total_append_singleton]
      rwa [show N - n = N - (n + 1) + 1 by omega, walk]
  have h := mono N le_rfl
  rw [walk_eq] at h
  simpa only [zero_add, Nat.sub_self, walk] using h

private theorem factorial_mul_pow_le (k j : ℕ) :
    k.factorial * k ^ j ≤ j.factorial * k ^ k := by
  rcases le_total k j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ = k.factorial * k ^ d * k ^ k := by ring
      _ ≤ k.factorial * (k + 1) ^ d * k ^ k := by gcongr; exact Nat.le_succ k
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_mul_pow_le_factorial)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ = j.factorial * (j + 1).ascFactorial d * (j + d) ^ j := by
        rw [Nat.factorial_mul_ascFactorial]
      _ ≤ j.factorial * (j + d) ^ d * (j + d) ^ j := by
        gcongr
        exact Nat.ascFactorial_le_pow_add j d
      _ = _ := by ring

private theorem choose_term_le {i j k m : ℕ} (h : i + j = k + m) :
    (i + j).choose i * (k ^ i * m ^ j) ≤ (k + m).choose k * (k ^ k * m ^ m) := by
  have hp : 0 < i.factorial * j.factorial * (k.factorial * m.factorial) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hp
  calc
    _ = ((i + j).choose i * i.factorial * j.factorial) *
        ((k.factorial * k ^ i) * (m.factorial * m ^ j)) := by ring
    _ = (k + m).factorial * ((k.factorial * k ^ i) * (m.factorial * m ^ j)) := by
      rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial, h]
    _ ≤ (k + m).factorial * ((i.factorial * k ^ k) * (j.factorial * m ^ m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (factorial_mul_pow_le k i)
        (factorial_mul_pow_le m j))
    _ = ((k + m).choose k * k.factorial * m.factorial) *
        ((i.factorial * k ^ k) * (j.factorial * m ^ m)) := by
      rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
    _ = _ := by ring

private theorem exp_mul_log_div (n k : ℕ) (hn : 0 < n) :
    exp (k * log (n / k)) * (k : ℝ) ^ k = (n : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [exp_nat_mul, exp_log (div_pos hn' hk'), ← mul_pow, div_mul_cancel₀ _ hk'.ne']

/-- The largest of the `N + 1` binomial terms carries at least its share of the mass. -/
theorem exp_binEntropy_pow_le_choose {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    exp (binEntropy (k / N)) ^ N ≤ (N + 1) * N.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsum : (k + m) ^ (k + m) ≤ (k + m + 1) * ((k + m).choose k * (k ^ k * m ^ m)) := by
    rw [(Commute.all k m).add_pow']
    refine (Finset.sum_le_card_nsmul _ _ ((k + m).choose k * (k ^ k * m ^ m))
      fun z hz ↦ ?_).trans_eq ?_
    · have hz' := Finset.mem_antidiagonal.1 hz
      rw [smul_eq_mul]
      nth_rw 1 [← hz']
      exact choose_term_le hz'
    · rw [Finset.Nat.card_antidiagonal, smul_eq_mul]
  have hpow (j : ℕ) : (0 : ℝ) < (j : ℝ) ^ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact pow_pos (Nat.cast_pos.2 hj) j
  have hN' : ((k + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hq : 1 - (k : ℝ) / (k + m : ℕ) = m / (k + m : ℕ) := by
    rw [eq_div_iff hN', sub_mul, div_mul_cancel₀ _ hN']
    push_cast
    ring
  have he : exp (binEntropy (k / (k + m : ℕ))) ^ (k + m) * ((k : ℝ) ^ k * (m : ℝ) ^ m) =
      ((k + m : ℕ) : ℝ) ^ (k + m) := by
    have hl (j : ℕ) : log ((j : ℝ) / (k + m : ℕ)) = -log ((k + m : ℕ) / j) := by
      rw [← log_inv, inv_div]
    have hH : ((k + m : ℕ) : ℝ) * binEntropy (k / (k + m : ℕ)) =
        k * log ((k + m : ℕ) / k) + m * log ((k + m : ℕ) / m) := by
      rw [binEntropy_eq, hq, hl k, hl m]
      generalize log (((k + m : ℕ) : ℝ) / k) = x
      generalize log (((k + m : ℕ) : ℝ) / m) = y
      field_simp
      ring
    rw [← exp_nat_mul, hH, exp_add, mul_mul_mul_comm, exp_mul_log_div _ _ hN,
      exp_mul_log_div _ _ hN, pow_add]
  refine le_of_mul_le_mul_right ?_ (mul_pos (hpow k) (hpow m))
  rw [he]
  have := (Nat.cast_le (α := ℝ)).2 hsum
  push_cast at this ⊢
  linarith

open Classical in
/-- At every level `ε = (2 * k - N) / N` of matching pennies, every learner rule meets an
opponent who forces an escape with probability at least `2 * N.choose k / 2 ^ N`. This is
within the factor `N + 1` of the bound in `exists_anytime_strategy`, and equal to it when
`k = N`. -/
theorem exists_opponent_escapes (σ : List (Bool × Bool) → FinDist Bool) {N k : ℕ}
    (hk : k ≤ N) (hN : N < 2 * k) :
    ∃ opp : List (Bool × Bool) → Bool, ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
      (H : ℕ → Ω → List (Bool × Bool)) (T : ℕ), N ≤ T →
      IsSampledPlay σ μ (fun n ω ↦ opp (H n ω)) H T →
      2 * (exp (binEntropy ((1 + (2 * k - N) / N) / 2)) / 2) ^ N / (N + 1) ≤
        2 * N.choose k / 2 ^ N ∧
      2 * N.choose k / 2 ^ N ≤ μ.expect (fun ω ↦
        if Escapes pennies {0} ((2 * k - N) / N) N T (H T ω) then (1 : ℝ) else 0) := by
  have hN0 : 0 < N := by omega
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  let f (s : ℝ) : ℝ := if 2 * (k : ℝ) - N ≤ |s| then 1 else 0
  have hf (s) : 0 ≤ f s := by
    simp only [f]
    split_ifs <;> norm_num
  obtain ⟨opp, hopp⟩ := exists_opponent_ge_fair σ N f
  refine ⟨opp, ?_⟩
  intro Ω _ μ H T hT hH
  constructor
  · have hp : (1 + (2 * k - N) / N) / 2 = (k : ℝ) / N := by
      field_simp
      ring
    have h := exp_binEntropy_pow_le_choose hN0 hk
    rw [hp, div_pow, div_le_iff₀ (by positivity)]
    calc
      _ = 2 * exp (binEntropy (k / N)) ^ N / 2 ^ N := by ring
      _ ≤ 2 * ((N + 1) * N.choose k) / 2 ^ N := by gcongr
      _ = _ := by ring
  · have hcast : ((N - k : ℕ) : ℝ) = N - k := Nat.cast_sub hk
    have hlt : (N : ℝ) < 2 * k := by exact_mod_cast hN
    have hpair : 2 * (N.choose k : ℝ) ≤
        ∑ z ∈ Finset.antidiagonal N, (N.choose z.1 : ℝ) * f (z.1 - z.2) := by
      have hne : (k, N - k) ≠ (N - k, k) := fun h ↦ by
        have := congrArg Prod.fst h
        dsimp only at this
        omega
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (s := {(k, N - k), (N - k, k)}) ?_ fun z _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf _))
      · have f₁ : f (k - (N - k)) = 1 := ite_eq_left (by
          rw [abs_of_nonneg (by linarith)]
          linarith)
        have f₂ : f (N - k - k) = 1 := ite_eq_left (by
          rw [abs_of_nonpos (by linarith)]
          linarith)
        rw [Finset.sum_pair hne]
        dsimp only
        rw [hcast, f₁, f₂, Nat.choose_symm hk]
        ring
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_antidiagonal]
        rcases hz with rfl | rfl <;> dsimp only <;> omega
    refine (div_le_div_of_nonneg_right hpair (by positivity)).trans
      ((hopp μ H T hT hH).trans (μ.expect_mono _ _ fun ω ↦ ?_))
    simp only [f]
    split_ifs with h h'
    · exact le_rfl
    · refine (h' ⟨N, le_rfl, hT, ?_⟩).elim
      rw [hH.take_eq hT le_rfl ω, Metric.infDist_singleton, dist_zero_right, norm_eq_abs,
        mul_div_cancel₀ _ hN']
      exact h
    · exact zero_le_one
    · exact le_rfl

end MathEconLib.GameTheory.Approachability
