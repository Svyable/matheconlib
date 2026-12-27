/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.MultichainRisk
public import MathEconLib.Probability.FinDist.MarkovGain
import MathEconLib.Probability.FinDist.Poisson
import MathEconLib.Probability.FinDist.StationaryEnergy
import Mathlib.Tactic.Ring

/-!
# Regime selection from arbitrary initial states

Even a deterministic initial state can lead to several permanent gains.
Projecting the squared gain onto harmonic functions captures the missing
risk. A second Poisson equation bounds the second-moment error by a
constant times the horizon, uniformly in the initial law.
-/

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α : Type*} [Fintype α] {P : α → FinDist α} {r g v h : α → ℝ}

private theorem plusE (p : FinDist α) (f b : α → ℝ) :
    p.expect (fun i ↦ f i + b i) = p.expect f + p.expect b := p.expect_add f b

private theorem scaleE (p : FinDist α) (a : ℝ) (f : α → ℝ) :
    p.expect (fun i ↦ a * f i) = a * p.expect f := p.expect_smul a f

private theorem boundE (p : FinDist α) (f : α → ℝ) {B : ℝ} (b : ∀ i, |f i| ≤ B) :
    |p.expect f| ≤ B := by
  simpa only [expect_const, sub_zero] using p.abs_expect_sub_le_of_forall f (fun _ ↦ 0)
    (C := B) fun i ↦ by simpa only [sub_zero] using b i

-- Multiplying the Poisson difference by a harmonic gain preserves zero
-- stationary means, even if the gain changes along transient edges.
private theorem mixed_bias (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    {w : α → ℝ} (hw : ∀ i, g i ^ 2 + ((P i).expect w - w i) = h i) :
    ∃ u : α → ℝ, ∀ i, r i * g i + ((P i).expect u - u i) = h i := by
  obtain ⟨b, hb⟩ : ∃ b : α → ℝ, ∀ i, (r i * g i - g i ^ 2) +
      ((P i).expect b - b i) = 0 := by
    apply (exists_poisson_iff P (fun i ↦ r i * g i - g i ^ 2) 0).mpr
    intro μ hμ
    have e (i : α) (hi : 0 < μ.pmf i) :
        r i * g i - g i ^ 2 = g i * v i - (P i).expect (fun j ↦ g j * v j) := by
      have k : (P i).expect (fun j ↦ g j * v j) = g i * (P i).expect v := by
        rw [← scaleE, expect_eq_sum_support, expect_eq_sum_support]
        apply Finset.sum_congr rfl
        intro j hj
        rw [eq_on_stationary_edges_of_harmonic hμ (fun a _ ↦ hg a) hi
          (Finset.mem_filter.mp hj).2]
      rw [k, show r i = g i - ((P i).expect v - v i) by linarith only [hv i]]
      ring
    calc
      _ = μ.expect (fun i ↦ g i * v i - (P i).expect (fun j ↦ g j * v j)) := by
        rw [expect_eq_sum_support, expect_eq_sum_support]
        exact Finset.sum_congr rfl fun i hi ↦ congrArg _ (e i (Finset.mem_filter.mp hi).2)
      _ = 0 := by rw [expect_sub, ← expect_finMixture, hμ, sub_self]
  refine ⟨b + w, fun i ↦ ?_⟩
  rw [expect_add, Pi.add_apply]
  linarith only [hb i, hw i]

private theorem size (f : α → ℝ) (i : α) : |f i| ≤ ∑ j, |f j| :=
  Finset.single_le_sum (f := fun j ↦ |f j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private theorem second_bound (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (hh : ∀ i, (P i).expect h = h i)
    {u : α → ℝ} (hu : ∀ i, r i * g i + ((P i).expect u - u i) = h i) :
    ∃ C : ℝ, ∀ (μ : FinDist α) (N : ℕ),
      |cumulativeRisk μ P r N - N ^ 2 * μ.expect h| ≤ N * C := by
  let V := ∑ i, |v i|
  let R := ∑ i, |r i|
  let U := ∑ i, |u i|
  let b := fun i ↦ r i ^ 2 + 2 * r i * (P i).expect v - h i - 2 * u i
  let B := ∑ i, |b i|
  let K := B + 2 * R * V
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let A (n : ℕ) (i : α) (z : ℝ) :=
    z ^ 2 + 2 * z * (n * g i + v i) + n ^ 2 * h i + 2 * n * u i
  have step (n : ℕ) (i : α) (z : ℝ) :
      (P i).expect (fun j ↦ A n j (z + r i)) = A (n + 1) i z + b i := by
    simp only [A, b, plusE, scaleE, expect_const, hg, hh, Nat.cast_succ]
    rw [show (P i).expect v = g i - r i + v i by linarith only [hv i],
      show (P i).expect u = h i - r i * g i + u i by linarith only [hu i]]
    ring
  have aux (n : ℕ) (i : α) (z : ℝ) :
      |cumulativeSquare P r n i z - A n i z| ≤ n * K + 2 * |z| * V := by
    induction n generalizing i z with
    | zero =>
      simp only [cumulativeSquare, A, Nat.cast_zero, zero_mul, zero_add, mul_zero,
        add_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [show z ^ 2 - (z ^ 2 + 2 * z * v i) = -(2 * z * v i) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (size v i) (mul_nonneg (by norm_num) (abs_nonneg _))
    | succ n ih =>
      have e := (P i).abs_expect_sub_le_of_forall
        (fun j ↦ cumulativeSquare P r n j (z + r i)) (fun j ↦ A n j (z + r i))
        (fun j ↦ ih j (z + r i))
      rw [step, sub_add_eq_sub_sub] at e
      rw [cumulativeSquare, Nat.cast_succ]
      have tri := abs_add_le ((P i).expect (fun j ↦ cumulativeSquare P r n j (z + r i)) -
        (A (n + 1) i z + b i)) (b i)
      rw [sub_add_eq_sub_sub, sub_add_cancel] at tri
      have hzr := mul_le_mul_of_nonneg_right
        ((abs_add_le z (r i)).trans (add_le_add_right (show |r i| ≤ R from size r i) |z|)) hV
      unfold K at *
      linarith only [e, tri, hzr, show |b i| ≤ B from size b i]
  refine ⟨K + 2 * U, fun μ N ↦ ?_⟩
  have point (i : α) : |cumulativeSquare P r N i 0 - N ^ 2 * h i| ≤ N * (K + 2 * U) := by
    have e := aux N i 0
    simp only [A, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add,
      abs_zero, add_zero] at e
    have l := mul_le_mul_of_nonneg_left (show |u i| ≤ U from size u i) (Nat.cast_nonneg (α := ℝ) N)
    rw [abs_le] at e ⊢
    constructor <;> linarith only [e.1, e.2, l,
      mul_le_mul_of_nonneg_left (le_abs_self (u i)) (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left (neg_le_abs (u i)) (Nat.cast_nonneg (α := ℝ) N)]
  unfold cumulativeRisk
  rw [← scaleE, ← expect_sub]
  exact boundE μ _ point

private theorem cast_limit : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt x
  exact (eventually_ge_atTop k).mono fun n hn ↦ hk.le.trans (Nat.cast_le.mpr hn)

public section

/-- Uniform linear remainder for the uncentered second moment. The
coefficient is the harmonic gain of g², not necessarily g² itself. -/
theorem regime_second_error (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (hh : ∀ i, (P i).expect h = h i)
    {w : α → ℝ} (hw : ∀ i, g i ^ 2 + ((P i).expect w - w i) = h i) :
    ∃ C : ℝ, ∀ (μ : FinDist α) (N : ℕ),
      |cumulativeRisk μ P r N - N ^ 2 * μ.expect h| ≤ N * C := by
  obtain ⟨u, hu⟩ := mixed_bias hg hv hw
  exact second_bound hg hv hh hu

/-- The additional risk revealed after the initial draw is nonnegative
state by state. -/
theorem gain_square_le_regime_second (hg : ∀ i, (P i).expect g = g i)
    (hh : ∀ i, (P i).expect h = h i)
    {w : α → ℝ} (hw : ∀ i, g i ^ 2 + ((P i).expect w - w i) = h i) (i : α) :
    g i ^ 2 ≤ h i := by
  let B := ∑ j, |w j|
  have aux (n : ℕ) (j : α) : (n : ℝ) * (g j ^ 2 - h j) ≤ w j + B := by
    induction n generalizing j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      linarith only [(abs_le.mp (show |w j| ≤ B from size w j)).1]
    | succ n ih =>
      have e := (P j).expect_mono (fun k ↦ (n : ℝ) * (g k ^ 2 - h k))
        (fun k ↦ w k + B) ih
      rw [scaleE, expect_sub, hh, plusE, expect_const] at e
      have sqj : g j ^ 2 ≤ (P j).expect (fun k ↦ g k ^ 2) := by
        have he := (P j).expect_nonneg (fun k ↦ (g k - g j) ^ 2) fun _ ↦ sq_nonneg _
        simp_rw [show ∀ k, (g k - g j) ^ 2 = g k ^ 2 - 2 * g j * g k + g j ^ 2 by
          intro k; ring] at he
        rw [plusE, expect_sub, scaleE, hg, expect_const] at he
        linarith only [he]
      rw [Nat.cast_succ]
      linarith only [e, hw j, mul_le_mul_of_nonneg_left sqj (Nat.cast_nonneg (α := ℝ) n)]
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt ((w i + B) / (g i ^ 2 - h i))
  exact (not_lt_of_ge (aux n i)) ((div_lt_iff₀ (sub_pos.mpr bad)).mp hn)

/-- From any initial law, limiting variance of average earnings is the
sum of initial gain variance and the expected additional regime uncertainty.
The finite-horizon mean in the variance is the actual mean at that horizon. -/
theorem regime_average_variance (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (hh : ∀ i, (P i).expect h = h i)
    {w : α → ℝ} (hw : ∀ i, g i ^ 2 + ((P i).expect w - w i) = h i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1)) :
    Tendsto (fun n : ℕ ↦ cumulativeRisk (d 0) P r n / (n : ℝ) ^ 2 -
        ((∑ t ∈ Finset.range n, (d t).expect r) / n) ^ 2) atTop
      (𝓝 ((d 0).expect (fun i ↦ (g i - (d 0).expect g) ^ 2) +
        (d 0).expect (fun i ↦ h i - g i ^ 2))) := by
  obtain ⟨C, b⟩ := regime_second_error hg hv hh hw
  let a := (d 0).expect h
  have close : ∀ᶠ n : ℕ in atTop,
      |cumulativeRisk (d 0) P r n / (n : ℝ) ^ 2 - a| ≤ C / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_sub' (pow_ne_zero 2 hp.ne'), abs_div, abs_of_pos (pow_pos hp 2)]
    refine (div_le_div_of_nonneg_right (b (d 0) n) (sq_nonneg _)).trans_eq ?_
    rw [sq, mul_div_mul_left _ _ hp.ne']
  have lo : Tendsto (fun n : ℕ ↦ a - C / n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub (cast_limit.const_div_atTop C)
  have hi : Tendsto (fun n : ℕ ↦ a + C / n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (cast_limit.const_div_atTop C)
  have lim : Tendsto (fun n : ℕ ↦ cumulativeRisk (d 0) P r n / (n : ℝ) ^ 2) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).1])
      (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).2])
  have e (μ : FinDist α) : μ.expect (fun i ↦ (g i - μ.expect g) ^ 2) +
      μ.expect (fun i ↦ h i - g i ^ 2) = μ.expect h - μ.expect g ^ 2 := by
    simp_rw [show ∀ i, (g i - μ.expect g) ^ 2 =
      g i ^ 2 - 2 * μ.expect g * g i + μ.expect g ^ 2 by intro i; ring]
    rw [plusE, expect_sub, scaleE, expect_const, expect_sub]
    ring
  rw [e]
  exact lim.sub ((average_reward_tendsto_gain P hg hv d hd).pow 2)

/-- The uncertainty left at each state equals the next gain innovation
variance plus the expected uncertainty at the next state. -/
theorem regime_entry_step (hg : ∀ i, (P i).expect g = g i)
    (hh : ∀ i, (P i).expect h = h i) (i : α) :
    h i - g i ^ 2 = (P i).expect (fun j ↦ (g j - g i) ^ 2) +
      (P i).expect (fun j ↦ h j - g j ^ 2) := by
  simp_rw [show ∀ j, (g j - g i) ^ 2 = g j ^ 2 - 2 * g i * g j + g i ^ 2 by
    intro j; ring]
  rw [plusE, expect_sub, scaleE, hg, expect_const, expect_sub, hh]
  ring

/-- At any horizon the sum of expected gain innovation variances and
the unresolved risk equals the initial regime selection risk. -/
theorem regime_entry_budget (hg : ∀ i, (P i).expect g = g i)
    (hh : ∀ i, (P i).expect h = h i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1)) (N : ℕ) :
    (∑ t ∈ Finset.range N, (d t).expect fun i ↦ (P i).expect fun j ↦ (g j - g i) ^ 2) +
      (d N).expect (fun i ↦ h i - g i ^ 2) = (d 0).expect (fun i ↦ h i - g i ^ 2) := by
  let f (i : α) := h i - g i ^ 2
  have e (t : ℕ) : (d t).expect (fun i ↦ (P i).expect fun j ↦ (g j - g i) ^ 2) =
      (d t).expect f - (d (t + 1)).expect f := by
    rw [← hd, expect_finMixture, ← expect_sub]
    exact congrArg (d t).expect (funext fun i ↦ eq_sub_iff_add_eq.mpr
      (regime_entry_step hg hh i).symm)
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun t ↦ (d t).expect f)]
  exact sub_add_cancel _ _

/-- The remaining risk tends to zero. Thus the entire entry component is
the sum of expected gain innovation variances along the evolving law. -/
theorem regime_entry_limit (hg : ∀ i, (P i).expect g = g i)
    (hh : ∀ i, (P i).expect h = h i)
    {w : α → ℝ} (hw : ∀ i, g i ^ 2 + ((P i).expect w - w i) = h i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1)) :
    Tendsto (fun N ↦ ∑ t ∈ Finset.range N,
      (d t).expect fun i ↦ (P i).expect fun j ↦ (g j - g i) ^ 2)
      atTop (𝓝 ((d 0).expect fun i ↦ h i - g i ^ 2)) := by
  let f := fun i ↦ h i - g i ^ 2
  let a (n : ℕ) := (d n).expect f
  have pos (n : ℕ) : 0 ≤ a n := (d n).expect_nonneg _ fun i ↦
    sub_nonneg.mpr (gain_square_le_regime_second hg hh hw i)
  have mono : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    unfold a
    rw [← hd, expect_finMixture]
    apply (d n).expect_mono
    intro i
    exact le_of_le_of_eq (le_add_of_nonneg_left
      ((P i).expect_nonneg (fun j ↦ (g j - g i) ^ 2) fun _ ↦ sq_nonneg _))
        (regime_entry_step hg hh i).symm
  have e (n : ℕ) : a n = (d (n + 1)).expect w - (d n).expect w := by
    rw [← hd, expect_finMixture, ← expect_sub]
    exact congrArg (d n).expect (funext fun i ↦ by unfold f; linarith only [hw i])
  let B := ∑ i, |w i|
  have le (n : ℕ) : (n : ℝ) * a n ≤ B + B := by
    calc
      _ = ∑ _t ∈ Finset.range n, a n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range n, a t :=
        Finset.sum_le_sum fun _ ht ↦ mono (Finset.mem_range.mp ht).le
      _ ≤ B + B := by
        simp_rw [e]
        rw [Finset.sum_range_sub (fun t ↦ (d t).expect w)]
        exact (le_abs_self _).trans ((abs_sub _ _).trans
          (add_le_add (boundE _ _ (size w)) (boundE _ _ (size w))))
  have lim : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (cast_limit.const_div_atTop (B + B)) (Eventually.of_forall pos) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ((mul_comm _ _).le.trans (le n))
  have t := (tendsto_const_nhds (x := a 0)).sub lim
  rw [sub_zero] at t
  exact t.congr' (Eventually.of_forall fun n ↦
    (eq_sub_iff_add_eq.mpr (regime_entry_budget hg hh d hd n)).symm)

/-- Every reward admits this decomposition. The variance of average
earnings minus the initial variance of the gain and all gain shocks
observed through time n converges to zero. -/
theorem exists_regime_risk_decomposition (P : α → FinDist α) (r : α → ℝ) :
    ∃ g v : α → ℝ, (∀ i, (P i).expect g = g i) ∧
      (∀ i, r i + ((P i).expect v - v i) = g i) ∧
      ∀ d : ℕ → FinDist α, (∀ n, finMixture (d n) P = d (n + 1)) →
        Tendsto (fun n : ℕ ↦ (cumulativeRisk (d 0) P r n / (n : ℝ) ^ 2 -
            ((∑ t ∈ Finset.range n, (d t).expect r) / n) ^ 2) -
          ((d 0).expect (fun i ↦ (g i - (d 0).expect g) ^ 2) +
            ∑ t ∈ Finset.range n, (d t).expect fun i ↦ (P i).expect fun j ↦ (g j - g i) ^ 2))
          atTop (𝓝 0) := by
  obtain ⟨⟨g,v⟩, ⟨hg,hv,_⟩, _⟩ := existsUnique_gain_bias P r
  obtain ⟨⟨h,w⟩, ⟨hh,hw,_⟩, _⟩ := existsUnique_gain_bias P (fun i ↦ g i ^ 2)
  refine ⟨g, v, hg, hv, fun d hd ↦ ?_⟩
  have a := regime_average_variance (g := g) (h := h) hg hv hh hw d hd
  have b := (tendsto_const_nhds (x := (d 0).expect (fun i ↦ (g i - (d 0).expect g) ^ 2))).add
    (regime_entry_limit (g := g) (h := h) hg hh hw d hd)
  simpa only [sub_self] using a.sub b

end

end MathEconLib.Probability.FinDist
