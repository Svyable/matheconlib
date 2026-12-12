/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp subsidy for finite quadratic market scoring

This is the finite Brier application of Hanson's market scoring mechanism
(*Combinatorial Information Market Design*, 2003). Forecasts are probability
vectors. A trade pays the difference of the two realized scores. The budget
is the worst possible cumulative payout, without restrictions on trades.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.BrierMarket

variable {Ω : Type*} [Fintype Ω]

/-- The squared Euclidean norm in score units. -/
def sqNorm (p : Ω → ℝ) : ℝ := ∑ i, (p i) ^ 2

/-- The quadratic reward, with score range normalized to `[-1, 1]`. -/
def score (p : FinDist Ω) (i : Ω) : ℝ := 2 * p i - sqNorm p

/-- The realized amount paid to a trader who moves the quote from `r` to `q`. -/
def payout (r q : FinDist Ω) (i : Ω) : ℝ := score q i - score r i

/-- A trader's expected payment is the improvement in squared error to their belief. -/
theorem expected_payout (b r q : FinDist Ω) :
    b.expect (payout r q) = sqNorm (fun i => b i - r i) -
      sqNorm (fun i => b i - q i) := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul, FinDist.pmf_eq_coe]
  have hsum : (∑ i, b i) = 1 := b.sum_one
  simp only [payout, score, sqNorm] at *
  calc
    _ = ∑ i, (2 * (b i * q i) - 2 * (b i * r i) +
          b i * ((∑ j, (r j)^2) - ∑ j, (q j)^2)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      conv_rhs =>
        congr
        · enter [2, i]; rw [sub_sq]
        · enter [2, i]; rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring

/-- Reporting the belief is strictly better in expectation than any different quote. -/
theorem expected_payout_lt_truthful (b r q : FinDist Ω) (hne : q ≠ b) :
    b.expect (payout r q) < b.expect (payout r b) := by
  rw [expected_payout, expected_payout]
  have hz : sqNorm (fun i => b i - b i) = 0 := by simp [sqNorm]
  rw [hz]
  apply sub_lt_sub_left
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ q i := by
    by_contra h
    push Not at h
    exact hne (FinDist.ext _ _ fun i => (h i).symm)
  calc
    0 < (b i - q i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    _ ≤ sqNorm (fun i => b i - q i) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (b j - q j)) (Finset.mem_univ i)

/-- The realized payments along a finite history sum to one endpoint payment. -/
theorem sum_payout (path : ℕ → FinDist Ω) (i : Ω) (t : ℕ) :
    ∑ s ∈ Finset.range t, payout (path s) (path (s + 1)) i =
      payout (path 0) (path t) i := by
  induction t with
  | zero => simp [payout]
  | succ t ih => rw [Finset.sum_range_succ, ih]; simp only [payout]; ring

private theorem score_le_one (q : FinDist Ω) (i : Ω) : score q i ≤ 1 := by
  have h : (q i)^2 ≤ sqNorm q :=
    Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
  unfold score
  nlinarith [sq_nonneg (q i - 1)]

/-- A quote is budgeted by `B` if every possible single update pays at most `B`
on each outcome. By `sum_payout` this also budgets arbitrary trade histories. -/
def IsBudget (r : FinDist Ω) (B : ℝ) : Prop :=
  ∀ q : FinDist Ω, ∀ i, payout r q i ≤ B

/-- A one-update budget certifies the same cap along every finite history. -/
theorem history_budget (path : ℕ → FinDist Ω) {B : ℝ}
    (hB : IsBudget (path 0) B) (i : Ω) (t : ℕ) :
    ∑ s ∈ Finset.range t, payout (path s) (path (s + 1)) i ≤ B := by
  rw [sum_payout]
  exact hB (path t) i

/-- Reporting a point mass on the realized outcome earns the maximum score. -/
theorem score_pure [DecidableEq Ω] (i : Ω) : score (FinDist.pure i) i = 1 := by
  norm_num [score, sqNorm, FinDist.pure_apply, apply_ite (fun x : ℝ => x ^ 2)]

/-- At fixed opening quote, the least probable outcome determines the sharp budget. -/
theorem isBudget_iff (r : FinDist Ω) (j : Ω)
    (hj : ∀ i, r j ≤ r i) (B : ℝ) :
    IsBudget r B ↔ 1 + sqNorm r - 2 * r j ≤ B := by
  classical
  constructor
  · intro h
    have hb := h (FinDist.pure j) j
    rw [payout, score_pure, score] at hb
    linarith
  · intro h q i
    have hs := score_le_one q i
    have hj' := hj i
    unfold payout
    change score q i - (2 * r i - sqNorm r) ≤ B
    linarith

private theorem variance_uniform [Nonempty Ω] (r : FinDist Ω) :
    sqNorm (fun i => r i - (FinDist.uniform : FinDist Ω) i) =
      sqNorm r - 1 / (Fintype.card Ω : ℝ) := by
  have hk : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ i, r i) = 1 := r.sum_one
  let u : ℝ := 1 / (Fintype.card Ω : ℝ)
  simp only [sqNorm, FinDist.uniform_apply, ← one_div]
  change (∑ i, (r i - u)^2) = (∑ i, (r i)^2) - u
  calc
    _ = (∑ i, (r i)^2) - (∑ i, r i) * (2*u) + (Fintype.card Ω : ℝ)*u^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hsum]; dsimp [u]; field_simp; ring

theorem uniform_budget [Nonempty Ω] :
    IsBudget (FinDist.uniform : FinDist Ω) (1 - 1 / (Fintype.card Ω : ℝ)) := by
  obtain ⟨i⟩ := ‹Nonempty Ω›
  apply (isBudget_iff FinDist.uniform i (fun _ => le_rfl) _).2
  have h := variance_uniform (FinDist.uniform : FinDist Ω)
  have hz : sqNorm (fun i : Ω => (FinDist.uniform : FinDist Ω) i - FinDist.uniform i) = 0 := by
    simp [sqNorm]
  rw [hz] at h
  rw [FinDist.uniform_apply, ← one_div]
  linarith

/-- No opening quote can beat `1 - 1/k`; equality is attained only by the
uniform quote, including the one-outcome case. -/
theorem sharp_uniform_minimax [Nonempty Ω] {r : FinDist Ω}
    {B : ℝ} (hB : IsBudget r B) :
    1 - 1 / (Fintype.card Ω : ℝ) ≤ B ∧
      (B = 1 - 1 / (Fintype.card Ω : ℝ) → r = FinDist.uniform) := by
  have hpoint (i : Ω) : 1 + sqNorm r - 2 * r i ≤ B := by
    classical
    have hb := hB (FinDist.pure i) i
    rw [payout, score_pure, score] at hb
    linarith
  let k : ℝ := Fintype.card Ω
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, r i) = 1 := r.sum_one
  have havg : 1 + sqNorm r - 2 / k ≤ B := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun i _ => hpoint i)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hsum, mul_one] at h
    have he : (1 + sqNorm r - 2 / k) * k = k * (1 + sqNorm r) - 2 := by
      field_simp
    apply le_of_mul_le_mul_right _ hk
    rw [he]
    simpa [k, mul_comm B] using h
  have htwo : 2 / k = 2 * (1 / k) := by ring
  rw [htwo] at havg
  have hv := variance_uniform r
  have hn : 0 ≤ sqNorm (fun i => r i - FinDist.uniform i) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm : 1 / k ≤ sqNorm r := by dsimp [k]; linarith
  refine ⟨by change 1 - 1 / k ≤ B; linarith, ?_⟩
  intro hbe
  have hz : sqNorm (fun i => r i - FinDist.uniform i) = 0 := by
    change B = 1 - 1 / k at hbe
    change sqNorm (fun i => r i - FinDist.uniform i) = sqNorm r - 1 / k at hv
    linarith
  apply FinDist.ext
  intro i
  change r i = (FinDist.uniform : FinDist Ω) i
  have h := Finset.single_le_sum (s := (Finset.univ : Finset Ω))
    (f := fun j => (r j - FinDist.uniform j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change (r i - FinDist.uniform i) ^ 2 ≤ sqNorm (fun i => r i - FinDist.uniform i) at h
  rw [hz] at h
  nlinarith

end MathEconLib.BrierMarket
