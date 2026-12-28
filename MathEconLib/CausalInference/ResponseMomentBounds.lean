/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-!
# Sharp causal response bounds from observed finite moments

A model is a probability distribution on a finite type of admissible latent
response types. The observed moment functions may depend on the selected
potential response and assigned regime. The feasible moment set is represented
by the existing mixed linear programming API, with one normalization row.
An affine readout of the observed moments provides an exact attainable upper
or lower certificate for the mean treatment effect. These are finite model
identification results, not sampling or observational causal assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathEconLib.CausalInference

open MathEconLib.Probability
open MathEconLib.Optimization.FiniteLP

variable {I J : Type*} [Fintype I] [Fintype J]

private def rows (m : J → I → ℝ) : Matrix (Unit ⊕ J) I ℝ :=
  Sum.elim (fun _ _ => 1) m

private def rhs (b : J → ℝ) : Unit ⊕ J → ℝ := Sum.elim (fun _ => 1) b

private theorem dot_expect (d : FinDist I) (c : I → ℝ) :
    dotProduct c d.pmf = d.expect c := by
  simp only [FinDist.expect, dotProduct, smul_eq_mul, mul_comm]

omit [Fintype J] in
private theorem balanced_of_moments (d : FinDist I) (m : J → I → ℝ) (b : J → ℝ)
    (hd : ∀ j, d.expect (m j) = b j) :
    Balanced (0 : Matrix (Fin 0) I ℝ) 0 (rows m) (rhs b) d.pmf := by
  refine ⟨⟨d.nonneg, fun r => Fin.elim0 r⟩, ?_⟩
  intro k
  rcases k with u | j
  · simp [rows, rhs, Matrix.mulVec, dotProduct]
  · simpa [rows, rhs, Matrix.mulVec, dot_expect] using hd j

private def lawOfBalanced (m : J → I → ℝ) (b : J → ℝ) (x : I → ℝ)
    (hx : Balanced (0 : Matrix (Fin 0) I ℝ) 0 (rows m) (rhs b) x) : FinDist I :=
  ⟨x, hx.1.1, by
    simpa [rows, rhs, Matrix.mulVec, dotProduct] using hx.2 (.inl ())⟩

omit [Fintype J] in
private theorem lawOfBalanced_moments (m : J → I → ℝ) (b : J → ℝ) (x : I → ℝ)
    (hx : Balanced (0 : Matrix (Fin 0) I ℝ) 0 (rows m) (rhs b) x) (j : J) :
    (lawOfBalanced m b x hx).expect (m j) = b j := by
  rw [← dot_expect]
  exact hx.2 (.inr j)

/-- A feasible finite observed-moment system has an attaining upper mean-value
certificate: an affine combination of observed moments majorizes the target
on every admissible response type and is exact at the maximizing law. -/
theorem exists_sharp_moment_upper (m : J → I → ℝ) (b : J → ℝ) (c : I → ℝ)
    (h : ∃ d : FinDist I, ∀ j, d.expect (m j) = b j) :
    ∃ d : FinDist I, ∃ z : ℝ, ∃ q : J → ℝ,
      (∀ j, d.expect (m j) = b j) ∧
      (∀ i, c i ≤ z + ∑ j, q j * m j i) ∧
      d.expect c = z + ∑ j, q j * b j ∧
      ∀ e : FinDist I, (∀ j, e.expect (m j) = b j) → e.expect c ≤ d.expect c := by
  obtain ⟨d0, hd0⟩ := h
  have hb : ∃ M, ∀ x, Balanced (0 : Matrix (Fin 0) I ℝ) 0 (rows m) (rhs b) x →
      dotProduct c x ≤ M := by
    refine ⟨∑ i, |c i|, ?_⟩
    intro x hx
    let e := lawOfBalanced m b x hx
    apply Finset.sum_le_sum
    intro i _
    have he : x i ≤ 1 := e.pmf_le_one i
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hx.1.1 i)).trans
      (by simpa using mul_le_mul_of_nonneg_left he (abs_nonneg (c i)))
  obtain ⟨x, p, q, hx, hq, he⟩ := strong_mixed
    (c := c) (balanced_of_moments d0 m b hd0) hb
  let d := lawOfBalanced m b x hx
  refine ⟨d, q (.inl ()), fun j => q (.inr j),
    lawOfBalanced_moments m b x hx, ?_, ?_, ?_⟩
  · intro i
    have hi := hq.2 i
    change c i ≤ (∑ r : Fin 0, (0 : ℝ) * p r) +
      ∑ k : Unit ⊕ J, rows m k i * q k at hi
    simpa [rows, Fintype.sum_sum_type, mul_comm] using hi
  · rw [← dot_expect]
    change dotProduct c x = _
    simpa [rhs, dotProduct, Fintype.sum_sum_type, mul_comm] using he
  · intro e hem
    have hweak := weak_mixed (balanced_of_moments e m b hem) hq
    rw [← he] at hweak
    rw [← dot_expect, ← dot_expect]
    exact hweak

/-- The matching lower certificate is obtained by pricing the negative
target. The observation equations and admissible response types are unchanged. -/
theorem exists_sharp_moment_lower (m : J → I → ℝ) (b : J → ℝ) (c : I → ℝ)
    (h : ∃ d : FinDist I, ∀ j, d.expect (m j) = b j) :
    ∃ d : FinDist I, ∃ z : ℝ, ∃ q : J → ℝ,
      (∀ j, d.expect (m j) = b j) ∧
      (∀ i, z + ∑ j, q j * m j i ≤ c i) ∧
      d.expect c = z + ∑ j, q j * b j ∧
      ∀ e : FinDist I, (∀ j, e.expect (m j) = b j) → d.expect c ≤ e.expect c := by
  obtain ⟨d, z, q, hd, hprice, hvalue, hmax⟩ := exists_sharp_moment_upper m b (-c) h
  have hneg (e : FinDist I) : e.expect (-c) = -e.expect c := by
    simp only [FinDist.expect, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  refine ⟨d, -z, -q, hd, ?_, ?_, ?_⟩
  · intro i
    have hi := hprice i
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hi ⊢
    linarith
  · rw [hneg] at hvalue
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  · intro e hem
    have hi := hmax e hem
    rw [hneg, hneg] at hi
    linarith

/-- For binary treatment, use observed moments of the selected outcome and
assigned regime. A pointwise affine certificate bounds the actual mean
potential-outcome contrast and is attained by a compatible response law. -/
theorem exists_sharp_treatment_effect_upper (Y : PotentialResponse Bool I ℝ) (a : I → Bool)
    (f : J → Bool → ℝ → ℝ) (b : J → ℝ)
    (h : ∃ d : FinDist I, ∀ j,
      d.expect (fun i => f j (a i) (Y.select a i)) = b j) :
    ∃ d : FinDist I, ∃ z : ℝ, ∃ q : J → ℝ,
      (∀ j, d.expect (fun i => f j (a i) (Y.select a i)) = b j) ∧
      (∀ i, Y true i - Y false i ≤
        z + ∑ j, q j * f j (a i) (Y.select a i)) ∧
      d.expect (fun i => Y true i - Y false i) = z + ∑ j, q j * b j ∧
      ∀ e : FinDist I, (∀ j, e.expect (fun i => f j (a i) (Y.select a i)) = b j) →
        e.expect (fun i => Y true i - Y false i) ≤ d.expect (fun i => Y true i - Y false i) :=
  exists_sharp_moment_upper (fun j i => f j (a i) (Y.select a i)) b
    (fun i => Y true i - Y false i) h

end MathEconLib.CausalInference
