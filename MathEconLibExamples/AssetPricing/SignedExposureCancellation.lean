/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localized quadratic cancellation of signed exposures

Inspired by the marked-cycle cancellation question in takkyu2/mott-winding-lean,
revision dd73f1d12dbf092341e874f9b71236dbe1f1932c (Apache 2.0).
This development is independent finite-real algebra, not a port of its physical model.
The second moments here are uncentered; for centered exposures they are variances.
No independence, stochastic dynamics, or empirical interpretation is assumed.
-/

@[expose] public section

noncomputable section

open BigOperators MathEconLib.Probability

namespace MathEconLibExamples.SignedExposure

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- Net signed exposure. -/
def net (x : I → ℝ) : ℝ := ∑ i, x i

/-- Gross diagonal second moment for a selected set of accounts. -/
def gross (A : Finset I) (x : I → ℝ) : ℝ := ∑ i ∈ A, x i ^ 2

/-- Ordered cross exposures, with each unordered pair contributing twice. -/
noncomputable def cross (x : I → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j ∈ Finset.univ.erase i, x i * x j

/-- The sum of absolute marked-row residuals, not the absolute aggregate residual. -/
def residual (A : Finset I) (x : I → ℝ) : ℝ := ∑ i ∈ A, |x i * net x|

/-- Each diagonal plus its ordered cross row equals its exposure times the net. -/
theorem row_identity [DecidableEq I] (x : I → ℝ) (i : I) :
    x i ^ 2 + (∑ j ∈ Finset.univ.erase i, x i * x j) = x i * net x := by
  rw [net, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]

/-- Net squared exposure is the sum of the diagonal and ordered cross terms. -/
theorem net_sq_eq_gross_add_cross (x : I → ℝ) :
    net x ^ 2 = gross Finset.univ x + cross x := by
  classical
  unfold gross cross
  rw [← Finset.sum_add_distrib]
  simp_rw [row_identity]
  rw [← Finset.sum_mul, ← net, sq]

omit [Fintype I] in
theorem gross_nonneg (A : Finset I) (x : I → ℝ) : 0 ≤ gross A x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem residual_nonneg (A : Finset I) (x : I → ℝ) : 0 ≤ residual A x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- A sharp localized quadratic bound, including an empty set of accounts. -/
theorem residual_sq_le (A : Finset I) (x : I → ℝ) :
    residual A x ^ 2 ≤ (A.card : ℝ) * gross A x * net x ^ 2 := by
  have hs : (∑ i ∈ A, |x i|) ^ 2 ≤ (A.card : ℝ) * gross A x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
    simpa [gross, sq_abs] using h
  have he : residual A x = (∑ i ∈ A, |x i|) * |net x| := by
    simp only [residual, abs_mul, Finset.sum_mul]
  rw [he, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The square-root form of the sharp localized bound. -/
theorem residual_le (A : Finset I) (x : I → ℝ) :
    residual A x ≤ Real.sqrt ((A.card : ℝ) * gross A x) * |net x| := by
  have h := Real.le_sqrt_of_sq_le (residual_sq_le A x)
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs] at h
  exact h

/-- Exact neutrality cancels every marked row, not every individual position. -/
theorem row_zero_of_net_zero [DecidableEq I] (x : I → ℝ) (h : net x = 0) (i : I) :
    x i ^ 2 + (∑ j ∈ Finset.univ.erase i, x i * x j) = 0 := by
  rw [row_identity, h, mul_zero]

/-- The weighted certificate retains dependence between all accounts. -/
theorem expect_residual_sq_le (μ : FinDist Ω) (A : Finset I) (x : Ω → I → ℝ) :
    (μ.expect fun ω ↦ residual A (x ω)) ^ 2 ≤
      (A.card : ℝ) * (μ.expect fun ω ↦ gross A (x ω)) *
        (μ.expect fun ω ↦ net (x ω) ^ 2) := by
  classical
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun ω ↦ μ.pmf ω * residual A (x ω))
    (f := fun ω ↦ μ.pmf ω * ((A.card : ℝ) * gross A (x ω)))
    (g := fun ω ↦ μ.pmf ω * net (x ω) ^ 2)
    (fun ω _ ↦ mul_nonneg (μ.nonneg ω)
      (mul_nonneg (Nat.cast_nonneg _) (gross_nonneg A (x ω))))
    (fun ω _ ↦ mul_nonneg (μ.nonneg ω) (sq_nonneg _))
    (fun ω _ ↦ by
      calc
        (μ.pmf ω * residual A (x ω)) ^ 2 =
            μ.pmf ω ^ 2 * residual A (x ω) ^ 2 := by ring
        _ ≤ μ.pmf ω ^ 2 * ((A.card : ℝ) * gross A (x ω) * net (x ω) ^ 2) :=
          mul_le_mul_of_nonneg_left (residual_sq_le A (x ω)) (sq_nonneg _)
        _ = _ := by ring)
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  calc
    _ ≤ (∑ ω, μ.pmf ω * ((A.card : ℝ) * gross A (x ω))) *
        (∑ ω, μ.pmf ω * net (x ω) ^ 2) := h
    _ = _ := by
      have he : (∑ ω, μ.pmf ω * ((A.card : ℝ) * gross A (x ω))) =
          (A.card : ℝ) * (∑ ω, μ.pmf ω * gross A (x ω)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [he]

/-- Mean absolute residual is bounded by the two second-moment budgets. -/
theorem expect_residual_le (μ : FinDist Ω) (A : Finset I) (x : Ω → I → ℝ) :
    μ.expect (fun ω ↦ residual A (x ω)) ≤
      Real.sqrt ((A.card : ℝ) * μ.expect (fun ω ↦ gross A (x ω))) *
      Real.sqrt (μ.expect fun ω ↦ net (x ω) ^ 2) := by
  have h := Real.le_sqrt_of_sq_le (expect_residual_sq_le μ A x)
  rw [Real.sqrt_mul' _ (μ.expect_nonneg _ fun ω ↦ sq_nonneg (net (x ω)))] at h
  exact h

/-- Expected signed cross interaction exactly accounts for the net-vs-gross gap. -/
theorem expect_cross_eq (μ : FinDist Ω) (x : Ω → I → ℝ) :
    μ.expect (fun ω ↦ cross (x ω)) =
      μ.expect (fun ω ↦ net (x ω) ^ 2) - μ.expect (fun ω ↦ gross Finset.univ (x ω)) := by
  rw [← FinDist.expect_sub]
  congr 1
  funext ω
  linarith only [net_sq_eq_gross_add_cross (x ω)]

/-- Cancellation ratio, with strictly positive gross second moment. The upper and lower
bounds are exact when the net budget is attained and when exposures cancel, respectively. -/
theorem cancellation_ratio (μ : FinDist Ω) (x : Ω → I → ℝ) (ε : ℝ)
    (hS : 0 < μ.expect (fun ω ↦ gross Finset.univ (x ω)))
    (hW : μ.expect (fun ω ↦ net (x ω) ^ 2) ≤ ε) :
    -1 ≤ μ.expect (fun ω ↦ cross (x ω)) / μ.expect (fun ω ↦ gross Finset.univ (x ω)) ∧
      μ.expect (fun ω ↦ cross (x ω)) / μ.expect (fun ω ↦ gross Finset.univ (x ω)) ≤
        -1 + ε / μ.expect (fun ω ↦ gross Finset.univ (x ω)) := by
  rw [expect_cross_eq, sub_div, div_self hS.ne']
  have hn := μ.expect_nonneg (fun ω ↦ net (x ω) ^ 2) (fun ω ↦ sq_nonneg _)
  have hl := div_nonneg hn hS.le
  have hu := div_le_div_of_nonneg_right hW hS.le
  constructor <;> linarith only [hl, hu]

/-- A zero quadratic net budget forces neutrality only on positive-probability states. -/
theorem net_zero_of_expect_sq_zero (μ : FinDist Ω) (x : Ω → I → ℝ)
    (h : μ.expect (fun ω ↦ net (x ω) ^ 2) = 0) {ω : Ω} (hω : 0 < μ.pmf ω) :
    net (x ω) = 0 := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v (_ : v ∈ Finset.univ) ↦ mul_nonneg (μ.nonneg v) (sq_nonneg (net (x v))))).mp
      h ω (Finset.mem_univ ω)
  have hz := (mul_eq_zero.mp hterm).resolve_left hω.ne'
  rw [pow_two] at hz
  exact (mul_eq_zero.mp hz).elim id id

end MathEconLibExamples.SignedExposure
