/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.GlobalEntropyBudget
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gibbs budget grows with the risk-sensitivity parameter

For a reference law `d`, a payoff `x` and `γ ∈ ℝ`, the Gibbs tilt `Q_γ ∝ d · exp (-γ x)` spends
the budget `gibbsBudget γ d x = KL(Q_γ ‖ d)`. Writing `Z, N, M` for the sums of `d · exp (-γ x)`
against `1, x, x²`,

* `gibbsBudget_eq`: `gibbsBudget γ d x = -γ N / Z - log Z`;
* `hasDerivAt_gibbsBudget`: its derivative in `γ` is `γ · Var_{Q_γ}(x)`, where
  `Var_{Q_γ}(x) = M / Z - (N / Z)²`;
* `gibbsVar_nonneg`: that variance is nonnegative;
* `monotoneOn_gibbsBudget`: the budget is nondecreasing on `γ ≥ 0`, and `continuous_gibbsBudget`
  continuous in `γ`;
* `gibbsBudget_const`: a constant payoff spends no budget at any `γ`.

These are the classical facts that the log-partition function is the cumulant generating
function, with second derivative the tilted variance (exponential families; Donsker and Varadhan).
No novelty is claimed.
-/

@[expose] public section

open BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α]

/-- Partition sum `Z(γ) = Σ d(a) exp (-γ x(a))`. -/
noncomputable def gibbsZ (d : FinDist α) (x : α → ℝ) (γ : ℝ) : ℝ :=
  ∑ a, d.pmf a * Real.exp (-γ * x a)

/-- First moment sum `N(γ) = Σ d(a) x(a) exp (-γ x(a))`. -/
noncomputable def gibbsN (d : FinDist α) (x : α → ℝ) (γ : ℝ) : ℝ :=
  ∑ a, d.pmf a * x a * Real.exp (-γ * x a)

/-- Second moment sum `M(γ) = Σ d(a) x(a)² exp (-γ x(a))`. -/
noncomputable def gibbsM (d : FinDist α) (x : α → ℝ) (γ : ℝ) : ℝ :=
  ∑ a, d.pmf a * x a ^ 2 * Real.exp (-γ * x a)

/-- Variance of the payoff under the Gibbs tilt, `M / Z - (N / Z)²`. -/
noncomputable def gibbsVar (d : FinDist α) (x : α → ℝ) (γ : ℝ) : ℝ :=
  gibbsM d x γ / gibbsZ d x γ - (gibbsN d x γ / gibbsZ d x γ) ^ 2

variable (d : FinDist α) (x : α → ℝ)

lemma expect_exp_eq_gibbsZ (γ : ℝ) :
    d.expect (fun a ↦ Real.exp (-γ * x a)) = gibbsZ d x γ := by
  rw [expect_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ smul_eq_mul _ _

lemma gibbsZ_pos (γ : ℝ) : 0 < gibbsZ d x γ := by
  rw [← expect_exp_eq_gibbsZ]
  exact expect_exp_pos d _

/-- **Closed form of the Gibbs budget.** -/
theorem gibbsBudget_eq (γ : ℝ) :
    gibbsBudget γ d x = -γ * (gibbsN d x γ / gibbsZ d x γ) - Real.log (gibbsZ d x γ) := by
  have h : klDivReal (d.tilt fun a ↦ -γ * x a) (d.tilt fun a ↦ -γ * x a)
      (support_subset_tilt (support_tilt_subset d _) _) =
        klDivReal (d.tilt fun a ↦ -γ * x a) d (support_tilt_subset d _) -
          (d.tilt fun a ↦ -γ * x a).expect (fun a ↦ -γ * x a) +
            Real.log (d.expect fun a ↦ Real.exp (-γ * x a)) :=
    klDivReal_tilt (support_tilt_subset d _) _
  have h0 : klDivReal (d.tilt fun a ↦ -γ * x a) (d.tilt fun a ↦ -γ * x a)
      (support_subset_tilt (support_tilt_subset d _) _) = 0 := klDivReal_self _
  have hE : (d.tilt fun a ↦ -γ * x a).expect (fun a ↦ -γ * x a) =
      -γ * (gibbsN d x γ / gibbsZ d x γ) := by
    rw [expect_eq_sum]
    have hterm : ∀ a, (d.tilt fun a ↦ -γ * x a).pmf a • (-γ * x a) =
        -γ * (d.pmf a * x a * Real.exp (-γ * x a) / gibbsZ d x γ) := by
      intro a
      rw [tilt_pmf, expect_exp_eq_gibbsZ, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, ← Finset.sum_div]
    rfl
  rw [h0, hE, expect_exp_eq_gibbsZ] at h
  unfold gibbsBudget
  linarith

lemma hasDerivAt_gibbsZ (γ : ℝ) : HasDerivAt (gibbsZ d x) (-gibbsN d x γ) γ := by
  have h := HasDerivAt.sum (u := Finset.univ) fun a _ ↦
    (((hasDerivAt_neg γ).mul_const (x a)).exp).const_mul (d.pmf a)
  convert h using 1
  · funext y
    simp [gibbsZ, Finset.sum_apply]
  · rw [gibbsN, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

lemma hasDerivAt_gibbsN (γ : ℝ) : HasDerivAt (gibbsN d x) (-gibbsM d x γ) γ := by
  have h := HasDerivAt.sum (u := Finset.univ) fun a _ ↦
    (((hasDerivAt_neg γ).mul_const (x a)).exp).const_mul (d.pmf a * x a)
  convert h using 1
  · funext y
    simp [gibbsN, Finset.sum_apply]
  · rw [gibbsM, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Derivative of the Gibbs budget.** `d/dγ KL(Q_γ ‖ d) = γ · Var_{Q_γ}(x)`. -/
theorem hasDerivAt_gibbsBudget (γ : ℝ) :
    HasDerivAt (fun g ↦ gibbsBudget g d x) (γ * gibbsVar d x γ) γ := by
  have hZ := gibbsZ_pos d x γ
  have hZ' := hZ.ne'
  have h := ((hasDerivAt_neg γ).mul ((hasDerivAt_gibbsN d x γ).div (hasDerivAt_gibbsZ d x γ)
    hZ.ne')).sub ((hasDerivAt_gibbsZ d x γ).log hZ.ne')
  convert h using 1
  · funext g
    exact gibbsBudget_eq d x g
  · simp only [Pi.div_apply]
    rw [gibbsVar]
    field_simp
    ring

/-- The tilted variance is nonnegative. -/
theorem gibbsVar_nonneg (γ : ℝ) : 0 ≤ gibbsVar d x γ := by
  have hZ := gibbsZ_pos d x γ
  have hZ' := hZ.ne'
  set c := gibbsN d x γ / gibbsZ d x γ with hc
  have hsum : gibbsM d x γ - 2 * c * gibbsN d x γ + c ^ 2 * gibbsZ d x γ =
      ∑ a, d.pmf a * Real.exp (-γ * x a) * (x a - c) ^ 2 := by
    have hsplit : ∑ a, d.pmf a * Real.exp (-γ * x a) * (x a - c) ^ 2 =
        ∑ a, (d.pmf a * x a ^ 2 * Real.exp (-γ * x a) -
          2 * c * (d.pmf a * x a * Real.exp (-γ * x a)) +
            c ^ 2 * (d.pmf a * Real.exp (-γ * x a))) :=
      Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  have hnonneg : 0 ≤ ∑ a, d.pmf a * Real.exp (-γ * x a) * (x a - c) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg (d.nonneg a) (Real.exp_pos _).le) (sq_nonneg _)
  have hvar : gibbsVar d x γ =
      (gibbsM d x γ - 2 * c * gibbsN d x γ + c ^ 2 * gibbsZ d x γ) / gibbsZ d x γ := by
    rw [gibbsVar, hc]
    field_simp
    ring
  rw [hvar, hsum]
  exact div_nonneg hnonneg hZ.le

/-- The Gibbs budget is continuous in the risk-sensitivity parameter. -/
theorem continuous_gibbsBudget : Continuous fun g ↦ gibbsBudget g d x :=
  continuous_iff_continuousAt.2 fun γ ↦ (hasDerivAt_gibbsBudget d x γ).continuousAt

/-- **Monotonicity.** The Gibbs budget is nondecreasing in `γ ≥ 0`. -/
theorem monotoneOn_gibbsBudget : MonotoneOn (fun g ↦ gibbsBudget g d x) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun g ↦ g * gibbsVar d x g)
    (convex_Ici 0) (continuous_gibbsBudget d x).continuousOn
    (fun g _ ↦ (hasDerivAt_gibbsBudget d x g).hasDerivWithinAt) ?_
  intro g hg
  rw [interior_Ici] at hg
  exact mul_nonneg (le_of_lt hg) (gibbsVar_nonneg d x g)

/-- **Constant payoff.** A constant payoff spends no budget at any `γ`. -/
theorem gibbsBudget_const (γ c : ℝ) : gibbsBudget γ d (fun _ ↦ c) = 0 := by
  have hZ : gibbsZ d (fun _ ↦ c) γ = Real.exp (-γ * c) := by
    rw [gibbsZ, ← Finset.sum_mul, d.sum_one, one_mul]
  have hN : gibbsN d (fun _ ↦ c) γ = c * Real.exp (-γ * c) := by
    rw [gibbsN]
    have hterm : ∀ a, d.pmf a * c * Real.exp (-γ * c) = d.pmf a * (c * Real.exp (-γ * c)) :=
      fun a ↦ by ring
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul, d.sum_one, one_mul]
  rw [gibbsBudget_eq, hZ, hN, Real.log_exp, mul_div_assoc, div_self (Real.exp_pos _).ne']
  ring

end MathEconLib.Decision
