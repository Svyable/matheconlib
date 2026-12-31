/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ConstrainedFrontier
public import MathEconLib.Optimization.MixedFeasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting prices for constrained mean–variance portfolios

For a long-only unit-budget portfolio, the exposed weights satisfy a
finite mixed LP's constraints. At an attained minimum-variance payoff
the negative covariance gradient is a linear objective optimized by the
same weights. Native mixed LP duality supplies exposure prices and signed
normalization and return multipliers, without any strict-feasibility,
covariance rank or uniqueness condition.

The reverse implication and exact risk gap use the existing covariance
identity (ConstrainedFrontier, #1511) and native mixed LP accounting
(FiniteLP, #1361, using Toda's #881). The financial covariance API and
probability laws are the existing PortfolioAllocation and FinDist.
The shared MixedFeasibility leaf supplies the exact linear feasibility
alternative. No new quadratic solver, statistical estimate, or duplicate
feasibility proof is introduced. The variance optimum is supplied.

Classical mean–variance optimization: Markowitz (1952), DOI
10.1111/j.1540-6261.1952.tb01525.x. No novelty claim.
-/

@[expose] public noncomputable section
open MathEconLib.Probability
open MathEconLib.Optimization.FiniteLP
open MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.ConstrainedFrontier
open BigOperators Matrix

namespace MathEconLibExamples.ConstrainedVariancePrices

variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K]
variable (π : FinDist Ω) (asset : I → Ω → ℝ)

/-- Payoff of an arbitrary weight vector, extending the native expectation
of asset payoffs for a normalized nonnegative weight vector. -/
def payoff (w : I → ℝ) : Ω → ℝ := ∑ i, w i • asset i

/-- First row is unit budget; second row gives the target mean. -/
def balanceRows : Matrix (Unit ⊕ Unit) I ℝ :=
  Sum.elim (fun _ _ => 1) (fun _ i => mean π (asset i))

def balanceTarget (r : ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => r)

omit [Fintype Ω] [Fintype K] in
private theorem payoff_expect (w : FinDist I) :
    payoff asset w.pmf = w.expect asset := rfl

omit [Fintype Ω] [Fintype K] in
private theorem row_expect (w : FinDist I) (a : I → ℝ) :
    dotProduct a w.pmf = w.expect a := by
  simp only [FinDist.expect, dotProduct, smul_eq_mul, mul_comm]

omit [Fintype K] in
theorem mean_payoff (w : I → ℝ) :
    mean π (payoff asset w) = dotProduct (fun i => mean π (asset i)) w := by
  simp only [payoff, map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

variable (A : Matrix K I ℝ) (b : K → ℝ) (r : ℝ)

omit [Fintype K] in
/-- Exactly the same attainable payoffs as the existing native long-only
frontier, using the mixed LP's exposure, budget and mean rows. -/
theorem attainable_iff_balanced {x : Ω → ℝ} :
    x ∈ attainable π asset A b r ↔
      ∃ w : I → ℝ, Balanced A b (balanceRows π asset) (balanceTarget r) w ∧
        payoff asset w = x := by
  constructor
  · rintro ⟨hm,d,hd,hcap⟩
    refine ⟨d.pmf,⟨⟨d.nonneg,?_⟩,?_⟩, (payoff_expect asset d).trans hd⟩
    · intro k
      change dotProduct (A k) d.pmf ≤ b k
      rw [row_expect]
      exact hcap k
    · intro j
      rcases j with _ | _
      · simp [balanceRows,balanceTarget,Matrix.mulVec,dotProduct]
      · change dotProduct (fun i => mean π (asset i)) d.pmf = r
        rw [← mean_payoff, payoff_expect, hd]
        exact hm
  · rintro ⟨w,hw,hx⟩
    have hn : ∑ i, w i = 1 := by
      simpa [balanceRows,balanceTarget,Matrix.mulVec,dotProduct] using hw.2 (.inl ())
    let d : FinDist I := ⟨w,hw.1.1,hn⟩
    have hm : mean π (payoff asset w) = r := by
      rw [mean_payoff]
      exact hw.2 (.inr ())
    refine ⟨?_,d,?_,?_⟩
    · rw [← hx]
      exact hm
    · exact (payoff_expect asset d).symm.trans hx
    · intro k
      rw [← row_expect]
      exact hw.1.2 k

omit [Fintype K] in
/-- Exposure feasibility is ordinary mixed-LP feasibility, not an additional
quadratic feasibility problem. -/
theorem nonempty_iff_balanced :
    (attainable π asset A b r).Nonempty ↔
      ∃ w : I → ℝ, Balanced A b (balanceRows π asset) (balanceTarget r) w := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,hw,_⟩ := (attainable_iff_balanced π asset A b r).mp hx
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨payoff asset w,(attainable_iff_balanced π asset A b r).mpr ⟨w,hw,rfl⟩⟩

/-- Exact exposure feasibility: zero-objective supporting prices cannot
assign a negative total bill to a feasible budget and return target. -/
theorem nonempty_iff_prices :
    (attainable π asset A b r).Nonempty ↔
      ∀ (p : K → ℝ) (q : Unit ⊕ Unit → ℝ),
        Supports A (balanceRows π asset) 0 p q →
          0 ≤ dotProduct b p + dotProduct (balanceTarget r) q :=
  (nonempty_iff_balanced π asset A b r).trans (balanced_iff_nonneg_bill _ _ _ _)

/-- Infeasible exposure/mean mandates have a strictly negative bill,
including signed caps, redundant rows and zero capacity. -/
theorem empty_iff_negative_bill :
    (¬ (attainable π asset A b r).Nonempty) ↔
      ∃ (p : K → ℝ) (q : Unit ⊕ Unit → ℝ),
        Supports A (balanceRows π asset) 0 p q ∧
          dotProduct b p + dotProduct (balanceTarget r) q < 0 :=
  (not_congr (nonempty_iff_balanced π asset A b r)).trans
    (not_balanced_iff_negative_bill _ _ _ _)

/-- Negative marginal variance of the ith unit asset holding. -/
def gradient (x : Ω → ℝ) (i : I) : ℝ := -2 * cov π x (asset i)

omit [Fintype K] in
theorem gradient_dot (x : Ω → ℝ) (w : I → ℝ) :
    dotProduct (gradient π asset x) w = -2 * cov π x (payoff asset w) := by
  simp only [dotProduct, gradient, payoff, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- An attained variance optimizer also optimizes its linearized objective;
therefore native LP duality supplies its supporting prices. -/
theorem prices_of_optimal {w : I → ℝ}
    (hw : Balanced A b (balanceRows π asset) (balanceTarget r) w)
    (hopt : ∀ y ∈ attainable π asset A b r,
      cov π (payoff asset w) (payoff asset w) ≤ cov π y y) :
    ∃ (p : K → ℝ) (q : Unit ⊕ Unit → ℝ),
      Supports A (balanceRows π asset) (gradient π asset (payoff asset w)) p q ∧
      dotProduct (gradient π asset (payoff asset w)) w =
        dotProduct b p + dotProduct (balanceTarget r) q := by
  let x := payoff asset w
  let g := gradient π asset x
  have hx : x ∈ attainable π asset A b r :=
    (attainable_iff_balanced π asset A b r).mpr ⟨w,hw,rfl⟩
  have hdir := (long_only_iff π asset A b r hx).mp hopt
  have hb : ∀ v : I → ℝ, Balanced A b (balanceRows π asset) (balanceTarget r) v →
      dotProduct g v ≤ dotProduct g w := by
    intro v hv
    have hy : payoff asset v ∈ attainable π asset A b r :=
      (attainable_iff_balanced π asset A b r).mpr ⟨v,hv,rfl⟩
    have hd := hdir _ hy
    rw [map_sub] at hd
    change dotProduct (gradient π asset x) v ≤ dotProduct (gradient π asset x) w
    rw [gradient_dot, gradient_dot]
    change 0 ≤ cov π x (payoff asset v) - cov π x (payoff asset w) at hd
    linarith
  obtain ⟨v,p,q,hv,hp,he⟩ := strong_mixed (c := g) hw ⟨dotProduct g w,hb⟩
  have hweak := weak_mixed hw hp
  have hup := hb v hv
  rw [he] at hup
  exact ⟨p,q,hp,le_antisymm hweak hup⟩

/-- The exact variance difference splits into residual variance, unused
exposure limits valued by supporting prices, and activity marginal slacks. -/
theorem variance_gap {w v : I → ℝ} {p : K → ℝ} {q : Unit ⊕ Unit → ℝ}
    (hv : Balanced A b (balanceRows π asset) (balanceTarget r) v)
    (he : dotProduct (gradient π asset (payoff asset w)) w =
      dotProduct b p + dotProduct (balanceTarget r) q) :
    cov π (payoff asset v) (payoff asset v) - cov π (payoff asset w) (payoff asset w) =
      cov π (payoff asset v - payoff asset w) (payoff asset v - payoff asset w) +
      (∑ k, (b k - (A.mulVec v) k) * p k) +
      ∑ i, ((A.transpose.mulVec p) i + ((balanceRows π asset).transpose.mulVec q) i -
        gradient π asset (payoff asset w) i) * v i := by
  let x := payoff asset w
  let y := payoff asset v
  let g := gradient π asset x
  have hdual := gap_mixed (A := A) (b := b) (funext hv.2) g p q
  change dotProduct b p + dotProduct (balanceTarget r) q - dotProduct g v = _ at hdual
  rw [← he] at hdual
  have hlinear : dotProduct g w - dotProduct g v = 2 * cov π x (y - x) := by
    change dotProduct (gradient π asset x) w - dotProduct (gradient π asset x) v = _
    rw [gradient_dot, gradient_dot, map_sub]
    ring
  rw [hlinear] at hdual
  have hgap := gap π x y
  change cov π y y - cov π x x = cov π (y - x) (y - x) + _ + _
  linarith only [hdual,hgap]

/-- The price-valued row and column slack terms are separately nonnegative. -/
theorem dual_terms_nonneg {w v : I → ℝ} {p : K → ℝ} {q : Unit ⊕ Unit → ℝ}
    (hv : Balanced A b (balanceRows π asset) (balanceTarget r) v)
    (hp : Supports A (balanceRows π asset) (gradient π asset (payoff asset w)) p q) :
    0 ≤ ∑ k, (b k - (A.mulVec v) k) * p k ∧
    0 ≤ ∑ i, ((A.transpose.mulVec p) i + ((balanceRows π asset).transpose.mulVec q) i -
        gradient π asset (payoff asset w) i) * v i := by
  exact ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr (hv.1.2 k)) (hp.1 k)),
    Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hp.2 i)) (hv.1.1 i))⟩

/-- Supporting prices with a matching bill characterize the attained
minimum, including zero covariance and ties. -/
theorem optimal_iff_prices {w : I → ℝ}
    (hw : Balanced A b (balanceRows π asset) (balanceTarget r) w) :
    (∀ y ∈ attainable π asset A b r,
      cov π (payoff asset w) (payoff asset w) ≤ cov π y y) ↔
      ∃ (p : K → ℝ) (q : Unit ⊕ Unit → ℝ),
        Supports A (balanceRows π asset) (gradient π asset (payoff asset w)) p q ∧
        dotProduct (gradient π asset (payoff asset w)) w =
          dotProduct b p + dotProduct (balanceTarget r) q := by
  constructor
  · exact prices_of_optimal π asset A b r hw
  · rintro ⟨p,q,hp,he⟩ y hy
    obtain ⟨v,hv,hvy⟩ := (attainable_iff_balanced π asset A b r).mp hy
    have hg := variance_gap π asset A b r hv he
    obtain ⟨hrow,hcol⟩ := dual_terms_nonneg π asset A b r hv hp
    have hn := variance_nonneg π (payoff asset v - payoff asset w)
    rw [← hvy]
    linarith only [hg,hrow,hcol,hn]

end MathEconLibExamples.ConstrainedVariancePrices
