/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entropy lower bound for singleton equality queries

A nonnegative mass list describes the remaining candidates in their query
order. Query a singleton, stop on yes, and infer the last candidate without
a paid query. The masses are not a new probability carrier: the normalized
client uses the existing finite distribution. This is the elementary binary
entropy inequality applied to each Bellman step, in natural-log units.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLibTest.EqualityQueryEntropy

/-- Total mass-weighted cost of the ordered singleton tests, with free final inference. -/
def queryCost : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (a :: b :: xs).sum + queryCost (b :: xs)

theorem queryCost_cons_of_ne_nil (a : ℝ) (xs : List ℝ) (h : xs ≠ []) :
    queryCost (a :: xs) = a + xs.sum + queryCost xs := by
  cases xs with
  | nil => contradiction
  | cons b ys => rfl

private theorem sum_nonneg (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- A single binary split contributes at most its mass times log 2.
No positive-mass or nonzero-tail assumption is needed. -/
theorem split_nats_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a+b) ≤
      (a+b) * Real.log 2 := by
  have hj := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1/2 : ℝ)*a + (1/2)*b = (a+b)*(1/2) by ring, Real.negMulLog_mul] at hj
  have hh : Real.negMulLog (1/2 : ℝ) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hh] at hj
  nlinarith only [hj]

/-- Entropy potential is at most the ordered Bellman query ledger times log 2. -/
theorem query_entropy_bound (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map Real.negMulLog).sum - Real.negMulLog xs.sum ≤
      Real.log 2 * queryCost xs := by
  induction xs with
  | nil => simp [queryCost]
  | cons a xs ih =>
      have ha : 0 ≤ a := h a (by simp)
      have ht : ∀ x ∈ xs, 0 ≤ x := fun x hx => h x (by simp [hx])
      cases xs with
      | nil => simp [queryCost]
      | cons b ys =>
          have hsplit := split_nats_le a (b :: ys).sum ha (sum_nonneg _ ht)
          have hrec := ih ht
          change Real.negMulLog a + ((b :: ys).map Real.negMulLog).sum -
            Real.negMulLog (a + (b :: ys).sum) ≤
            Real.log 2 * (a + (b :: ys).sum + queryCost (b :: ys))
          nlinarith only [hsplit, hrec]

/-- Native normalized probability law, with its indices in query order. -/
theorem finDist_entropy_bound {n : ℕ} (μ : FinDist (Fin n)) :
    (∑ i, Real.negMulLog (μ.pmf i)) ≤
      Real.log 2 * queryCost (List.ofFn μ.pmf) := by
  have h := query_entropy_bound (List.ofFn μ.pmf) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact μ.nonneg i)
  simp only [List.map_ofFn, List.sum_ofFn] at h
  change (∑ i, Real.negMulLog (μ.pmf i)) - Real.negMulLog (∑ i, μ.pmf i) ≤
    Real.log 2 * queryCost (List.ofFn μ.pmf) at h
  rw [μ.sum_one, Real.negMulLog_one, sub_zero] at h
  exact h

/-- Adjacent exchange law in any prefix. Only the last pair ties automatically
because the last candidate is inferred rather than queried. -/
theorem queryCost_adjacent_exchange (pre tail : List ℝ) (a b : ℝ) :
    queryCost (pre ++ a :: b :: tail) - queryCost (pre ++ b :: a :: tail) =
      if tail = [] then 0 else b - a := by
  induction pre with
  | nil =>
      cases tail with
      | nil => simp [queryCost] <;> ring
      | cons c ys => simp [queryCost] <;> ring
  | cons x pre ih =>
      have h₁ : pre ++ a :: b :: tail ≠ [] := by cases pre <;> simp
      have h₂ : pre ++ b :: a :: tail ≠ [] := by cases pre <;> simp
      have hm : (pre ++ a :: b :: tail).sum = (pre ++ b :: a :: tail).sum := by
        simp only [List.sum_append, List.sum_cons]
        ring
      simp only [List.cons_append]
      rw [queryCost_cons_of_ne_nil _ _ h₁, queryCost_cons_of_ne_nil _ _ h₂, hm]
      linarith only [ih]

/-- Moving a more likely candidate earlier never increases ordered query cost. -/
theorem queryCost_swap_le (pre tail : List ℝ) (a b : ℝ) (hab : a ≤ b) :
    queryCost (pre ++ b :: a :: tail) ≤ queryCost (pre ++ a :: b :: tail) := by
  have h := queryCost_adjacent_exchange pre tail a b
  by_cases ht : tail = [] <;> simp [ht] at h <;> linarith

/-- Four equally weighted candidates cost 9/4 expected singleton queries. -/
theorem uniform_four_cost : queryCost [1/4, 1/4, 1/4, 1/4] = 9/4 := by
  norm_num [queryCost]

/-- The last two candidates have identical cost in either order. -/
theorem last_pair_ties (pre : List ℝ) (a b : ℝ) :
    queryCost (pre ++ [a,b]) = queryCost (pre ++ [b,a]) := by
  have h := queryCost_adjacent_exchange pre [] a b
  simp only [if_pos rfl] at h
  linarith

end MathEconLibTest.EqualityQueryEntropy

#print axioms MathEconLibTest.EqualityQueryEntropy.split_nats_le
#print axioms MathEconLibTest.EqualityQueryEntropy.query_entropy_bound
#print axioms MathEconLibTest.EqualityQueryEntropy.finDist_entropy_bound
#print axioms MathEconLibTest.EqualityQueryEntropy.queryCost_adjacent_exchange
#print axioms MathEconLibTest.EqualityQueryEntropy.queryCost_swap_le
#print axioms MathEconLibTest.EqualityQueryEntropy.uniform_four_cost
#print axioms MathEconLibTest.EqualityQueryEntropy.last_pair_ties
