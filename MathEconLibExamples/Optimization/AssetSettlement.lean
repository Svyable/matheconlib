/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Settlement
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Settlement with capped asset conversion orders

The settlement carriers and payment counts are those of `Settlement`. A quote is an explicitly
directed conversion at one party: consuming one unit of its source asset yields `rate` units of
its target asset, with a cap on source units. Rates are net of proportional conversion charges.
Asset labels can represent currencies, stablecoins or redeemable commodity claims; none is
assumed to be at par or freely redeemable. The equations describe a static clearing batch, not
intraday funding or an executable trading strategy.

The exact payment-plus-conversion count criterion uses `Settlement.IsGrouping` on the
residual balance. A common positive marking potential with nonnegative quote spreads gives
a no-value-creation certificate and an exact marked-value wedge.

Directed gains and reduced price costs are classical generalized-flow ideas: A. V. Goldberg,
S. A. Plotkin and É. Tardos (1991), *Combinatorial Algorithms for the Generalized Circulation
Problem*, Mathematics of Operations Research 16(2), 351–381. This example composes the
finite gain accounting with the existing network settlement API; it does not claim a new
generalized-flow algorithm or a characterization of real-world arbitrage.
-/

@[expose] public section

open Finset

namespace MathEconLib.Examples.AssetSettlement

variable {V C E : Type*} [Fintype V] [Fintype C] [Fintype E]
  [DecidableEq V] [DecidableEq C]

/-- A fixed directional conversion channel at a specified party. -/
structure Quote (V C : Type*) where
  party : V
  source : C
  target : C
  rate : ℝ
  cap : ℝ

/-- Nonnegative supplied quantity, net rate, and source-quantity cap. -/
def Admissible (q : E → Quote V C) (x : E → ℝ) : Prop :=
  ∀ e, 0 ≤ x e ∧ x e ≤ (q e).cap ∧ 0 ≤ (q e).rate

/-- Outgoing source debit minus incoming target credit for one conversion. -/
def conversionPulse (q : Quote V C) (x : ℝ) : V → C → ℝ :=
  Pi.single q.party (Pi.single q.source x - Pi.single q.target (q.rate * x))

/-- Sum of all asset conversions in a clearing batch. -/
def conversionNet (q : E → Quote V C) (x : E → ℝ) : V → C → ℝ :=
  ∑ e, conversionPulse (q e) (x e)

/-- Remaining balances for the native same-asset network payments. -/
def residual (b : V → C → ℝ) (q : E → Quote V C) (x : E → ℝ) : V → C → ℝ :=
  b - conversionNet q x

/-- Number of nonzero quote orders, distinct from the number of payment pairs. -/
noncomputable def conversionCount (x : E → ℝ) : ℕ := by
  classical
  exact (univ.filter fun e => x e ≠ 0).card

/-- Mark an asset-vector balance in a common unit. Marks are given, not inferred prices. -/
def markedValue (p : C → ℝ) (b : V → C → ℝ) : ℝ :=
  ∑ u, ∑ a, p a * b u a

/-- Marked-value loss per source unit of a conversion, including its proportional spread. -/
def spread (p : C → ℝ) (q : Quote V C) : ℝ :=
  p q.source - q.rate * p q.target

/-- A positive marking potential that does not increase value along any allowed quote. -/
def IsPriceCertificate (p : C → ℝ) (q : E → Quote V C) : Prop :=
  (∀ a, 0 < p a) ∧ ∀ e, 0 ≤ spread p (q e)

omit [Fintype C] in
open scoped Classical in
/-- The exact component condition after choosing the conversion orders. -/
theorem exists_settlement_iff (G : SimpleGraph V) (b : V → C → ℝ)
    (q : E → Quote V C) :
    (∃ x f, Admissible q x ∧ Settlement.IsPlan G (residual b q x) f) ↔
      ∃ x, Admissible q x ∧
        ∀ c : G.ConnectedComponent,
          ∑ v with G.connectedComponentMk v = c, residual b q x v = 0 := by
  classical
  constructor
  · rintro ⟨x, f, hx, hf⟩
    exact ⟨x, hx, Settlement.exists_plan_iff.mp ⟨f, hf⟩⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨f, hf⟩ := Settlement.exists_plan_iff.mpr hc
    exact ⟨x, f, hx, hf⟩

omit [Fintype C] in
/-- Exact combined count budget. One nonzero quote order and one nonzero net
payment pair each cost one operation. This does not identify an on-chain transaction count. -/
theorem exists_settlement_le_iff (G : SimpleGraph V) (b : V → C → ℝ)
    (q : E → Quote V C) (k : ℕ) :
    (∃ x f, Admissible q x ∧ Settlement.IsPlan G (residual b q x) f ∧
      conversionCount x + Settlement.numPayments f ≤ k) ↔
    ∃ x, Admissible q x ∧
      ∃ P : Finpartition (univ : Finset V), Settlement.IsGrouping G (residual b q x) P ∧
        conversionCount x + Fintype.card V ≤ k + P.parts.card := by
  classical
  constructor
  · rintro ⟨x, f, hx, hf, hk⟩
    obtain ⟨P, hP, hcount⟩ := hf.exists_grouping
    exact ⟨x, hx, P, hP, by omega⟩
  · rintro ⟨x, hx, P, hP, hk⟩
    obtain ⟨f, hf, hcount⟩ := hP.exists_plan
    exact ⟨x, f, hx, hf, by omega⟩

omit [DecidableEq V] [DecidableEq C] in
/-- Marking is additive in the net asset balances. -/
theorem markedValue_add (p : C → ℝ) (b d : V → C → ℝ) :
    markedValue p (b + d) = markedValue p b + markedValue p d := by
  simp only [markedValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] [DecidableEq C] in
/-- Marking commutes with subtraction of net asset balances. -/
theorem markedValue_sub (p : C → ℝ) (b d : V → C → ℝ) :
    markedValue p (b - d) = markedValue p b - markedValue p d := by
  simp only [markedValue, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype E] [DecidableEq V] [DecidableEq C] in
private theorem markedValue_sum (p : C → ℝ) (s : Finset E) (g : E → V → C → ℝ) :
    markedValue p (∑ e ∈ s, g e) = ∑ e ∈ s, markedValue p (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [markedValue]
  | insert e s he ih => simp only [Finset.sum_insert he, markedValue_add, ih]

/-- One quote's outgoing marked balance is exactly its proportional spread times input. -/
theorem markedValue_pulse (p : C → ℝ) (q : Quote V C) (x : ℝ) :
    markedValue p (conversionPulse q x) = spread p q * x := by
  classical
  have hone (a : C) (z : ℝ) : ∑ i, p i * (Pi.single a z : C → ℝ) i = p a * z := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  unfold markedValue conversionPulse
  rw [Finset.sum_eq_single q.party]
  · rw [Pi.single_eq_same]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hone, spread]
    ring
  · intro u _ hu
    simp [hu]
  · simp

/-- The linear conversion accounting uses no assumption that any two assets are at par. -/
theorem markedValue_net (p : C → ℝ) (q : E → Quote V C) (x : E → ℝ) :
    markedValue p (conversionNet q x) = ∑ e, spread p (q e) * x e := by
  rw [conversionNet, markedValue_sum]
  simp only [markedValue_pulse]

omit [DecidableEq V] [DecidableEq C] in
private theorem markedValue_eq_zero_of_sum (p : C → ℝ) (b : V → C → ℝ)
    (hz : ∑ u, b u = 0) : markedValue p b = 0 := by
  rw [markedValue, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_apply, hz, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]

/-- Every feasible settlement has exactly the same total marked conversion wedge,
equal to the original net marked balance. -/
theorem markedValue_eq_spread_sum (p : C → ℝ) {G : SimpleGraph V}
    {b : V → C → ℝ} {q : E → Quote V C} {x : E → ℝ} {f : V → V → C → ℝ}
    (hf : Settlement.IsPlan G (residual b q x) f) :
    markedValue p b = ∑ e, spread p (q e) * x e := by
  have hz : ∑ u, residual b q x u = 0 :=
    hf.sum_eq_zero_of_closed univ (by simp)
  have hm := markedValue_eq_zero_of_sum p _ hz
  rw [residual, markedValue_sub, markedValue_net] at hm
  exact sub_eq_zero.mp hm

/-- A price certificate rules out a clearing batch with negative total marked debit. -/
theorem markedValue_nonneg (p : C → ℝ) {G : SimpleGraph V}
    {b : V → C → ℝ} {q : E → Quote V C} {x : E → ℝ} {f : V → V → C → ℝ}
    (hp : IsPriceCertificate p q) (hx : Admissible q x)
    (hf : Settlement.IsPlan G (residual b q x) f) : 0 ≤ markedValue p b := by
  rw [markedValue_eq_spread_sum p hf]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hp.2 e) (hx e).1

/-- The aggregate permitted mark loss is bounded by the sum of capped quote spreads. -/
theorem markedValue_le_capacity_spread (p : C → ℝ) {G : SimpleGraph V}
    {b : V → C → ℝ} {q : E → Quote V C} {x : E → ℝ} {f : V → V → C → ℝ}
    (hp : IsPriceCertificate p q) (hx : Admissible q x)
    (hf : Settlement.IsPlan G (residual b q x) f) :
    markedValue p b ≤ ∑ e, spread p (q e) * (q e).cap := by
  rw [markedValue_eq_spread_sum p hf]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hx e).2.1 (hp.2 e)

/-- At zero total marked balance, no conversion with a strictly positive spread may be used.
This is a necessary conservation certificate, not a sufficient condition for feasibility. -/
theorem zero_quantity_of_positive_spread (p : C → ℝ) {G : SimpleGraph V}
    {b : V → C → ℝ} {q : E → Quote V C} {x : E → ℝ} {f : V → V → C → ℝ}
    (hp : IsPriceCertificate p q) (hx : Admissible q x)
    (hf : Settlement.IsPlan G (residual b q x) f) (hb : markedValue p b = 0)
    (e : E) (he : 0 < spread p (q e)) : x e = 0 := by
  classical
  have hle : spread p (q e) * x e ≤ ∑ j, spread p (q j) * x j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp.2 j) (hx j).1) (mem_univ e)
  rw [← markedValue_eq_spread_sum p hf, hb] at hle
  by_contra hn
  exact (not_lt_of_ge hle) (mul_pos he (lt_of_le_of_ne (hx e).1 (Ne.symm hn)))

end MathEconLib.Examples.AssetSettlement
