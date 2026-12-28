/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.OrganizationBoundary
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed organization boundaries

Because firm membership is symmetric, average the two directed prices before
charging a pair, and fix diagonal pairs at their necessarily internal cost.
The exact lower-bound obstruction is then a negative pair in the equivalence
closure of strict positive integration preferences. With a single negative
pair, an optimal organization is either full integration or a cheapest
separating cut. These are classical signed clustering mechanisms; no
historical novelty or general economic equilibrium claim is made.

Reference: Demaine, Emanuel, Fiat and Immorlica (2006), Correlation Clustering
in General Weighted Graphs, Theoretical Computer Science 361, 172–187.
-/

@[expose] public section

open Finset Relation
open scoped BigOperators

namespace MathEconLib.Choice.OrganizationBoundary

variable {I : Type*} [Fintype I]

/-- Average the prices of both orientations, retaining ordered-pair summation. -/
noncomputable def averaged (f : I × I → ℝ) (e : I × I) : ℝ :=
  (f e + f e.swap) / 2

/-- The orientation average preserves the total price. -/
theorem sum_averaged_eq (f : I × I → ℝ) : (∑ e, averaged f e) = ∑ e, f e := by
  classical
  have hswap : (∑ e : I × I, f e.swap) = ∑ e : I × I, f e := by
    simp only [Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [sum_comm]
  simp only [averaged]
  rw [← sum_div, sum_add_distrib, hswap]
  ring

/-- A diagonal relationship must be internal regardless of its external price. -/
noncomputable def correctedExternal (g t : I × I → ℝ) (e : I × I) : ℝ := by
  classical
  exact if e.1 = e.2 then averaged g e else averaged t e

/-- Strict positive weights favor integration; strict negative weights favor separation. -/
noncomputable def signedWeight (g t : I × I → ℝ) : I × I → ℝ :=
  fun e => correctedExternal g t e - averaged g e

/-- Averaging orientations and fixing diagonal prices preserves every feasible cost. -/
theorem cost_averaged_eq (g t : I × I → ℝ) (p : Setoid I) :
    cost (averaged g) (correctedExternal g t) p = cost g t p := by
  classical
  have hpair (e : I × I) :
      pairCost (averaged g) (correctedExternal g t) p e =
        (pairCost g t p e + pairCost g t p e.swap) / 2 := by
    by_cases hp : p.r e.1 e.2
    · have hs := p.iseqv.symm hp
      simp [pairCost, averaged, hp, hs]
    · have hs : ¬ p.r e.2 e.1 := fun h => hp (p.iseqv.symm h)
      have hd : e.1 ≠ e.2 := fun h => hp (h ▸ p.iseqv.refl e.1)
      simp [pairCost, averaged, correctedExternal, hp, hs, hd]
  simp only [cost, hpair]
  exact sum_averaged_eq (pairCost g t p)

/-- The pairwise floor computed after enforcing symmetry and reflexivity. -/
noncomputable def signedFloor (g t : I × I → ℝ) : ℝ :=
  pairwiseFloor (averaged g) (correctedExternal g t)

/-- Aggregating directions before taking minima strengthens the original floor. -/
theorem pairwiseFloor_le_signedFloor (g t : I × I → ℝ) :
    pairwiseFloor g t ≤ signedFloor g t := by
  classical
  unfold signedFloor pairwiseFloor
  rw [← sum_averaged_eq (fun e => min (g e) (t e))]
  apply sum_le_sum
  intro e _
  have hg : averaged (fun e => min (g e) (t e)) e ≤ averaged g e := by
    unfold averaged
    linarith [min_le_left (g e) (t e), min_le_left (g e.swap) (t e.swap)]
  have ht : averaged (fun e => min (g e) (t e)) e ≤ averaged t e := by
    unfold averaged
    linarith [min_le_right (g e) (t e), min_le_right (g e.swap) (t e.swap)]
  apply le_min hg
  by_cases hd : e.1 = e.2 <;> simp [correctedExternal, hd, hg, ht]

/-- This floor is a valid lower bound for the original directed-cost model. -/
theorem signedFloor_le_cost (g t : I × I → ℝ) (p : Setoid I) :
    signedFloor g t ≤ cost g t p := by
  rw [← cost_averaged_eq g t p]
  exact pairwiseFloor_le_cost _ _ _

/-- The exact positive-weight charge at a separated pair. -/
noncomputable def positiveCharge (w : I × I → ℝ) (p : Setoid I) (e : I × I) : ℝ := by
  classical
  exact if p.r e.1 e.2 then 0 else max (w e) 0

/-- The exact negative-weight charge at an integrated pair. -/
noncomputable def negativeCharge (w : I × I → ℝ) (p : Setoid I) (e : I × I) : ℝ := by
  classical
  exact if p.r e.1 e.2 then max (-w e) 0 else 0

/-- The total unavoidable-preference charges paid by a partition. -/
noncomputable def penalty (w : I × I → ℝ) (p : Setoid I) : ℝ :=
  ∑ e, (positiveCharge w p e + negativeCharge w p e)

omit [Fintype I] in
/-- Positive separation charges are nonnegative. -/
theorem positiveCharge_nonneg (w : I × I → ℝ) (p : Setoid I) (e : I × I) :
    0 ≤ positiveCharge w p e := by
  classical
  unfold positiveCharge
  split_ifs <;> simp

omit [Fintype I] in
/-- Negative integration charges are nonnegative. -/
theorem negativeCharge_nonneg (w : I × I → ℝ) (p : Setoid I) (e : I × I) :
    0 ≤ negativeCharge w p e := by
  classical
  unfold negativeCharge
  split_ifs <;> simp

/-- Exact original cost excess over the strengthened floor. -/
theorem cost_sub_signedFloor_eq (g t : I × I → ℝ) (p : Setoid I) :
    cost g t p - signedFloor g t = penalty (signedWeight g t) p := by
  classical
  rw [← cost_averaged_eq g t p]
  unfold signedFloor penalty
  rw [cost_sub_floor_eq]
  apply sum_congr rfl
  intro e _
  by_cases hp : p.r e.1 e.2 <;>
    simp [disagreement, positiveCharge, negativeCharge, signedWeight, hp, neg_sub]

/-- Zero total penalty enforces exactly the strict integration and separation preferences. -/
theorem penalty_eq_zero_iff (w : I × I → ℝ) (p : Setoid I) :
    penalty w p = 0 ↔
      (∀ i j, 0 < w (i,j) → p.r i j) ∧
      (∀ i j, w (i,j) < 0 → ¬ p.r i j) := by
  classical
  constructor
  · intro h
    have hterm (e : I × I) :
        positiveCharge w p e + negativeCharge w p e ≤ 0 := by
      rw [← h]
      exact single_le_sum (fun a _ => add_nonneg (positiveCharge_nonneg w p a)
        (negativeCharge_nonneg w p a)) (mem_univ e)
    constructor
    · intro i j hw
      by_contra hp
      have ht := hterm (i,j)
      simp [positiveCharge, negativeCharge, hp, max_eq_left (le_of_lt hw)] at ht
      linarith
    · intro i j hw hp
      have ht := hterm (i,j)
      simp [positiveCharge, negativeCharge, hp, max_eq_left (neg_nonneg.mpr (le_of_lt hw))] at ht
      linarith
  · rintro ⟨hi, he⟩
    unfold penalty
    apply sum_eq_zero
    intro e _
    by_cases hp : p.r e.1 e.2
    · have hw : 0 ≤ w e := le_of_not_gt (fun hn => he e.1 e.2 hn hp)
      simp [positiveCharge, negativeCharge, hp, max_eq_right (neg_nonpos.mpr hw)]
    · have hw : w e ≤ 0 := le_of_not_gt (fun hn => hp (hi e.1 e.2 hn))
      simp [positiveCharge, negativeCharge, hp, max_eq_right hw]

/-- The equivalence closure gives the positive-preference connected components. -/
def positiveComponents (w : I × I → ℝ) : Setoid I :=
  EqvGen.setoid (fun i j => 0 < w (i,j))

/-- A negative preference inside a positive component is the exact
obstruction to attaining the strengthened floor. -/
theorem exists_cost_eq_signedFloor_iff (g t : I × I → ℝ) :
    (∃ p : Setoid I, cost g t p = signedFloor g t) ↔
      ∀ i j, signedWeight g t (i,j) < 0 → ¬ (positiveComponents (signedWeight g t)).r i j := by
  classical
  constructor
  · rintro ⟨p, hp⟩ i j hw hc
    have hz : penalty (signedWeight g t) p = 0 := by
      rw [← cost_sub_signedFloor_eq, hp, sub_self]
    obtain ⟨hi, he⟩ := (penalty_eq_zero_iff _ _).mp hz
    apply he i j hw
    change EqvGen (fun a b => 0 < signedWeight g t (a,b)) i j at hc
    clear hw
    induction hc with
    | rel a b h => exact hi a b h
    | refl => exact p.iseqv.refl _
    | symm a b _ ih => exact p.iseqv.symm ih
    | trans a b c _ _ ihj ihk => exact p.iseqv.trans ihj ihk
  · intro h
    refine ⟨positiveComponents (signedWeight g t), sub_eq_zero.mp ?_⟩
    rw [cost_sub_signedFloor_eq, penalty_eq_zero_iff]
    exact ⟨fun i j hi => EqvGen.rel i j hi, h⟩

/-- A two-block organization defined by membership in a cut. -/
def cutPartition (S : Finset I) : Setoid I := Setoid.ker fun i => i ∈ S

/-- Positive charges paid by the cut. -/
noncomputable def cutCost (w : I × I → ℝ) (S : Finset I) : ℝ :=
  ∑ e, positiveCharge w (cutPartition S) e

/-- Negative charges paid by integrating every task. -/
noncomputable def negativeTotal (w : I × I → ℝ) : ℝ :=
  ∑ e, max (-w e) 0

open Classical in
/-- A class of a separating partition gives a cut with no larger positive charge. -/
theorem cutCost_le_of_class (w : I × I → ℝ) (p : Setoid I) (s : I) :
    cutCost w (univ.filter fun i => p.r s i) ≤ ∑ e, positiveCharge w p e := by
  classical
  unfold cutCost
  apply sum_le_sum
  intro e _
  by_cases hp : p.r e.1 e.2
  · have hh : (cutPartition (univ.filter fun i => p.r s i)).r e.1 e.2 := by
      change (e.1 ∈ univ.filter fun i => p.r s i) = (e.2 ∈ univ.filter fun i => p.r s i)
      simp only [mem_filter, mem_univ, true_and]
      exact propext ⟨fun h => p.iseqv.trans h hp,
        fun h => p.iseqv.trans h (p.iseqv.symm hp)⟩
    simp [positiveCharge, hp, hh]
  · rw [show positiveCharge w p e = max (w e) 0 by simp [positiveCharge, hp]]
    unfold positiveCharge
    split_ifs <;> simp

open Classical in
/-- For a single possible negative unordered pair, every integrated
organization pays the full negative charge, and every separating one pays none. -/
theorem sum_negativeCharge_of_single_pair (w : I × I → ℝ) (p : Setoid I) (s t : I)
    (h : ∀ e : I × I, w e < 0 → e = (s,t) ∨ e = (t,s)) :
    (∑ e, negativeCharge w p e) = if p.r s t then negativeTotal w else 0 := by
  classical
  by_cases hp : p.r s t
  · simp only [hp, ite_true]
    unfold negativeTotal
    apply sum_congr rfl
    intro e _
    by_cases hw : w e < 0
    · rcases h e hw with rfl | rfl
      · simp [negativeCharge, hp]
      · simp [negativeCharge, p.iseqv.symm hp]
    · simp [negativeCharge, max_eq_right (neg_nonpos.mpr (le_of_not_gt hw))]
  · simp only [hp, ite_false]
    apply sum_eq_zero
    intro e _
    by_cases hw : w e < 0
    · rcases h e hw with rfl | rfl
      · simp [negativeCharge, hp]
      · have hs : ¬ p.r t s := fun hr => hp (p.iseqv.symm hr)
        simp [negativeCharge, hs]
    · simp [negativeCharge, max_eq_right (neg_nonpos.mpr (le_of_not_gt hw))]

/-- For a separating cut, all negative charges disappear under the one-pair premise. -/
theorem penalty_eq_cutCost (w : I × I → ℝ) {s t : I} (S : Finset I)
    (hs : s ∈ S) (ht : t ∉ S)
    (h : ∀ e : I × I, w e < 0 → e = (s,t) ∨ e = (t,s)) :
    penalty w (cutPartition S) = cutCost w S := by
  classical
  have hst : ¬ (cutPartition S).r s t := fun hh => ht (Eq.mp hh hs)
  simp [penalty, sum_add_distrib, cutCost, sum_negativeCharge_of_single_pair w _ s t h, hst]

/-- Integrating every task incurs exactly the total negative charge. -/
theorem penalty_universal (w : I × I → ℝ) :
    penalty w (Setoid.ker fun _ : I => ()) = negativeTotal w := by
  classical
  simp [penalty, positiveCharge, negativeCharge, negativeTotal]

/-- Any separating cut of minimum positive weight certifies the exact optimal
partition penalty: the cheaper of full integration and that cut. -/
theorem single_pair_optimal_penalty (w : I × I → ℝ) {s t : I} (S : Finset I)
    (hs : s ∈ S) (ht : t ∉ S)
    (h : ∀ e : I × I, w e < 0 → e = (s,t) ∨ e = (t,s))
    (hmin : ∀ U : Finset I, s ∈ U → t ∉ U → cutCost w S ≤ cutCost w U) :
    IsLeast (Set.range (penalty w)) (min (negativeTotal w) (cutCost w S)) := by
  classical
  constructor
  · by_cases hc : negativeTotal w ≤ cutCost w S
    · rw [min_eq_left hc]
      exact ⟨Setoid.ker fun _ : I => (), penalty_universal w⟩
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hc))]
      exact ⟨cutPartition S, penalty_eq_cutCost w S hs ht h⟩
  · rintro x ⟨p, rfl⟩
    by_cases hp : p.r s t
    · have hn := sum_nonneg (s := (univ : Finset (I × I)))
          (fun e _ => positiveCharge_nonneg w p e)
      unfold penalty
      simp only [sum_add_distrib, sum_negativeCharge_of_single_pair w p s t h, hp, ite_true]
      exact (min_le_left _ _).trans (by linarith)
    · have hcs : s ∈ univ.filter (fun i => p.r s i) := by simp
      have hct : t ∉ univ.filter (fun i => p.r s i) := by simp [hp]
      have hc := (hmin _ hcs hct).trans (cutCost_le_of_class w p s)
      unfold penalty
      simp only [sum_add_distrib, sum_negativeCharge_of_single_pair w p s t h, hp, ite_false,
        add_zero]
      exact (min_le_right _ _).trans hc

/-- A minimum separating cut exists on any finite task set with distinct endpoints. -/
theorem exists_min_cut (w : I × I → ℝ) {s t : I} (hst : s ≠ t) :
    ∃ S : Finset I, s ∈ S ∧ t ∉ S ∧
      ∀ U : Finset I, s ∈ U → t ∉ U → cutCost w S ≤ cutCost w U := by
  classical
  let cuts : Finset (Finset I) := univ.filter fun S => s ∈ S ∧ t ∉ S
  have hne : cuts.Nonempty := ⟨{s}, by simp [cuts, Ne.symm hst]⟩
  obtain ⟨S, hS, hm⟩ := cuts.exists_min_image (cutCost w) hne
  have hx := (mem_filter.mp hS).2
  exact ⟨S, hx.1, hx.2, fun U hu hv => hm U (mem_filter.mpr ⟨mem_univ _, hu, hv⟩)⟩

/-- The exact optimal original organization cost with one possible negative
unordered pair is the strengthened floor plus the cheaper of full integration
and a minimum separating cut. Both alternatives are attained by actual partitions. -/
theorem exists_single_pair_optimal_cost (g t : I × I → ℝ) {a b : I} (hab : a ≠ b)
    (h : ∀ e : I × I, signedWeight g t e < 0 → e = (a,b) ∨ e = (b,a)) :
    ∃ S : Finset I, a ∈ S ∧ b ∉ S ∧
      (∀ U : Finset I, a ∈ U → b ∉ U →
        cutCost (signedWeight g t) S ≤ cutCost (signedWeight g t) U) ∧
      IsLeast (Set.range (cost g t))
        (signedFloor g t +
          min (negativeTotal (signedWeight g t)) (cutCost (signedWeight g t) S)) := by
  obtain ⟨S, ha, hb, hm⟩ := exists_min_cut (signedWeight g t) hab
  obtain ⟨⟨p, hp⟩, hle⟩ := single_pair_optimal_penalty (signedWeight g t) S ha hb h hm
  refine ⟨S, ha, hb, hm, ⟨⟨p, ?_⟩, ?_⟩⟩
  · have he := cost_sub_signedFloor_eq g t p
    linarith
  · rintro _ ⟨q, rfl⟩
    have hq := hle (Set.mem_range_self q)
    have he := cost_sub_signedFloor_eq g t q
    linarith

end MathEconLib.Choice.OrganizationBoundary
