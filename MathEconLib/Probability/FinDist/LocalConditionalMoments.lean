/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Conditional moments of nonnegative local statistics

Kang and Kim (2026), *A proof of the Bollobás–Eldridge–Catlin conjecture*,
[Hexagon 2612.10988v1](https://hexagonmath.org/pdf/2612.10988v1), Lemma 4.5,
bound a local statistic of a random permutation using conditional first
moments after prescribed positions. The argument uses locality and finite
conditioning, rather than independence or the uniform permutation measure.

Here the probability law is any native finite distribution. Observations
may be correlated and may be arbitrary functions of the hidden state.
Each nonnegative summand depends on a finite set of at most h observations.
A first-moment bound on every positive-mass fiber exposed at at most m
positions gives a kth-moment bound when the initial exposure and k-1
further local terms fit in m. The proof partitions a fiber into finer
fibers and applies the induction hypothesis after fixing a first term.

The real-mass argument below is independently implemented from the paper's
mathematical mechanism, not copied from its companion Lean repository at
dykang-math/BEC-lean commit dad6e58be786a6c9758a7e1131cab6e5b8774abd,
Papers/Shared/Probability/ConditionalMoments.lean (blob 7a9a6769),
MomentTail.lean (blob b66cf9ec), and LocalStatistics.lean.
No global independence assumption and no mathematical priority claim are made.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist
open Finset

variable {Ω O V I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq O]
variable [Fintype I] (obs : O → Ω → V)

/-- The states consistent with the observations of a on the finite set S. -/
def observationCell (S : Finset O) (a : Ω) : Finset Ω := by
  classical
  exact univ.filter fun x => ∀ j ∈ S, obs j x = obs j a

omit [DecidableEq Ω] [DecidableEq O] in
private theorem mem_cell (S : Finset O) (a x : Ω) :
    x ∈ observationCell obs S a ↔ ∀ j ∈ S, obs j x = obs j a := by
  classical
  simp [observationCell]

omit [DecidableEq Ω] [DecidableEq O] in
private theorem cell_eq_iff (S : Finset O) (x a : Ω) :
    observationCell obs S x = observationCell obs S a ↔ x ∈ observationCell obs S a := by
  constructor
  · intro h
    have hx : x ∈ observationCell obs S x := (mem_cell obs S x x).2 fun _ _ => rfl
    rwa [h] at hx
  · intro h
    have h' := (mem_cell obs S a x).1 h
    ext z
    simp only [mem_cell]
    constructor
    · intro hz j hj
      exact (hz j hj).trans (h' j hj)
    · intro hz j hj
      exact (hz j hj).trans (h' j hj).symm

omit [DecidableEq Ω] [DecidableEq O] in
private theorem cell_refinement {S T : Finset O} (hST : S ⊆ T) {a b : Ω}
    (hb : b ∈ observationCell obs S a) :
    observationCell obs T b ⊆ observationCell obs S a := by
  intro x hx
  apply (mem_cell obs S a x).2
  intro j hj
  exact ((mem_cell obs T b x).1 hx j (hST hj)).trans ((mem_cell obs S a b).1 hb j hj)

/-- Event-restricted real expectation, without division by the event mass. -/
private def restricted (d : FinDist Ω) (C : Finset Ω) (g : Ω → ℝ) : ℝ :=
  ∑ x ∈ C, d.pmf x * g x

private theorem probEvent_cell_sum (d : FinDist Ω) (C : Finset Ω) :
    d.probEvent {x | x ∈ C} = ∑ x ∈ C, d.pmf x := by
  rw [probEvent_eq_sum_filter]
  have h : univ.filter (fun x : Ω => x ∈ ({x | x ∈ C} : Set Ω)) = C := by
    ext x
    simp
  rw [h]
  simp only [pmf_eq_coe]

private theorem conditional_weighted (d : FinDist Ω) (C : Finset Ω) (g : Ω → ℝ) :
    d.probEvent {x | x ∈ C} * (d.conditionalOnOrSelf {x | x ∈ C}).expect g =
      restricted d C g := by
  have h := d.probEvent_smul_expect_conditionalOnOrSelf {x | x ∈ C} g
  rw [expect_eq_sum, expect_eq_sum] at h
  simp only [smul_eq_mul, mul_ite, mul_zero, Set.mem_ofPred_eq] at h
  rw [← sum_filter] at h
  have he : univ.filter (fun x : Ω => x ∈ C) = C := by ext x; simp
  rwa [he] at h

omit [DecidableEq Ω] [DecidableEq O] in
/-- Multiplication by a nonnegative local factor allows a fiberwise
bound on a continuation to be summed over the original coarser fiber. -/
private theorem factor_bound (d : FinDist Ω) (S T : Finset O) (a : Ω)
    (hST : S ⊆ T) (f g : Ω → ℝ) (r : ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hlocal : ∀ x y, (∀ j ∈ T, obs j x = obs j y) → f x = f y)
    (hbound : ∀ b, restricted d (observationCell obs T b) g ≤
      r * ∑ x ∈ observationCell obs T b, d.pmf x) :
    restricted d (observationCell obs S a) (fun x => f x * g x) ≤
      r * restricted d (observationCell obs S a) f := by
  classical
  let A := observationCell obs S a
  let tag := observationCell obs T
  unfold restricted
  rw [← Finset.sum_fiberwise A tag (fun x => d.pmf x * (f x * g x)),
    ← Finset.sum_fiberwise A tag (fun x => d.pmf x * f x), mul_sum]
  apply sum_le_sum
  intro C _
  let P := A.filter (fun x => tag x = C)
  change (∑ x ∈ P, d.pmf x * (f x * g x)) ≤ r * ∑ x ∈ P, d.pmf x * f x
  by_cases hP : P.Nonempty
  · obtain ⟨b, hb⟩ := hP
    have hbA : b ∈ A := (mem_filter.mp hb).1
    have hbC : tag b = C := (mem_filter.mp hb).2
    have he : P = observationCell obs T b := by
      ext x
      change x ∈ A.filter (fun x => tag x = C) ↔ _
      rw [mem_filter, ← hbC]
      change (x ∈ A ∧ observationCell obs T x = observationCell obs T b) ↔ _
      rw [cell_eq_iff]
      exact ⟨And.right, fun hx => ⟨cell_refinement obs hST hbA hx, hx⟩⟩
    have hF (x) (hx : x ∈ P) : f x = f b := by
      rw [he] at hx
      exact hlocal x b ((mem_cell obs T b x).1 hx)
    have hg : (∑ x ∈ P, d.pmf x * g x) ≤ r * ∑ x ∈ P, d.pmf x := by
      rw [he]
      exact hbound b
    have hfg : (∑ x ∈ P, d.pmf x * (f x * g x)) =
        f b * ∑ x ∈ P, d.pmf x * g x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hF x hx]
      ring
    have hfs : (∑ x ∈ P, d.pmf x * f x) = f b * ∑ x ∈ P, d.pmf x := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [hF x hx, mul_comm]
    rw [hfg, hfs]
    calc
      _ ≤ f b * (r * ∑ x ∈ P, d.pmf x) := mul_le_mul_of_nonneg_left hg (hf b)
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hP]
    simp

omit [DecidableEq Ω] [DecidableEq O] in
/-- The successor-order invariant needs only k additional exposures for a
moment of order k + 1: the last factor is bounded by a first moment. -/
private theorem weighted_moment_succ (d : FinDist Ω) (term : I → Ω → ℝ)
    (loc : I → Finset O) (h m : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (hn : ∀ i x, 0 ≤ term i x) (hsize : ∀ i, (loc i).card ≤ h)
    (hlocal : ∀ i x y, (∀ j ∈ loc i, obs j x = obs j y) → term i x = term i y)
    (hmean : ∀ S a, S.card ≤ m →
      restricted d (observationCell obs S a) (fun x => ∑ i, term i x) ≤
        ν * ∑ x ∈ observationCell obs S a, d.pmf x) :
    ∀ k S a, S.card + h * k ≤ m →
      restricted d (observationCell obs S a) (fun x => (∑ i, term i x) ^ (k + 1)) ≤
        ν ^ (k + 1) * ∑ x ∈ observationCell obs S a, d.pmf x := by
  classical
  intro k
  induction k with
  | zero =>
    intro S a hs
    simpa using hmean S a (by simpa using hs)
  | succ k ih =>
    intro S a hs
    let X : Ω → ℝ := fun x => ∑ i, term i x
    let C := observationCell obs S a
    have hbudget (i : I) : (S ∪ loc i).card + h * k ≤ m := by
      calc
        _ ≤ S.card + (loc i).card + h * k := Nat.add_le_add_right (card_union_le S (loc i)) _
        _ ≤ S.card + h + h * k := Nat.add_le_add_right (Nat.add_le_add_left (hsize i) _) _
        _ = S.card + h * (k + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ m := hs
    have hi (i : I) : restricted d C (fun x => term i x * X x ^ (k + 1)) ≤
        ν ^ (k + 1) * restricted d C (term i) :=
      factor_bound obs d S (S ∪ loc i) a subset_union_left _ _ _
        (hn i) (fun x y H => hlocal i x y fun j hj => H j (mem_union_right _ hj))
        (fun b => ih (S ∪ loc i) b (hbudget i))
    have hsum : restricted d C (fun x => X x ^ (k + 2)) =
        ∑ i, restricted d C (fun x => term i x * X x ^ (k + 1)) := by
      unfold restricted
      calc
        _ = ∑ x ∈ C, d.pmf x * (∑ i, term i x * X x ^ (k + 1)) := by
          apply sum_congr rfl
          intro x _
          rw [← sum_mul]
          change d.pmf x * X x ^ (k + 2) = d.pmf x * (X x * X x ^ (k + 1))
          exact congrArg (fun y => d.pmf x * y) (pow_succ' (X x) (k + 1))
        _ = _ := by simp only [mul_sum]; rw [sum_comm]
    have hlin : ∑ i, restricted d C (term i) = restricted d C X := by
      unfold restricted X
      rw [sum_comm]
      exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    have hs' : S.card ≤ m := (Nat.le_add_right _ _).trans hs
    change restricted d C (fun x => X x ^ (k + 2)) ≤ ν ^ (k + 2) * ∑ x ∈ C, d.pmf x
    calc
      _ = ∑ i, restricted d C (fun x => term i x * X x ^ (k + 1)) := hsum
      _ ≤ ∑ i, ν ^ (k + 1) * restricted d C (term i) := sum_le_sum fun i _ => hi i
      _ = ν ^ (k + 1) * restricted d C X := by rw [← mul_sum, hlin]
      _ ≤ ν ^ (k + 1) * (ν * ∑ x ∈ C, d.pmf x) :=
        mul_le_mul_of_nonneg_left (hmean S a hs') (pow_nonneg hν _)
      _ = _ := by rw [pow_succ]; ring

omit [DecidableEq O] in
/-- Arbitrary finite correlated observations: a uniform conditional first
moment bound immediately controls all affordable higher moments. For positive
order k, the sharp exposure accounting uses k-1, not k, local terms. -/
theorem conditional_local_moment_le (d : FinDist Ω) (term : I → Ω → ℝ)
    (loc : I → Finset O) (h m : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (hn : ∀ i x, 0 ≤ term i x) (hsize : ∀ i, (loc i).card ≤ h)
    (hlocal : ∀ i x y, (∀ j ∈ loc i, obs j x = obs j y) → term i x = term i y)
    (hmean : ∀ S a, S.card ≤ m → 0 < d.probEvent {x | x ∈ observationCell obs S a} →
      (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect
        (fun x => ∑ i, term i x) ≤ ν)
    (S : Finset O) (a : Ω) (hp : 0 < d.probEvent {x | x ∈ observationCell obs S a})
    (k : ℕ) (hbudget : S.card + h * (k - 1) ≤ m) :
    (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect
      (fun x => (∑ i, term i x) ^ k) ≤ ν ^ k := by
  classical
  have hm : ∀ T b, T.card ≤ m →
      restricted d (observationCell obs T b) (fun x => ∑ i, term i x) ≤
        ν * ∑ x ∈ observationCell obs T b, d.pmf x := by
    intro T b ht
    rw [← conditional_weighted, ← probEvent_cell_sum, mul_comm ν]
    by_cases hz : d.probEvent {x | x ∈ observationCell obs T b} = 0
    · rw [hz, zero_mul, zero_mul]
    · have hnon := d.probEvent_nonneg {x | x ∈ observationCell obs T b}
      exact mul_le_mul_of_nonneg_left (hmean T b ht (lt_of_le_of_ne hnon (Ne.symm hz))) hnon
  cases k with
  | zero => simp [expect_const]
  | succ k =>
    have h' := weighted_moment_succ obs d term loc h m ν hν hn hsize hlocal hm k S a
      (by simpa using hbudget)
    rw [← conditional_weighted, ← probEvent_cell_sum, mul_comm (ν ^ (k + 1))] at h'
    exact le_of_mul_le_mul_left h' hp

omit [DecidableEq O] in
/-- Conditional Markov inequality with a locality-certified kth moment.
An exact geometric tail bound holds without independent observations. -/
theorem conditional_local_tail_le (d : FinDist Ω) (term : I → Ω → ℝ)
    (loc : I → Finset O) (h m : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (hn : ∀ i x, 0 ≤ term i x) (hsize : ∀ i, (loc i).card ≤ h)
    (hlocal : ∀ i x y, (∀ j ∈ loc i, obs j x = obs j y) → term i x = term i y)
    (hmean : ∀ S a, S.card ≤ m → 0 < d.probEvent {x | x ∈ observationCell obs S a} →
      (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect
        (fun x => ∑ i, term i x) ≤ ν)
    (S : Finset O) (a : Ω) (hp : 0 < d.probEvent {x | x ∈ observationCell obs S a})
    (k : ℕ) (hbudget : S.card + h * (k - 1) ≤ m) (t : ℝ) (ht : 0 < t) :
    (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).probEvent
      {x | t ≤ ∑ i, term i x} ≤ (ν / t)^k := by
  classical
  let D := d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}
  let X : Ω → ℝ := fun x => ∑ i, term i x
  have hX (x) : 0 ≤ X x := sum_nonneg fun i _ => hn i x
  have hm : D.expect (fun x => X x ^ k) ≤ ν ^ k :=
    conditional_local_moment_le obs d term loc h m ν hν hn hsize hlocal hmean S a hp k hbudget
  have hmark : t ^ k * D.probEvent {x | t ≤ X x} ≤ D.expect (fun x => X x ^ k) := by
    rw [probEvent_eq_sum_ite, mul_sum, expect_eq_sum]
    apply sum_le_sum
    intro x _
    simp only [Set.mem_ofPred_eq, smul_eq_mul, pmf_eq_coe]
    by_cases hx : t ≤ X x
    · rw [ite_eq_left hx, mul_comm (t ^ k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx k) (D.nonneg x)
    · rw [ite_eq_right hx, mul_zero]
      exact mul_nonneg (D.nonneg x) (pow_nonneg (hX x) _)
  change D.probEvent {x | t ≤ X x} ≤ (ν / t)^k
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos ht k)).2
  rw [mul_comm]
  exact hmark.trans hm

/-! ## Specializations and boundary controls -/

omit [DecidableEq O] in
/-- Constant nonnegative local terms attain the conditional moment bound on
every positive-mass fiber, including arbitrarily correlated laws. -/
theorem conditional_local_moment_sharp (d : FinDist Ω) (ν : ℝ) (hν : 0 ≤ ν) (k : ℕ) :
    ∃ f : Unit → Ω → ℝ, (∀ i x, 0 ≤ f i x) ∧ (∀ i x y, f i x = f i y) ∧
      (∀ S a, (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect
        (fun x => ∑ i, f i x) = ν) ∧
      ∀ S a, (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect
        (fun x => (∑ i, f i x)^k) = ν ^ k := by
  refine ⟨fun _ _ => ν, fun _ _ => hν, fun _ _ _ => rfl, ?_, ?_⟩
  · intro S a
    simp [expect_const]
  · intro S a
    simp [expect_const]

section Permutation

variable {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J]

local instance : Fintype (Equiv.Perm P) := fintypePerm
local instance : DecidableEq (Equiv.Perm P) := Classical.decEq _

/-- A direct two-position uniform-permutation specialization, with exact
geometric tail bound; conditioning can prescribe any consistent initial set
of positions. Unlike Lemma 4.5, the moment order and exposure budget are free. -/
theorem uniform_permutation_local_tail_le (term : J → Equiv.Perm P → ℝ)
    (loc : J → Finset P) (m : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (hn : ∀ i x, 0 ≤ term i x) (hsize : ∀ i, (loc i).card ≤ 2)
    (hlocal : ∀ i x y, (∀ j ∈ loc i, x j = y j) → term i x = term i y)
    (hmean : ∀ (S : Finset P) (a : Equiv.Perm P), S.card ≤ m →
      0 < (FinDist.uniform (α := Equiv.Perm P)).probEvent
        {x | x ∈ observationCell (fun j (σ : Equiv.Perm P) => σ j) S a} →
      ((FinDist.uniform (α := Equiv.Perm P)).conditionalOnOrSelf
        {x | x ∈ observationCell (fun j (σ : Equiv.Perm P) => σ j) S a}).expect
        (fun x => ∑ i, term i x) ≤ ν)
    (S : Finset P) (a : Equiv.Perm P)
    (hp : 0 < (FinDist.uniform (α := Equiv.Perm P)).probEvent
      {x | x ∈ observationCell (fun j (σ : Equiv.Perm P) => σ j) S a})
    (k : ℕ) (hbudget : S.card + 2 * (k - 1) ≤ m) (t : ℝ) (ht : 0 < t) :
    ((FinDist.uniform (α := Equiv.Perm P)).conditionalOnOrSelf
      {x | x ∈ observationCell (fun j (σ : Equiv.Perm P) => σ j) S a}).probEvent
      {x | t ≤ ∑ i, term i x} ≤ (ν / t)^k :=
  conditional_local_tail_le (fun j (σ : Equiv.Perm P) => σ j) FinDist.uniform term loc 2 m ν
    hν hn hsize hlocal hmean S a hp k hbudget t ht

end Permutation

omit [DecidableEq Ω] in
/-- A full event leaves a finite distribution unchanged. -/
private theorem conditional_eq_self_of_forall (d : FinDist Ω) (E : Set Ω)
    [DecidablePred (· ∈ E)] (he : ∀ x, x ∈ E) :
    d.conditionalOnOrSelf E = d := by
  have hp : d.probEvent E = 1 := by
    rw [probEvent_eq_sum_ite]
    simp only [he, ite_true, ← pmf_eq_coe, d.sum_one]
  apply FinDist.ext
  intro x
  have h := d.probEvent_mul_conditionalOnOrSelf_apply E x
  simp only [hp, one_mul, he, ite_true] at h
  simpa only [pmf_eq_coe] using h

/-- With exposure budget zero, an equiprobable nonnegative binary statistic
has first moment one and second moment two. Here the single local term is
determined by one observation; the second moment would require budget one. -/
theorem local_moment_budget_counterexample :
    let obs : Unit → Bool → Bool := fun _ x => x
    ∃ d : FinDist Bool, ∃ g : Bool → ℝ,
      (∀ x, 0 ≤ g x) ∧ (∀ x y, obs () x = obs () y → g x = g y) ∧
      (∀ S a, S.card ≤ 0 →
        (d.conditionalOnOrSelf {x | x ∈ observationCell obs S a}).expect g = 1) ∧
      0 < d.probEvent {x | x ∈ observationCell obs ∅ true} ∧
      (d.conditionalOnOrSelf {x | x ∈ observationCell obs ∅ true}).expect
        (fun x => g x ^ 2) = 2 := by
  classical
  let obs : Unit → Bool → Bool := fun _ x => x
  let d : FinDist Bool := FinDist.uniform
  let g : Bool → ℝ := fun x => if x = true then 2 else 0
  have hfull (a x : Bool) : x ∈ observationCell obs ∅ a := by
    simp [observationCell]
  have hcell (a : Bool) : d.conditionalOnOrSelf {x | x ∈ observationCell obs ∅ a} = d :=
    conditional_eq_self_of_forall d _ (hfull a)
  have hmass (a : Bool) : d.probEvent {x | x ∈ observationCell obs ∅ a} = 1 := by
    rw [probEvent_eq_sum_ite]
    simp only [Set.mem_ofPred_eq, hfull, ite_true, ← pmf_eq_coe, d.sum_one]
  have hmean : d.expect g = 1 := by
    norm_num [expect_eq_sum, smul_eq_mul, d, g, uniform_pmf, Fintype.sum_bool]
  have hsq : d.expect (fun x => g x ^ 2) = 2 := by
    norm_num [expect_eq_sum, smul_eq_mul, d, g, uniform_pmf, Fintype.sum_bool]
  refine ⟨d, g, fun x => ?_, fun x y h => congrArg g h, ?_, ?_, ?_⟩
  · cases x <;> norm_num [g]
  · intro S a hS
    have he : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    rw [he, hcell]
    exact hmean
  · rw [hmass]
    norm_num
  · rw [hcell]
    exact hsq

end MathEconLib.Probability.FinDist
