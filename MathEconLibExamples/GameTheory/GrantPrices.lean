/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.GrantInterval
public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching prices for the minimum robust grant

At a least-cost payment plan, nonnegative prices on binding rows reproduce total
payment differences for every proposed allocation. Evaluating at zero gives
the lower endpoint directly from the priced requirements. Ceiling rows enter
with negative sign. The proof uses the algebraic alternative from MM2.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.GrantInterval

open Finset Optimization

variable {I Ω : Type*} [Fintype I]

private def bill : Module.Dual ℝ (I → ℝ) where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

private def slope (r : Row I Ω) : Module.Dual ℝ (I → ℝ) :=
  match r with
  | none => bill
  | some (.inl i) => LinearMap.proj i
  | some (.inr (.inl i)) => -LinearMap.proj i
  | some (.inr (.inr (S, _))) => ∑ i ∈ S, LinearMap.proj i

variable (lo hi : I → ℝ) (v : Finset I → Ω → ℝ) (B : ℝ)

private theorem change_row (x d : I → ℝ) (t : ℝ) (r : Row I Ω) :
    (program lo hi v B).ineq r (x + t • d) =
      (program lo hi v B).ineq r x + t * slope r d := by
  rcases r with _ | (i | i | ⟨S, ω⟩) <;>
    simp [program, slope, bill, LinearMap.sum_apply, sum_add_distrib, mul_sum] <;> ring

private theorem small_move {J : Type*} [Finite J] (a b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j = 0 → 0 ≤ b j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 0 ≤ a j + t * b j := by
  let _ := Fintype.ofFinite J
  let A := univ.filter fun j => b j < 0
  rcases A.eq_empty_or_nonempty with he | hn
  · refine ⟨1, zero_lt_one, fun j => add_nonneg (ha j) (mul_nonneg zero_le_one ?_)⟩
    by_contra! h
    have : j ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [he] at this
  obtain ⟨k, hk, hm⟩ := A.exists_min_image (fun j => a j / -b j) hn
  have hk' := (mem_filter.mp hk).2
  have hp := div_pos ((ha k).lt_of_ne (fun h => hk'.not_ge (hb k h.symm))) (neg_pos.mpr hk')
  refine ⟨_, hp, fun j => ?_⟩
  rcases le_or_gt 0 (b j) with h | h
  · exact add_nonneg (ha j) (mul_nonneg hp.le h)
  · have := (le_div_iff₀ (neg_pos.mpr h)).mp (hm j (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith

variable [Fintype Ω]

/-- Binding constraints exactly price every departure from a minimizing plan. -/
theorem prices (x : I → ℝ) (hx : x ∈ (program lo hi v B).solutions) :
    ∃ p : Row I Ω → ℝ, (∀ r, 0 ≤ p r) ∧
      (∀ r, p r * (program lo hi v B).ineq r x = 0) ∧
      ∀ y : I → ℝ, (∑ i, y i) = (∑ i, x i) +
        ∑ r, p r * (program lo hi v B).ineq r y := by
  classical
  let P := program lo hi v B
  obtain ⟨hf, hm⟩ := (P.mem_solutions_iff).mp hx
  let A := univ.filter fun r => P.ineq r x = 0
  have h (d : I → ℝ) (hd : ∀ r ∈ A, 0 ≤ slope r d) : 0 ≤ bill d := by
    obtain ⟨t, ht, ht'⟩ := small_move (fun r => P.ineq r x) (fun r => slope r d)
      hf.1 (fun r hr => hd r (mem_filter.mpr ⟨mem_univ _, hr⟩))
    have hy : x + t • d ∈ P.feasible :=
      ⟨fun r => by unfold P; rw [change_row]; exact ht' r, fun j => nomatch j⟩
    have hcost : -bill (x + t • d) ≤ -bill x := hm hy
    rw [map_add, map_smul, smul_eq_mul] at hcost
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * bill d) ht
  obtain ⟨c, hc, he⟩ := Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg A slope bill h
  let p := fun r => if r ∈ A then c r else 0
  refine ⟨p, fun r => by unfold p; split; exacts [hc r, le_rfl], ?_, fun y => ?_⟩
  · intro r
    by_cases hr : r ∈ A
    · have hz : (program lo hi v B).ineq r x = 0 := (mem_filter.mp hr).2
      rw [hz, mul_zero]
    · simp [p, hr]
  · have hy : bill (y - x) = ∑ r ∈ A, c r * slope r (y - x) := by
      conv => lhs; rw [he]
      simp [LinearMap.sum_apply]
    rw [map_sub] at hy
    change bill y = bill x + _
    rw [← sub_eq_iff_eq_add', hy, ← sum_subset (subset_univ A)
      (f := fun r => p r * (program lo hi v B).ineq r y) (by intro r _ hr; simp [p, hr])]
    apply sum_congr rfl
    intro r hr
    have hz : (program lo hi v B).ineq r x = 0 := (mem_filter.mp hr).2
    have hr' := change_row lo hi v B x (y - x) 1 r
    rw [one_smul, add_sub_cancel, hz, zero_add, one_mul] at hr'
    simp only [p, ite_eq_left hr, hr']

/-- Price every requirement at zero payment and subtract the baseline.
Ceilings contribute negatively because their slack at zero is the cap itself. -/
def pricedGrant (p : Row I Ω → ℝ) : ℝ :=
  -(∑ r, p r * (program lo hi v B).ineq r 0) - B

/-- A certificate is checked without a candidate optimal allocation. -/
def Certifies (p : Row I Ω → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ y : I → ℝ, (∑ i, y i) = B + pricedGrant lo hi v B p +
    ∑ r, p r * (program lo hi v B).ineq r y

/-- It suffices to check one unit payment per member. No universal search
over real allocations is needed to validate the pricing identity. -/
theorem certifies_iff_units [DecidableEq I] (p : Row I Ω → ℝ) :
    Certifies lo hi v B p ↔ (∀ r, 0 ≤ p r) ∧
      ∀ i : I, (1 : ℝ) = B + pricedGrant lo hi v B p +
        ∑ r, p r * (program lo hi v B).ineq r (Pi.single i 1) := by
  let L : Module.Dual ℝ (I → ℝ) := ∑ r, p r • slope r
  have key (y : I → ℝ) : B + pricedGrant lo hi v B p +
      (∑ r, p r * (program lo hi v B).ineq r y) = L y := by
    have h (r : Row I Ω) : (program lo hi v B).ineq r y =
        (program lo hi v B).ineq r 0 + slope r y := by
      simpa only [one_smul, zero_add, one_mul] using change_row lo hi v B 0 y 1 r
    simp only [pricedGrant, h, mul_add, sum_add_distrib, L, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [Certifies, key]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i
    simpa [Pi.single_apply] using h (Pi.single i 1)
  · intro h y
    have hy : y = ∑ i, y i • (Pi.single i 1 : I → ℝ) := by
      funext j
      simp [Pi.single_apply]
    conv => rhs; rw [hy, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, ← h, smul_eq_mul, mul_one]

/-- Every certified price gives a lower bound on every disbursable grant. -/
theorem grant_lower_bound (p : Row I Ω → ℝ) (hp : Certifies lo hi v B p)
    (g : ℝ) (hg : Funds lo hi v B g) : pricedGrant lo hi v B p ≤ g := by
  obtain ⟨y, hy, he⟩ := hg
  have hn : 0 ≤ ∑ r, p r * (program lo hi v B).ineq r y :=
    sum_nonneg fun r _ => mul_nonneg (hp.1 r) (hy.1 r)
  linarith [hp.2 y]

/-- One price vector attains the minimum and dominates every other certificate.
The upper endpoint still matters because the whole grant must be distributed. -/
theorem attained_grant (h : hi ∈ (program lo hi v B).feasible) :
    ∃ p : Row I Ω → ℝ, Certifies lo hi v B p ∧ 0 ≤ pricedGrant lo hi v B p ∧
      Funds lo hi v B (pricedGrant lo hi v B p) ∧
      (∀ q, Certifies lo hi v B q → pricedGrant lo hi v B q ≤ pricedGrant lo hi v B p) ∧
      ∀ g, Funds lo hi v B g ↔
        g ∈ Set.Icc (pricedGrant lo hi v B p) ((∑ i, hi i) - B) := by
  obtain ⟨x, hx, hb, hi'⟩ := grant_interval lo hi v B h
  obtain ⟨p, hp, _, he⟩ := prices lo hi v B x hx
  have hz := he 0
  simp only [Pi.zero_apply, sum_const_zero] at hz
  have hv : pricedGrant lo hi v B p = (∑ i, x i) - B := by
    unfold pricedGrant
    linarith
  have hf : Funds lo hi v B (pricedGrant lo hi v B p) :=
    ⟨x, ((program lo hi v B).mem_solutions_iff.mp hx).1, by rw [hv]; ring⟩
  refine ⟨p, ⟨hp, fun y => ?_⟩, (sub_nonneg.mpr hb).trans hv.ge, hf,
    fun q hq => grant_lower_bound lo hi v B q hq _ hf, fun g => by rw [hv, hi']⟩
  rw [hv, add_sub_cancel]
  exact he y

namespace SharedMember

/-- Grower zero participates in both potentially departing pairs. -/
def claims (S : Finset (Fin 3)) (_ : Unit) : ℝ :=
  if S = {0, 1} ∨ S = {0, 2} then 1 else 0

/-- A binding receipt limit for the common member. -/
def caps (c : ℝ) (i : Fin 3) : ℝ := if i = 0 then c else 1

/-- With a baseline of one, each unit by which the shared member's ceiling
falls below one requires exactly one additional unit of public funding. -/
theorem cap_cost (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsLeast {g | Funds (fun _ => 0) (caps c) claims 1 g} (1 - c) := by
  constructor
  · let x : Fin 3 → ℝ := fun i => if i = 0 then c else 1 - c
    have hx (i : Fin 3) : 0 ≤ x i := by unfold x; split <;> linarith
    have he : ∑ i, x i = 1 + (1 - c) := by norm_num [Fin.sum_univ_three, x]
    refine ⟨x, (feasible_iff _ _ _ _ _).mpr ⟨by linarith, ⟨hx, ?_⟩, ?_⟩, he⟩
    · intro i
      unfold caps x
      split <;> linarith
    · intro S ω
      unfold claims
      split
      · rename_i h
        rcases h with rfl | rfl <;> norm_num [x]
      · exact sum_nonneg fun i _ => hx i
  · rintro g ⟨x, hx, he⟩
    obtain ⟨_, ⟨_, hu⟩, hv⟩ := (feasible_iff _ _ _ _ _).mp hx
    have h₀ := hu 0
    have h₁ := hv {0, 1} ()
    have h₂ := hv {0, 2} ()
    norm_num [caps, claims, Fin.sum_univ_three] at h₀ h₁ h₂ he
    linarith

end SharedMember

end MathEconLib.Examples.GrantInterval
