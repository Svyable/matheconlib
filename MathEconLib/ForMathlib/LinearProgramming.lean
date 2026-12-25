/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Farkas' lemma and strong duality for finite linear programs

The finite Farkas lemma is Alexis Akira Toda's
`Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg` (`ForMathlib.LinearAlgebra.Farkas`,
upstream #881; upstreaming to Mathlib is tracked in #952). This file builds on it, with no
second proof of Farkas' lemma, the affine and infeasibility forms and strong duality for
finite linear programs.

* **Farkas' lemma, pointwise** (`exists_nonneg_coeffs_of_forall_nonneg`): an adapter that reads
  Toda's equality of linear maps at each point.
* **Affine forms** (`exists_nonneg_coeffs_of_forall_le`, `exists_infeasibility_certificate`):
  a linear bound valid on a nonempty polyhedron `{x | G x ≤ d}` is certified by nonnegative
  multipliers, and an empty polyhedron is certified by multipliers with `yᵀ G = 0` and
  `yᵀ d < 0`.
* **Strong duality** (`exists_optimal_of_feasible`): for the program
  `max rᵀ x` subject to `x ≥ 0`, `A x = e`, `C x ≤ b`, with dual
  `min vᵀ e + pᵀ b` subject to `p ≥ 0`, `vᵀ A + pᵀ C ≥ rᵀ`, if both programs are feasible
  then both have optimal solutions and the optimal values are equal. No constraint
  qualification is needed.
* **Exactness of the feasibility hypothesis** (`not_primalFeasible_iff_exists_ray`): the
  primal program is infeasible exactly when the dual has an improving ray, so that the dual
  objective is unbounded below along it (`dualFeasible_add_ray`, `dualObjective_add_ray`).

## References

* Gyula Farkas (1902), *Theorie der einfachen Ungleichungen*, J. Reine Angew. Math. 124.
* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 4.
* Alexander Schrijver (1986), *Theory of Linear and Integer Programming*, Wiley, Chapter 7.

## Tags

Farkas lemma, theorem of the alternative, linear programming, strong duality
-/

@[expose] public noncomputable section

namespace MathEconLib.LinearProgramming

open Finset

section Farkas

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Farkas' lemma** for finitely many linear functionals, in pointwise form. If `f x ≥ 0`
whenever `gᵢ x ≥ 0` for every `i ∈ T`, then `f` is a nonnegative combination of the `gᵢ` with
`i ∈ T`. This is an adapter to `Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg`
(Alexis Akira Toda, upstream #881), which states the combination as an equality of linear
maps. -/
theorem exists_nonneg_coeffs_of_forall_nonneg {ι : Type*} (T : Finset ι)
    (g : ι → V →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (h : ∀ x, (∀ i ∈ T, 0 ≤ g i x) → 0 ≤ f x) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ x, f x = ∑ i ∈ T, y i * g i x := by
  obtain ⟨y, hy, hf⟩ := Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg T g f h
  refine ⟨y, hy, fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun hf x
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hx

end Farkas

section Affine

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The linear functional `x ↦ ∑ j, a j * x j`. -/
def dotL (a : n → ℝ) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem dotL_apply (a x : n → ℝ) : dotL a x = ∑ j, a j * x j := rfl

open Classical in
/-- The negated unit vector: `negUnit a b = -1` if `a = b` and `0` otherwise. -/
def negUnit {ι : Type*} (a b : ι) : ℝ := if a = b then -1 else 0

theorem negUnit_self {ι : Type*} (a : ι) : negUnit a a = -1 := by
  simp [negUnit]

theorem negUnit_of_ne {ι : Type*} {a b : ι} (h : a ≠ b) : negUnit a b = 0 := by
  simp [negUnit, h]

theorem sum_negUnit_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι) :
    ∑ b, negUnit a b * x b = -x a := by
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [negUnit_of_ne (Ne.symm hb), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ a) h), negUnit_self, neg_one_mul]

theorem sum_mul_negUnit {ι : Type*} [Fintype ι] (y : ι → ℝ) (b : ι) :
    ∑ a, y a * negUnit a b = -y b := by
  rw [Finset.sum_eq_single b (fun a _ ha ↦ by rw [negUnit_of_ne ha, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ b) h), negUnit_self, mul_neg_one]

theorem negUnit_inr_inr {α β : Type*} (k' k : β) :
    negUnit (Sum.inr k' : α ⊕ β) (Sum.inr k) = negUnit k' k := by
  by_cases h : k' = k
  · subst h
    rw [negUnit_self, negUnit_self]
  · rw [negUnit_of_ne h, negUnit_of_ne fun h' ↦ h (Sum.inr_injective h')]

theorem negUnit_inr_inl {α β : Type*} (k : β) (i : α) :
    negUnit (Sum.inr k : α ⊕ β) (Sum.inl i) = 0 :=
  negUnit_of_ne (by simp)

theorem sum_mul_zero (a : n → ℝ) : ∑ j, a j * (0 : n → ℝ) j = 0 := by
  simp

/-- **Homogenized Farkas lemma.** If the homogenized system `G x ≤ t d`, `t ≥ 0` implies
`cᵀ x ≤ t e`, then `c = yᵀ G` and `yᵀ d ≤ e` for some `y ≥ 0`. -/
theorem exists_nonneg_coeffs_of_homogeneous (G : m → n → ℝ) (d : m → ℝ) (c : n → ℝ) (e : ℝ)
    (h : ∀ (x : n → ℝ) (t : ℝ), 0 ≤ t → (∀ i, ∑ j, G i j * x j ≤ d i * t) →
      ∑ j, c j * x j ≤ e * t) :
    ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, c j = ∑ i, y i * G i j) ∧ ∑ i, y i * d i ≤ e := by
  classical
  let g : Option m → (n → ℝ) × ℝ →ₗ[ℝ] ℝ := fun o ↦ Option.elim o
    (LinearMap.snd ℝ (n → ℝ) ℝ)
    (fun i ↦ d i • LinearMap.snd ℝ (n → ℝ) ℝ - (dotL (G i)).comp (LinearMap.fst ℝ (n → ℝ) ℝ))
  let f : (n → ℝ) × ℝ →ₗ[ℝ] ℝ :=
    e • LinearMap.snd ℝ (n → ℝ) ℝ - (dotL c).comp (LinearMap.fst ℝ (n → ℝ) ℝ)
  have hgnone : ∀ z, g none z = z.2 := fun z ↦ rfl
  have hgsome : ∀ i z, g (some i) z = d i * z.2 - ∑ j, G i j * z.1 j := fun i z ↦ rfl
  have hf : ∀ z, f z = e * z.2 - ∑ j, c j * z.1 j := fun z ↦ rfl
  obtain ⟨Y, hY, hfY⟩ := exists_nonneg_coeffs_of_forall_nonneg Finset.univ g f (by
    rintro ⟨x, t⟩ hz
    have ht : 0 ≤ t := by simpa [hgnone] using hz none (Finset.mem_univ _)
    have hi : ∀ i, ∑ j, G i j * x j ≤ d i * t := by
      intro i
      have := hz (some i) (Finset.mem_univ _)
      rw [hgsome] at this
      linarith
    rw [hf]
    linarith [h x t ht hi])
  refine ⟨fun i ↦ Y (some i), fun i ↦ hY _, fun j ↦ ?_, ?_⟩
  · have hj := hfY (fun j' ↦ negUnit j' j, 0)
    rw [hf, Fintype.sum_option, hgnone] at hj
    simp only [hgsome, mul_zero, zero_sub, sum_mul_negUnit, neg_neg, zero_add] at hj
    exact hj
  · have he := hfY (0, 1)
    rw [hf, Fintype.sum_option, hgnone] at he
    simp only [hgsome, mul_one, sum_mul_zero, sub_zero] at he
    linarith [hY none]

theorem sum_mul_div (a x : n → ℝ) (t : ℝ) :
    ∑ j, a j * (x j / t) = (∑ j, a j * x j) / t := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem sum_mul_add_mul (a x₀ x : n → ℝ) (s : ℝ) :
    ∑ j, a j * (x₀ j + s * x j) = ∑ j, a j * x₀ j + s * ∑ j, a j * x j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Affine Farkas lemma.** A linear bound that holds on a nonempty polyhedron
`{x | G x ≤ d}` is certified by nonnegative multipliers: `c = yᵀ G` and `yᵀ d ≤ e`. -/
theorem exists_nonneg_coeffs_of_forall_le (G : m → n → ℝ) (d : m → ℝ) (c : n → ℝ) (e : ℝ)
    (hfeas : ∃ x₀ : n → ℝ, ∀ i, ∑ j, G i j * x₀ j ≤ d i)
    (h : ∀ x : n → ℝ, (∀ i, ∑ j, G i j * x j ≤ d i) → ∑ j, c j * x j ≤ e) :
    ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, c j = ∑ i, y i * G i j) ∧ ∑ i, y i * d i ≤ e := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine exists_nonneg_coeffs_of_homogeneous G d c e fun x t ht hx ↦ ?_
  rcases ht.lt_or_eq with htpos | rfl
  · have hz : ∀ i, ∑ j, G i j * (x j / t) ≤ d i := fun i ↦ by
      rw [sum_mul_div, div_le_iff₀ htpos]
      exact hx i
    have := h (fun j ↦ x j / t) hz
    rw [sum_mul_div, div_le_iff₀ htpos] at this
    exact this
  · rw [mul_zero]
    by_contra hpos
    push Not at hpos
    set s := ∑ j, c j * x j
    have hlam : 0 ≤ |e - ∑ j, c j * x₀ j| / s + 1 :=
      add_nonneg (div_nonneg (abs_nonneg _) hpos.le) zero_le_one
    have hw : ∀ i, ∑ j, G i j * (x₀ j + (|e - ∑ j, c j * x₀ j| / s + 1) * x j) ≤ d i := by
      intro i
      rw [sum_mul_add_mul]
      have hxi := hx i
      rw [mul_zero] at hxi
      have hprod := mul_nonpos_of_nonneg_of_nonpos hlam hxi
      linarith [hx₀ i]
    have hbound := h _ hw
    rw [sum_mul_add_mul] at hbound
    have hs : (|e - ∑ j, c j * x₀ j| / s + 1) * s = |e - ∑ j, c j * x₀ j| + s := by
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    rw [hs] at hbound
    have := le_abs_self (e - ∑ j, c j * x₀ j)
    linarith

/-- **Infeasibility certificate.** If the polyhedron `{x | G x ≤ d}` is empty, then some
`y ≥ 0` has `yᵀ G = 0` and `yᵀ d < 0`. -/
theorem exists_infeasibility_certificate (G : m → n → ℝ) (d : m → ℝ)
    (h : ¬ ∃ x : n → ℝ, ∀ i, ∑ j, G i j * x j ≤ d i) :
    ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * G i j = 0) ∧ ∑ i, y i * d i < 0 := by
  obtain ⟨y, hy, hc, hd⟩ := exists_nonneg_coeffs_of_homogeneous G d 0 (-1)
    fun x t ht hx ↦ by
      rcases ht.lt_or_eq with htpos | rfl
      · exact absurd ⟨fun j ↦ x j / t, fun i ↦ by
          rw [sum_mul_div, div_le_iff₀ htpos]
          exact hx i⟩ h
      · simp
  exact ⟨y, hy, fun j ↦ (hc j).symm, by linarith⟩

end Affine

section Duality

variable {J R K : Type*} [Fintype J] [Fintype R] [Fintype K]

/-- Feasibility for the primal program `max rᵀ x` subject to `x ≥ 0`, `A x = e`,
`C x ≤ b`. -/
def PrimalFeasible (A : R → J → ℝ) (e : R → ℝ) (C : K → J → ℝ) (b : K → ℝ) (x : J → ℝ) :
    Prop :=
  (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, A i j * x j = e i) ∧ ∀ k, ∑ j, C k j * x j ≤ b k

/-- Feasibility for the dual program `min vᵀ e + pᵀ b` subject to `p ≥ 0`,
`vᵀ A + pᵀ C ≥ rᵀ`. -/
def DualFeasible (A : R → J → ℝ) (C : K → J → ℝ) (r : J → ℝ) (v : R → ℝ) (p : K → ℝ) :
    Prop :=
  (∀ k, 0 ≤ p k) ∧ ∀ j, r j ≤ ∑ i, v i * A i j + ∑ k, p k * C k j

/-- The dual objective. -/
def dualObjective (e : R → ℝ) (b : K → ℝ) (v : R → ℝ) (p : K → ℝ) : ℝ :=
  ∑ i, v i * e i + ∑ k, p k * b k

variable {A : R → J → ℝ} {e : R → ℝ} {C : K → J → ℝ} {b : K → ℝ} {r : J → ℝ}

theorem sum_mul_dual_eq (x : J → ℝ) (v : R → ℝ) (p : K → ℝ) :
    ∑ j, x j * (∑ i, v i * A i j + ∑ k, p k * C k j) =
      ∑ i, v i * ∑ j, A i j * x j + ∑ k, p k * ∑ j, C k j * x j := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Weak duality.** -/
theorem objective_le_dualObjective {x : J → ℝ} (hx : PrimalFeasible A e C b x) {v : R → ℝ}
    {p : K → ℝ} (hd : DualFeasible A C r v p) :
    ∑ j, r j * x j ≤ dualObjective e b v p := by
  have h1 : ∑ j, r j * x j ≤ ∑ j, x j * (∑ i, v i * A i j + ∑ k, p k * C k j) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hd.2 j) (hx.1 j)
  rw [sum_mul_dual_eq] at h1
  have h2 : ∑ k, p k * ∑ j, C k j * x j ≤ ∑ k, p k * b k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx.2.2 k) (hd.1 k)
  have h3 : ∑ i, v i * ∑ j, A i j * x j = ∑ i, v i * e i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hx.2.1 i]
  rw [dualObjective]
  linarith

/-- The primal constraints as one system `G x ≤ d`: `-x ≤ 0`, `A x ≤ e`, `-A x ≤ -e`,
`C x ≤ b`. -/
def primalSystem (A : R → J → ℝ) (C : K → J → ℝ) : J ⊕ R ⊕ R ⊕ K → J → ℝ :=
  Sum.elim (fun j' j ↦ negUnit j' j)
    (Sum.elim A (Sum.elim (fun i j ↦ -A i j) C))

/-- The right-hand side of `primalSystem`. -/
def primalRhs (e : R → ℝ) (b : K → ℝ) : J ⊕ R ⊕ R ⊕ K → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim e (Sum.elim (fun i ↦ -e i) b))

theorem sum_neg_mul (a x : J → ℝ) : ∑ j, (-a j) * x j = -∑ j, a j * x j := by
  simp only [neg_mul, Finset.sum_neg_distrib]

omit [Fintype R] [Fintype K] in
theorem primalSystem_iff (x : J → ℝ) :
    (∀ o, ∑ j, primalSystem A C o j * x j ≤ primalRhs e b o) ↔ PrimalFeasible A e C b x := by
  simp only [Sum.forall, primalSystem, primalRhs, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hn, hA, hA', hC⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, hC⟩
    · have := hn j
      rw [sum_negUnit_mul] at this
      linarith
    · have h1 := hA i
      have h2 := hA' i
      rw [sum_neg_mul] at h2
      linarith
  · rintro ⟨hn, hA, hC⟩
    refine ⟨fun j ↦ ?_, fun i ↦ (hA i).le, fun i ↦ ?_, hC⟩
    · rw [sum_negUnit_mul]
      linarith [hn j]
    · linarith [sum_neg_mul (A i) x, hA i]

/-- Reading a dual point off multipliers of `primalSystem`: the equality multipliers net out
to `v`, the budget multipliers are `p`. -/
theorem primalSystem_coeffs (y : J ⊕ R ⊕ R ⊕ K → ℝ) (j : J) :
    ∑ o, y o * primalSystem A C o j =
      -y (Sum.inl j) + (∑ i, (y (Sum.inr (Sum.inl i)) - y (Sum.inr (Sum.inr (Sum.inl i)))) *
        A i j + ∑ k, y (Sum.inr (Sum.inr (Sum.inr k))) * C k j) := by
  have h0 : ∑ j', y (Sum.inl j') * primalSystem A C (Sum.inl j') j = -y (Sum.inl j) :=
    sum_mul_negUnit (fun j' ↦ y (Sum.inl j')) j
  have h1 : ∑ i, y (Sum.inr (Sum.inl i)) * primalSystem A C (Sum.inr (Sum.inl i)) j =
      ∑ i, y (Sum.inr (Sum.inl i)) * A i j := rfl
  have h2 : ∑ i, y (Sum.inr (Sum.inr (Sum.inl i))) *
      primalSystem A C (Sum.inr (Sum.inr (Sum.inl i))) j =
      -∑ i, y (Sum.inr (Sum.inr (Sum.inl i))) * A i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change y (Sum.inr (Sum.inr (Sum.inl i))) * -A i j = _
      ring
  have h3 : ∑ k, y (Sum.inr (Sum.inr (Sum.inr k))) *
      primalSystem A C (Sum.inr (Sum.inr (Sum.inr k))) j =
      ∑ k, y (Sum.inr (Sum.inr (Sum.inr k))) * C k j := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h0, h1, h2, h3]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem primalRhs_coeffs (y : J ⊕ R ⊕ R ⊕ K → ℝ) :
    ∑ o, y o * primalRhs e b o =
      dualObjective e b (fun i ↦ y (Sum.inr (Sum.inl i)) - y (Sum.inr (Sum.inr (Sum.inl i))))
        (fun k ↦ y (Sum.inr (Sum.inr (Sum.inr k)))) := by
  simp only [Fintype.sum_sum_type, primalRhs, Sum.elim_inl, Sum.elim_inr, dualObjective,
    mul_zero, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib, mul_neg,
    Finset.sum_neg_distrib]
  ring

/-- The dual constraints as one system in the variable `w = (v, p)`: `-p ≤ 0` and
`-(vᵀ A + pᵀ C) ≤ -r`. -/
def dualSystem (A : R → J → ℝ) (C : K → J → ℝ) : K ⊕ J → R ⊕ K → ℝ :=
  Sum.elim (fun k ω ↦ negUnit (Sum.inr k) ω)
    (fun j ↦ Sum.elim (fun i ↦ -A i j) (fun k ↦ -C k j))

/-- The right-hand side of `dualSystem`. -/
def dualRhs (r : J → ℝ) : K ⊕ J → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun j ↦ -r j)

omit [Fintype J] in
theorem dualSystem_iff (w : R ⊕ K → ℝ) :
    (∀ o, ∑ ω, dualSystem A C o ω * w ω ≤ dualRhs r o) ↔
      DualFeasible A C r (fun i ↦ w (Sum.inl i)) (fun k ↦ w (Sum.inr k)) := by
  have hsingle : ∀ k, ∑ ω, dualSystem A C (Sum.inl k) ω * w ω = -w (Sum.inr k) :=
    fun k ↦ sum_negUnit_mul w (Sum.inr k)
  have hrow : ∀ j, ∑ ω, dualSystem A C (Sum.inr j) ω * w ω =
      -(∑ i, w (Sum.inl i) * A i j + ∑ k, w (Sum.inr k) * C k j) := by
    intro j
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i, dualSystem A C (Sum.inr j) (Sum.inl i) * w (Sum.inl i) =
        -∑ i, w (Sum.inl i) * A i j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change -A i j * w (Sum.inl i) = _
        ring
    have h2 : ∑ k, dualSystem A C (Sum.inr j) (Sum.inr k) * w (Sum.inr k) =
        -∑ k, w (Sum.inr k) * C k j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change -C k j * w (Sum.inr k) = _
        ring
    rw [h1, h2]
    ring
  simp only [Sum.forall, dualRhs, Sum.elim_inl, Sum.elim_inr, hsingle, hrow]
  constructor
  · rintro ⟨hp, hr⟩
    exact ⟨fun k ↦ by linarith [hp k], fun j ↦ by linarith [hr j]⟩
  · rintro ⟨hp, hr⟩
    exact ⟨fun k ↦ by linarith [hp k], fun j ↦ by linarith [hr j]⟩

/-- **Strong duality for finite linear programs.** If the primal and the dual are both
feasible, then both have optimal solutions with equal objective values. -/
theorem exists_optimal_of_feasible (hp : ∃ x, PrimalFeasible A e C b x)
    (hd : ∃ v p, DualFeasible A C r v p) :
    ∃ x v p, PrimalFeasible A e C b x ∧ DualFeasible A C r v p ∧
      ∑ j, r j * x j = dualObjective e b v p := by
  classical
  obtain ⟨x₀, hx₀⟩ := hp
  obtain ⟨v₀, p₀, hd₀⟩ := hd
  set M := sSup {z | ∃ x, PrimalFeasible A e C b x ∧ ∑ j, r j * x j = z}
  have hne : Set.Nonempty {z | ∃ x, PrimalFeasible A e C b x ∧ ∑ j, r j * x j = z} :=
    ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddAbove {z | ∃ x, PrimalFeasible A e C b x ∧ ∑ j, r j * x j = z} := by
    refine ⟨dualObjective e b v₀ p₀, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact objective_le_dualObjective hx hd₀
  have hle : ∀ x, PrimalFeasible A e C b x → ∑ j, r j * x j ≤ M :=
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  have hge : ∀ v p, DualFeasible A C r v p → M ≤ dualObjective e b v p := by
    intro v p h
    refine csSup_le hne ?_
    rintro z ⟨x, hx, rfl⟩
    exact objective_le_dualObjective hx h
  -- A dual point with objective at most `M`, from Farkas on the primal system.
  obtain ⟨y, hy, hcoef, hrhs⟩ := exists_nonneg_coeffs_of_forall_le (primalSystem A C)
    (primalRhs e b) r M ⟨x₀, (primalSystem_iff x₀).2 hx₀⟩
    fun x hx ↦ hle x ((primalSystem_iff x).1 hx)
  set v : R → ℝ := fun i ↦ y (Sum.inr (Sum.inl i)) - y (Sum.inr (Sum.inr (Sum.inl i)))
  set p : K → ℝ := fun k ↦ y (Sum.inr (Sum.inr (Sum.inr k)))
  have hdual : DualFeasible A C r v p := by
    refine ⟨fun k ↦ hy _, fun j ↦ ?_⟩
    have := hcoef j
    rw [primalSystem_coeffs] at this
    linarith [hy (Sum.inl j)]
  have hobj : dualObjective e b v p ≤ M := by
    rw [primalRhs_coeffs] at hrhs
    exact hrhs
  -- A primal point with objective at least `M`, from Farkas on the dual system.
  obtain ⟨z, hz, hzcoef, hzrhs⟩ := exists_nonneg_coeffs_of_forall_le (dualSystem A C)
    (dualRhs r) (Sum.elim (fun i ↦ -e i) (fun k ↦ -b k)) (-M)
    ⟨Sum.elim v p, (dualSystem_iff _).2 hdual⟩ (fun w hw ↦ by
      have h := hge _ _ ((dualSystem_iff w).1 hw)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib]
      rw [dualObjective] at h
      have h1 : ∑ i, e i * w (Sum.inl i) = ∑ i, w (Sum.inl i) * e i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : ∑ k, b k * w (Sum.inr k) = ∑ k, w (Sum.inr k) * b k :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith)
  set x : J → ℝ := fun j ↦ z (Sum.inr j)
  have hcolA : ∀ i, ∑ j, A i j * x j = e i := by
    intro i
    have := hzcoef (Sum.inl i)
    rw [Fintype.sum_sum_type] at this
    have h0 : ∑ k, z (Sum.inl k) * dualSystem A C (Sum.inl k) (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        change z (Sum.inl k) * negUnit (Sum.inr k : R ⊕ K) (Sum.inl i) = 0
        rw [negUnit_inr_inl, mul_zero]
    have h1 : ∑ j, z (Sum.inr j) * dualSystem A C (Sum.inr j) (Sum.inl i) =
        -∑ j, A i j * x j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change z (Sum.inr j) * -A i j = -(A i j * z (Sum.inr j))
        ring
    rw [h0, h1] at this
    change -e i = 0 + -∑ j, A i j * x j at this
    linarith
  have hcolC : ∀ k, ∑ j, C k j * x j ≤ b k := by
    intro k
    have := hzcoef (Sum.inr k)
    rw [Fintype.sum_sum_type] at this
    have h0 : ∑ k', z (Sum.inl k') * dualSystem A C (Sum.inl k') (Sum.inr k) =
        -z (Sum.inl k) := by
      have : ∀ k', dualSystem A C (Sum.inl k') (Sum.inr k) = negUnit k' k := fun k' ↦
        negUnit_inr_inr (α := R) k' k
      simp only [this]
      exact sum_mul_negUnit (fun k' ↦ z (Sum.inl k')) k
    have h1 : ∑ j, z (Sum.inr j) * dualSystem A C (Sum.inr j) (Sum.inr k) =
        -∑ j, C k j * x j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change z (Sum.inr j) * -C k j = -(C k j * z (Sum.inr j))
        ring
    rw [h0, h1] at this
    change -b k = -z (Sum.inl k) + -∑ j, C k j * x j at this
    linarith [hz (Sum.inl k)]
  have hxfeas : PrimalFeasible A e C b x := ⟨fun j ↦ hz _, hcolA, hcolC⟩
  have hxobj : M ≤ ∑ j, r j * x j := by
    simp only [Fintype.sum_sum_type, dualRhs, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at hzrhs
    have h1 : ∑ j, z (Sum.inr j) * r j = ∑ j, r j * x j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  refine ⟨x, v, p, hxfeas, hdual, ?_⟩
  linarith [hle x hxfeas, hge v p hdual]

/-- **Exactness of the feasibility hypothesis.** The primal program is infeasible exactly when
the dual has an improving ray: a direction `(v, p)` with `p ≥ 0`, `vᵀ A + pᵀ C ≥ 0` and
negative dual objective. -/
theorem not_primalFeasible_iff_exists_ray :
    (¬ ∃ x, PrimalFeasible A e C b x) ↔
      ∃ v p, DualFeasible A C 0 v p ∧ dualObjective e b v p < 0 := by
  constructor
  · intro h
    obtain ⟨y, hy, hcoef, hrhs⟩ := exists_infeasibility_certificate (primalSystem A C)
      (primalRhs e b) fun ⟨x, hx⟩ ↦ h ⟨x, (primalSystem_iff x).1 hx⟩
    refine ⟨fun i ↦ y (Sum.inr (Sum.inl i)) - y (Sum.inr (Sum.inr (Sum.inl i))),
      fun k ↦ y (Sum.inr (Sum.inr (Sum.inr k))), ⟨fun k ↦ hy _, fun j ↦ ?_⟩, ?_⟩
    · have := hcoef j
      rw [primalSystem_coeffs] at this
      have hj := hy (Sum.inl j)
      simp only [Pi.zero_apply]
      linarith
    · rw [primalRhs_coeffs] at hrhs
      exact hrhs
  · rintro ⟨v, p, hd, hneg⟩ ⟨x, hx⟩
    have := objective_le_dualObjective hx hd
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
    linarith

omit [Fintype J] in
/-- Moving along an improving ray preserves dual feasibility. -/
theorem dualFeasible_add_ray {v p v' p'} (hd : DualFeasible A C r v p)
    (hray : DualFeasible A C 0 v' p') {τ : ℝ} (hτ : 0 ≤ τ) :
    DualFeasible A C r (fun i ↦ v i + τ * v' i) (fun k ↦ p k + τ * p' k) := by
  refine ⟨fun k ↦ add_nonneg (hd.1 k) (mul_nonneg hτ (hray.1 k)), fun j ↦ ?_⟩
  have h1 : ∑ i, (v i + τ * v' i) * A i j + ∑ k, (p k + τ * p' k) * C k j =
      (∑ i, v i * A i j + ∑ k, p k * C k j) + τ * (∑ i, v' i * A i j + ∑ k, p' k * C k j) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [h1]
  have h2 := hray.2 j
  simp only [Pi.zero_apply] at h2
  have h3 := mul_nonneg hτ h2
  linarith [hd.2 j]

/-- The dual objective is affine along a ray. -/
theorem dualObjective_add_ray (v v' : R → ℝ) (p p' : K → ℝ) (τ : ℝ) :
    dualObjective e b (fun i ↦ v i + τ * v' i) (fun k ↦ p k + τ * p' k) =
      dualObjective e b v p + τ * dualObjective e b v' p' := by
  simp only [dualObjective, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  ring

end Duality

end MathEconLib.LinearProgramming
