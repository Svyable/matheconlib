/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
public import MathEconLib.Probability.FinDist.ConditionalCopy

/-!
# Likelihood-capped finite reweighting

A reweighted law q with retention parameter p in (0,1] satisfies p q ≤ d.
Scaling by p identifies its feasible weights exactly with the existing
`partialWeights` constraint. Its minimum expected payoff is consequently
the existing `bottomMass` divided by p. No separate optimizer is needed.

For a bad event of mass α and p=1−δ, the exact minimum bad mass is
(α−δ)₊/(1−δ). This is the finite row mechanism of Balister, Bollobás,
Morris, Sahasrabudhe and Tiba, *Erdős covering systems* (arXiv:2211.01417),
Definition 3.1 and Lemma 3.2 (CC BY 4.0). The row kernel preserves the old
marginal. The quadratic majorant is sharp with the usual coefficient
1/(4δ(1−δ)) for δ≤1/2, and with coefficient 1 for δ≥1/2.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability
namespace FinDist

variable {α : Type*} [Fintype α]

/-- The existing partial-weight feasible set is exactly the scaled set of
likelihood-capped finite laws. -/
theorem scaled_mem_partialWeights_iff (d q : FinDist α) {p : ℝ} (hp : 0 ≤ p) :
    (fun x ↦ p * q x) ∈ d.partialWeights p ↔ ∀ x, p * q x ≤ d x := by
  rw [mem_partialWeights]
  constructor
  · exact fun h ↦ h.2.1
  · intro h
    refine ⟨fun x ↦ mul_nonneg hp (q.nonneg x), h, ?_⟩
    rw [← Finset.mul_sum]
    change p * (∑ x, q.pmf x) = p
    rw [q.sum_one, mul_one]

private theorem scaled_expect_eq_sum (q : FinDist α) (f : α → ℝ) (p : ℝ) :
    p * q.expect f = ∑ x, (p * q x) * f x := by
  rw [expect_eq_sum, Finset.mul_sum]
  simp only [smul_eq_mul, pmf_eq_coe, mul_assoc]

/-- Every capped law pays at least the scaled bottom mass. -/
theorem bottomMass_le_scaled_expect_of_cap (d q : FinDist α) (f : α → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hq : ∀ x, p * q x ≤ d x) :
    d.bottomMass f p ≤ p * q.expect f := by
  rw [scaled_expect_eq_sum]
  exact d.bottomMass_le f ((d.scaled_mem_partialWeights_iff q hp).2 hq)

/-- **Attained exact capped-payoff optimizer.** It is the existing bottom-mass
optimizer normalized by p, for arbitrary signed real payoffs. -/
theorem exists_cap_min_expect (d : FinDist α) (f : α → ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ q : FinDist α, (∀ x, p * q x ≤ d x) ∧
      q.expect f = d.bottomMass f p / p ∧
      ∀ r : FinDist α, (∀ x, p * r x ≤ d x) → q.expect f ≤ r.expect f := by
  obtain ⟨w, hw, hopt⟩ := d.exists_mem_partialWeights_bottomMass_eq f ⟨hp.le, hp1⟩
  obtain ⟨hw0, hwd, hws⟩ := mem_partialWeights.1 hw
  let q : FinDist α := ⟨fun x ↦ w x / p, fun x ↦ div_nonneg (hw0 x) hp.le, by
    change (∑ x, w x / p) = 1
    rw [← Finset.sum_div, hws, div_self hp.ne']⟩
  have heq : q.expect f = d.bottomMass f p / p := by
    rw [expect_eq_sum, hopt, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change w x / p * f x = (w x * f x) / p
    ring
  refine ⟨q, ?_, heq, ?_⟩
  · intro x
    change p * (w x / p) ≤ d x
    calc
      _ = w x := by field_simp
      _ ≤ _ := hwd x
  · intro r hr
    rw [heq, div_le_iff₀ hp, mul_comm]
    exact d.bottomMass_le_scaled_expect_of_cap r f hp.le hr

private theorem expect_eventIndicator (d : FinDist α) (e : Set α)
    [DecidablePred (· ∈ e)] :
    d.expect (fun x ↦ if x ∈ e then (1 : ℝ) else 0) = d.probEvent e := by
  rw [expect_eq_sum, probEvent_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ e <;> simp [hx, smul_eq_mul]

private theorem event_compl_mass (d : FinDist α) (e : Set α)
    [DecidablePred (· ∈ e)] : d.probEvent eᶜ = 1 - d.probEvent e := by
  have h : d.probEvent e + d.probEvent eᶜ = 1 := by
    rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite, ← Finset.sum_add_distrib]
    calc
      _ = ∑ x, d.pmf x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ e <;> simp [hx]
      _ = 1 := d.sum_one
  linarith

private theorem probEvent_eq_of_set_eq (d : FinDist α) {A B : Set α}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (h : A = B) :
    d.probEvent A = d.probEvent B := by
  rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · have hb : x ∈ B := h ▸ hx
    simp [hx,hb]
  · have hb : x ∉ B := fun hh ↦ hx (h.symm ▸ hh)
    simp [hx,hb]

/-- Bottom mass of a binary payoff: first spend the entire available
good-event weight, then pay one per unit of residual mass. -/
theorem bottomMass_indicator_eq (d : FinDist α) (e : Set α)
    [DecidablePred (· ∈ e)] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    d.bottomMass (fun x ↦ if x ∈ e then (1 : ℝ) else 0) p =
      max 0 (p - (1 - d.probEvent e)) := by
  classical
  let f : α → ℝ := fun x ↦ if x ∈ e then 1 else 0
  change d.bottomMass f p = _
  have hlt0 : {x | f x < 0} = (∅ : Set α) := by
    ext x
    by_cases hx : x ∈ e <;> simp [f, hx]
  have hle0 : {x | f x ≤ 0} = eᶜ := by
    ext x
    by_cases hx : x ∈ e <;> simp [f, hx]
  have hlt1 : {x | f x < 1} = eᶜ := by
    ext x
    by_cases hx : x ∈ e <;> simp [f, hx]
  have hle1 : {x | f x ≤ 1} = Set.univ := by
    ext x
    by_cases hx : x ∈ e <;> simp [f, hx]
  have he : d.probEvent (∅ : Set α) = 0 := by
    simp [probEvent_eq_sum_ite]
  have hu : d.probEvent (Set.univ : Set α) = 1 := by
    rw [probEvent_eq_sum_ite]
    simp
  have hc := event_compl_mass d e
  by_cases hsmall : p ≤ 1 - d.probEvent e
  · have hlo : d.probEvent {x | f x < 0} ≤ p := by rw [probEvent_eq_of_set_eq d hlt0, he]; exact hp
    have hup : p ≤ d.probEvent {x | f x ≤ 0} := by rw [probEvent_eq_of_set_eq d hle0, hc]; exact hsmall
    have h := d.bottomMass_cutoff_eq f hlo hup
    have hf : (fun x ↦ max (0 - f x) 0) = (fun _ ↦ 0) := by
      funext x
      by_cases hx : x ∈ e <;> simp [f, hx]
    rw [hf, expect_const] at h
    rw [max_eq_left (sub_nonpos.mpr hsmall)]
    simpa using h
  · have hlo : d.probEvent {x | f x < 1} ≤ p := by
      rw [probEvent_eq_of_set_eq d hlt1, hc]
      exact le_of_lt (lt_of_not_ge hsmall)
    have hup : p ≤ d.probEvent {x | f x ≤ 1} := by rw [probEvent_eq_of_set_eq d hle1, hu]; exact hp1
    have h := d.bottomMass_cutoff_eq f hlo hup
    have hf : (fun x ↦ max (1 - f x) 0) = (fun x ↦ if x ∈ eᶜ then 1 else 0) := by
      funext x
      by_cases hx : x ∈ e <;> simp [f, hx]
    rw [hf, expect_eventIndicator, hc] at h
    rw [max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hsmall)))]
    simpa using h

/-- Exact attained minimum exposure to a bad event under likelihood cap
1/(1−δ). Includes zero and full event masses and δ=0. -/
theorem exists_cap_min_event (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ q : FinDist α, (∀ x, (1 - δ) * q x ≤ d x) ∧
      q.probEvent e = max 0 (d.probEvent e - δ) / (1 - δ) ∧
      ∀ r : FinDist α, (∀ x, (1 - δ) * r x ≤ d x) → q.probEvent e ≤ r.probEvent e := by
  obtain ⟨q, hq, hopt, hmin⟩ := d.exists_cap_min_expect
    (fun x ↦ if x ∈ e then (1 : ℝ) else 0) (sub_pos.mpr hδ1) (by linarith)
  refine ⟨q, hq, ?_, ?_⟩
  · rw [expect_eventIndicator, bottomMass_indicator_eq d e (p := 1 - δ) (by linarith) (by linarith),
      show (1 - δ) - (1 - d.probEvent e) = d.probEvent e - δ by ring] at hopt
    exact hopt
  · intro r hr
    simpa only [expect_eventIndicator] using hmin r hr

/-- Optimal quadratic coefficient for the exact capped residual on α∈[0,1]. -/
noncomputable def cappedEventCoefficient (δ : ℝ) : ℝ :=
  if δ ≤ 1 / 2 then 1 / (4 * δ * (1 - δ)) else 1

theorem capped_residual_le_quadratic {δ α : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max 0 (α - δ) / (1 - δ) ≤ cappedEventCoefficient δ * α ^ 2 := by
  by_cases hδ : δ ≤ 1 / 2
  · rw [cappedEventCoefficient, ite_eq_left hδ]
    have h : max 0 (α - δ) ≤ α ^ 2 / (4 * δ) := by
      apply max_le
      · positivity
      · rw [le_div_iff₀ (by positivity : 0 < 4 * δ)]
        nlinarith [sq_nonneg (α - 2 * δ)]
    calc
      _ ≤ (α ^ 2 / (4 * δ)) / (1 - δ) :=
        div_le_div_of_nonneg_right h (sub_nonneg.mpr hδ1.le)
      _ = _ := by
        field_simp [hδ0.ne', sub_ne_zero.mpr hδ1.ne.symm]
        ring
  · rw [cappedEventCoefficient, ite_eq_right hδ, one_mul, div_le_iff₀ (sub_pos.mpr hδ1)]
    apply max_le
    · positivity
    · have hb : 0 ≤ δ - (1 - δ) * α := by
        have hl := mul_le_mul_of_nonneg_left hα1 (sub_nonneg.mpr hδ1.le)
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hα1) hb]

/-- Sharpness of both coefficient regimes: α=2δ when δ≤1/2, and α=1 above
that threshold. The attaining mass is positive. -/
theorem capped_residual_quadratic_attains {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      max 0 (α - δ) / (1 - δ) = cappedEventCoefficient δ * α ^ 2 := by
  by_cases hδ : δ ≤ 1 / 2
  · refine ⟨2 * δ, by positivity, by linarith, ?_⟩
    rw [cappedEventCoefficient, ite_eq_left hδ, max_eq_right (by linarith : 0 ≤ 2 * δ - δ)]
    field_simp [hδ0.ne', sub_ne_zero.mpr hδ1.ne.symm]
    ring
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    rw [cappedEventCoefficient, ite_eq_right hδ, max_eq_right (sub_nonneg.mpr hδ1.le),
      div_self (sub_ne_zero.mpr hδ1.ne.symm)]
    norm_num

variable {β : Type*} [Fintype β]

/-- Event mass in a two-stage law is the expected conditional row event mass. -/
theorem probEvent_compProd_rows (μ : FinDist α) (κ : α → FinDist β)
    (E : α → Set β) [∀ a, DecidablePred (· ∈ E a)] :
    (compProd μ κ).probEvent {x | x.2 ∈ E x.1} =
      μ.expect (fun a ↦ (κ a).probEvent (E a)) := by
  rw [probEvent_eq_sum_ite, Fintype.sum_prod_type, expect_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [probEvent_eq_sum_ite]
  change (∑ b, if b ∈ E a then μ a * κ a b else 0) =
    μ a * ∑ b, if b ∈ E a then κ a b else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ E a <;> simp [hb]

/-- Construct capped rows simultaneously while retaining the old marginal.
The bad-event probability is the exact expected row minimum, bounded by
the sharp quadratic coefficient times the original row second moment. -/
theorem exists_capped_fibre_extension [DecidableEq α] (μ : FinDist α)
    (κ : α → FinDist β) (E : α → Set β) [∀ a, DecidablePred (· ∈ E a)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ q : α → FinDist β, (∀ a b, (1 - δ) * q a b ≤ κ a b) ∧
      (compProd μ q).map Prod.fst = μ ∧
      (compProd μ q).probEvent {x | x.2 ∈ E x.1} =
        μ.expect (fun a ↦ max 0 ((κ a).probEvent (E a) - δ) / (1 - δ)) ∧
      (compProd μ q).probEvent {x | x.2 ∈ E x.1} ≤
        cappedEventCoefficient δ * μ.expect (fun a ↦ ((κ a).probEvent (E a)) ^ 2) := by
  classical
  have hrow (a : α) := (κ a).exists_cap_min_event (E a) hδ0.le hδ1
  choose q hcap heq hmin using hrow
  refine ⟨q, hcap, ?_, ?_, ?_⟩
  · have h := μ.compProd_map_base q id
    change (compProd μ q).map Prod.fst = μ.map id at h
    rw [h]
    ext a
    rw [map_apply, Finset.sum_filter]
    simp
  · rw [probEvent_compProd_rows]
    congr 1
    funext a
    exact heq a
  · rw [probEvent_compProd_rows]
    have h : μ.expect (fun a ↦ (q a).probEvent (E a)) ≤
        μ.expect (fun a ↦ cappedEventCoefficient δ * ((κ a).probEvent (E a)) ^ 2) :=
      μ.expect_mono _ _ (fun a ↦ by
        rw [heq a]
        exact capped_residual_le_quadratic hδ0 hδ1
          ((κ a).probEvent_nonneg (E a)) ((κ a).probEvent_le_one (E a)))
    have hs : μ.expect (fun a ↦ cappedEventCoefficient δ * ((κ a).probEvent (E a)) ^ 2) =
        cappedEventCoefficient δ * μ.expect (fun a ↦ ((κ a).probEvent (E a)) ^ 2) := by
      change μ.expect (cappedEventCoefficient δ •
        (fun a ↦ ((κ a).probEvent (E a)) ^ 2)) = _
      exact μ.expect_smul _ _
    rwa [hs] at h

end FinDist
end MathEconLib.Probability
