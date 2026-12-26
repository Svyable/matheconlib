/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Scalar experiments for stationary policy values

For a fixed transition model and any feasible stationary baseline, measure the
improvement in discounted value at a state when changing just its own action.
This scalar equals the one-step advantage against the baseline value times a
positive unit-reward response depending only on the transition rows.

Equality of these scalar experiments on feasible actions characterizes feasible
potential shifts and equality of all policy values relative to the baseline.
This is an identification statement for fixed dynamics, not absolute welfare or
transition identification.

## References

* Martin L. Puterman (1994), *Markov Decision Processes: Discrete Stochastic
  Dynamic Programming*, Chapter 6. <https://doi.org/10.1002/9780470316887>.
* Andrew Y. Ng, Daishi Harada and Stuart Russell (1999), *Policy Invariance
  Under Reward Transformations: Theory and Application to Reward Shaping*,
  ICML 1999. <https://people.eecs.berkeley.edu/~russell/papers/icml99-shaping.pdf>.

Adapted from Svyable/matheconlib #249, on the existing stochastic model and
its finite distribution expectation API, with no new model carrier.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

/-- A fixed-policy update contracts by the same discount as the optimal update. -/
theorem policy_contracts (hβ : β < 1) (π : S → A) :
    ContractingWith β (policyStep M β π) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |score M β v s (π s) - score M β w s (π s)| ≤ _
  have hh := (M.row s (π s)).abs_expect_sub_le_of_forall v w (C := ‖v - w‖)
    (fun i ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i)
  unfold score
  rw [show M.reward s (π s) + (β : ℝ) * (M.row s (π s)).expect v -
      (M.reward s (π s) + (β : ℝ) * (M.row s (π s)).expect w) =
      (β : ℝ) * ((M.row s (π s)).expect v - (M.row s (π s)).expect w) by ring,
    abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left hh β.coe_nonneg

/-- Unique discounted stationary policy value. -/
def policyValue (hβ : β < 1) (π : S → A) : S → ℝ :=
  ContractingWith.fixedPoint (policyStep M β π) (policy_contracts M β hβ π)

theorem policy_fixed (hβ : β < 1) (π : S → A) :
    policyStep M β π (policyValue M β hβ π) = policyValue M β hβ π :=
  (policy_contracts M β hβ π).fixedPoint_isFixedPt

theorem eq_policyValue (hβ : β < 1) (π : S → A) {v : S → ℝ}
    (hv : policyStep M β π v = v) : v = policyValue M β hβ π :=
  (policy_contracts M β hβ π).fixedPoint_unique hv

/-- Override just one action of a stationary policy. -/
def singleStatePolicy (π : S → A) (s : S) (a : A) : S → A := by
  classical
  exact fun t ↦ if t = s then a else π t

omit [Fintype S] in
@[simp] theorem singleStatePolicy_self (π : S → A) (s : S) (a : A) :
    singleStatePolicy π s a s = a := by
  classical
  simp [singleStatePolicy]

omit [Fintype S] in
theorem singleStatePolicy_of_ne (π : S → A) {s t : S} (a : A) (h : t ≠ s) :
    singleStatePolicy π s a t = π t := by
  classical
  simp [singleStatePolicy, h]

theorem singleStatePolicy_mem_menu (π : S → A) (hπ : ∀ t, π t ∈ M.menu t)
    (s : S) (a : A) (ha : a ∈ M.menu s) :
    ∀ t, singleStatePolicy π s a t ∈ M.menu t := by
  intro t
  by_cases h : t = s
  · subst t
    simpa using ha
  · rw [singleStatePolicy_of_ne π a h]
    exact hπ t

/-- The improvement observed at the altered state alone. -/
def singleStateImprovement (hβ : β < 1) (π : S → A) (s : S) (a : A) : ℝ :=
  policyValue M β hβ (singleStatePolicy π s a) s - policyValue M β hβ π s

/-- Discounted response to paying one unit at every visit to the altered state
under the altered policy. It depends on transitions, not original rewards. -/
def singleStateResponse (hβ : β < 1) (π : S → A) (s : S) (a : A) : S → ℝ := by
  classical
  exact policyValue {M with reward := fun t _ ↦ if t = s then 1 else 0} β hβ
    (singleStatePolicy π s a)

theorem singleStateResponse_reward (hβ : β < 1) (π : S → A) (s : S) (a : A)
    (r : S → A → ℝ) :
    singleStateResponse {M with reward := r} β hβ π s a =
      singleStateResponse M β hβ π s a := rfl

/-- Starting at the altered state collects the unit reward immediately. -/
theorem one_le_singleStateResponse (hβ : β < 1) (π : S → A) (s : S) (a : A) :
    1 ≤ singleStateResponse M β hβ π s a s := by
  classical
  let Q : Model S A := {M with reward := fun t _ ↦ if t = s then 1 else 0}
  let σ := singleStatePolicy π s a
  let z := policyValue Q β hβ σ
  have hf (t : S) : Q.reward t (σ t) + (β : ℝ) * (M.row t (σ t)).expect z = z t :=
    congrFun (policy_fixed Q β hβ σ) t
  have hnon (t : S) : 0 ≤ Q.reward t (σ t) := by
    change 0 ≤ if t = s then (1 : ℝ) else 0
    split_ifs <;> norm_num
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ z ⟨s, Finset.mem_univ _⟩
  have hmin : z i ≤ (M.row i (σ i)).expect z := by
    rw [← (M.row i (σ i)).expect_const (z i)]
    apply FinDist.expect_mono
    intro j
    exact hi j (Finset.mem_univ _)
  have hpos : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have hnonz : 0 ≤ z i := by
    have hm := mul_le_mul_of_nonneg_left hmin β.coe_nonneg
    by_contra! hz
    have hbad := mul_neg_of_pos_of_neg hpos hz
    nlinarith only [hf i, hnon i, hm, hbad]
  have hnonall (t : S) : 0 ≤ z t := hnonz.trans (hi t (Finset.mem_univ _))
  have hcont : 0 ≤ (M.row s (σ s)).expect z := by
    rw [← (M.row s (σ s)).expect_const (0 : ℝ)]
    exact (M.row s (σ s)).expect_mono (fun _ ↦ 0) z hnonall
  have h := hf s
  change (if s = s then 1 else 0) + (β : ℝ) * (M.row s (σ s)).expect z = z s at h
  simp at h
  change 1 ≤ z s
  linarith only [h, mul_nonneg β.coe_nonneg hcont]

/-- Exact scalar identification: divide the measured improvement by the unit
response to recover the baseline one-step advantage. -/
theorem singleStateImprovement_eq_mul_response (hβ : β < 1) (π : S → A) (s : S) (a : A) :
    singleStateImprovement M β hβ π s a =
      (score M β (policyValue M β hβ π) s a - policyValue M β hβ π s) *
        singleStateResponse M β hβ π s a s := by
  classical
  let V := policyValue M β hβ π
  let Q : Model S A := {M with reward := fun t _ ↦ if t = s then 1 else 0}
  let σ := singleStatePolicy π s a
  let z := policyValue Q β hβ σ
  let δ := score M β V s a - V s
  have hbase (t : S) : score M β V t (π t) = V t :=
    congrFun (policy_fixed M β hβ π) t
  have hgap (t : S) : score M β V t (σ t) - V t = δ * Q.reward t (σ t) := by
    by_cases ht : t = s
    · subst t
      simp [σ, Q, δ]
    · change score M β V t (singleStatePolicy π s a t) - V t = δ * (if t = s then 1 else 0)
      rw [singleStatePolicy_of_ne π a ht, hbase]
      simp [ht]
  have he : (V + δ • z) = policyValue M β hβ σ := by
    apply eq_policyValue M β hβ σ
    funext t
    have hz : Q.reward t (σ t) + (β : ℝ) * (M.row t (σ t)).expect z = z t :=
      congrFun (policy_fixed Q β hβ σ) t
    change M.reward t (σ t) + (β : ℝ) * (M.row t (σ t)).expect (V + δ • z) = V t + δ * z t
    rw [FinDist.expect_add, FinDist.expect_smul, smul_eq_mul]
    have hg := hgap t
    unfold score at hg
    calc
      _ = V t + δ * (Q.reward t (σ t) + (β : ℝ) * (M.row t (σ t)).expect z) := by
        linear_combination hg
      _ = _ := by rw [hz]
  have ht := congrFun he s
  change V s + δ * z s = policyValue M β hβ σ s at ht
  change policyValue M β hβ σ s - V s = δ * z s
  linarith only [ht]

private theorem policyValue_eq_sub_of_potential (hβ : β < 1) (r : S → A → ℝ)
    (v : S → ℝ) (hr : ∀ s a, a ∈ M.menu s → r s a = score M β v s a - v s)
    (π : S → A) (hπ : ∀ t, π t ∈ M.menu t) :
    policyValue {M with reward := r} β hβ π = policyValue M β hβ π - v := by
  symm
  apply eq_policyValue {M with reward := r} β hβ π
  funext t
  have hf := congrFun (policy_fixed M β hβ π) t
  change M.reward t (π t) + (β : ℝ) * (M.row t (π t)).expect (policyValue M β hβ π) =
    policyValue M β hβ π t at hf
  change r t (π t) + (β : ℝ) * (M.row t (π t)).expect (fun x ↦ policyValue M β hβ π x - v x) =
    policyValue M β hβ π t - v t
  rw [hr t (π t) (hπ t), FinDist.expect_sub]
  unfold score
  linarith only [hf]

/-- One measured scalar per feasible action identifies exactly the feasible
potential-shift class at fixed menus and transitions. -/
theorem singleStateImprovement_eq_iff_potential (hβ : β < 1) (r : S → A → ℝ)
    (π : S → A) (hπ : ∀ t, π t ∈ M.menu t) :
    (∀ s a, a ∈ M.menu s →
      singleStateImprovement {M with reward := r} β hβ π s a =
        singleStateImprovement M β hβ π s a) ↔
      ∃ v : S → ℝ, ∀ s a, a ∈ M.menu s → r s a = score M β v s a - v s := by
  let R : Model S A := {M with reward := r}
  constructor
  · intro h
    let V := policyValue M β hβ π
    let W := policyValue R β hβ π
    refine ⟨V - W, ?_⟩
    intro s a ha
    have he := h s a ha
    change singleStateImprovement R β hβ π s a = _ at he
    rw [singleStateImprovement_eq_mul_response, singleStateImprovement_eq_mul_response,
      singleStateResponse_reward] at he
    have hc := mul_right_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (one_le_singleStateResponse M β hβ π s a))) he
    change r s a + (β : ℝ) * (M.row s a).expect W - W s =
      M.reward s a + (β : ℝ) * (M.row s a).expect V - V s at hc
    change r s a = M.reward s a + (β : ℝ) * (M.row s a).expect (fun x ↦ V x - W x) - (V s - W s)
    rw [FinDist.expect_sub]
    linarith only [hc]
  · rintro ⟨v, hv⟩ s a ha
    have hσ := singleStatePolicy_mem_menu M π hπ s a ha
    unfold singleStateImprovement
    rw [policyValue_eq_sub_of_potential M β hβ r v hv π hπ,
      policyValue_eq_sub_of_potential M β hβ r v hv (singleStatePolicy π s a) hσ]
    simp only [Pi.sub_apply]
    ring

/-- The local experiments identify all feasible stationary policy values relative
to the chosen baseline, not just the measured one-state interventions. -/
theorem singleStateImprovement_eq_iff_relativePolicyValue (hβ : β < 1)
    (r : S → A → ℝ) (π : S → A) (hπ : ∀ t, π t ∈ M.menu t) :
    (∀ s a, a ∈ M.menu s →
      singleStateImprovement {M with reward := r} β hβ π s a =
        singleStateImprovement M β hβ π s a) ↔
    (∀ σ, (∀ t, σ t ∈ M.menu t) → ∀ s,
      policyValue {M with reward := r} β hβ σ s - policyValue {M with reward := r} β hβ π s =
        policyValue M β hβ σ s - policyValue M β hβ π s) := by
  constructor
  · intro h σ hσ s
    obtain ⟨v, hv⟩ := (singleStateImprovement_eq_iff_potential M β hβ r π hπ).mp h
    rw [policyValue_eq_sub_of_potential M β hβ r v hv π hπ,
      policyValue_eq_sub_of_potential M β hβ r v hv σ hσ]
    simp only [Pi.sub_apply]
    ring
  · intro h s a ha
    exact h (singleStatePolicy π s a) (singleStatePolicy_mem_menu M π hπ s a ha) s

end MathEconLib.DynamicProgramming.StochasticBellman
