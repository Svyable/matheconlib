/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Decision.LimitedMessages
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-bit law for a binary state

With a binary state and payoffs in `[0, 1]`, one bit about a signal is worth
almost as much as the signal itself, however many signals and actions there are.
Write `B` for the gain from the best one-bit summary, `D` for the gain from the
signal, and `A` for the *belief spread*, half the expected distance between
posterior and prior.

* `experimentValue_sub_le_oneBit`: `D ≤ 2 * B * (1 + log⁺ (A / B))`.
* `experimentValue_sub_le_oneBit_of_quarter`: `D ≤ 2 * B * (1 + log⁺ (1 / (4 * B)))`,
  with no reference to the belief spread.
* `experimentValue_sub_le_two_mul_beliefSpread`: `D ≤ 2 * A`.

`MathEconLib.Decision.OneBitLawSharp` shows that `2 * (1 + log r)` is the exact
constant when `A ≤ r * B`.  With three states no such law holds
(`exists_three_states_attaining_share`).

In the posterior, the payoff of each action is a line.  One bit can add any one
line to the uninformed choice, so every line collects at most `B`.  The lines
that favour one state are ordered by slope and added one at a time; a line whose
slope is only slightly larger than the previous one can add only slightly more
(`sum_le_envelopeCap`), and the increments sum to a logarithm.

## Relation to the literature

A loss that is logarithmic in the information is known up to constants for
`f`-divergences and binary hypothesis testing, by reverse Markov inequalities
(Pensia, Jog and Loh).  The statement here is for an arbitrary decision problem,
in terms of its own values, with the exact constant.

## References

* David Blackwell (1951), "Comparison of Experiments", *Proceedings of the
  Second Berkeley Symposium on Mathematical Statistics and Probability*,
  93--102.
* Ankit Pensia, Varun Jog and Po-Ling Loh (2022), "Communication-constrained
  hypothesis testing: Optimality, robustness, and reverse data processing
  inequalities", <https://arxiv.org/abs/2206.02765>.
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

/-! ### The envelope of a family of lines -/

/-- The most that an envelope of lines can collect when each line collects at most `B` and
the steepest one could collect `y`: `y` itself up to `B`, then `B * (1 + log (y / B))`. -/
noncomputable def envelopeCap (B y : ℝ) : ℝ :=
  if y ≤ B then y else B * (1 + Real.log (y / B))

theorem le_envelopeCap_of_le {B y D : ℝ} (hB : 0 < B) (hy : D ≤ y) (hD : D ≤ B) :
    D ≤ envelopeCap B y := by
  unfold envelopeCap
  split_ifs with h
  · exact hy
  · have : 0 ≤ Real.log (y / B) := Real.log_nonneg ((one_le_div hB).2 (not_le.1 h).le)
    nlinarith

theorem envelopeCap_le_self {B y : ℝ} (hB : 0 < B) : envelopeCap B y ≤ y := by
  unfold envelopeCap
  split_ifs with h
  · exact le_rfl
  · have hy : 0 < y / B := div_pos (hB.trans (not_le.1 h)) hB
    have h1 := Real.log_le_sub_one_of_pos hy
    calc B * (1 + Real.log (y / B)) ≤ B * (y / B) := by gcongr; linarith
      _ = y := mul_div_cancel₀ _ hB.ne'

theorem envelopeCap_mono {B y z : ℝ} (hB : 0 < B) (hyz : y ≤ z) :
    envelopeCap B y ≤ envelopeCap B z := by
  by_cases hy : y ≤ B
  · rw [envelopeCap, ite_eq_left hy]
    exact le_envelopeCap_of_le hB hyz hy
  · have hy' := not_le.1 hy
    rw [envelopeCap, ite_eq_right hy, envelopeCap, ite_eq_right (not_le.2 (hy'.trans_le hyz))]
    have : 0 < y / B := div_pos (hB.trans hy') hB
    gcongr

/-- Adding a line of slope `z / C` to an envelope of slope at most `y / C`, at the price of
the fraction `1 - y / z` of its own collection. -/
theorem envelopeCap_step {B y z : ℝ} (hB : 0 < B) (hz : B < z) :
    envelopeCap B y + (1 - y / z) * B ≤ envelopeCap B z := by
  have hz0 : 0 < z := hB.trans hz
  rw [envelopeCap, envelopeCap, ite_eq_right (not_le.2 hz)]
  split_ifs with h
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hz0 hB)
    rw [inv_div] at h1
    have h2 : y * (1 - B / z) ≤ B * (1 - B / z) := by
      have : 0 ≤ 1 - B / z := sub_nonneg.2 ((div_le_one hz0).2 hz.le)
      gcongr
    have h3 : B * (1 - B / z) ≤ B * Real.log (z / B) := by gcongr
    have h4 : y / z * B = y * (B / z) := by ring
    linarith
  · have hy0 : 0 < y := hB.trans (not_le.1 h)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hz0 hy0)
    rw [inv_div] at h1
    have h2 : Real.log (z / B) = Real.log (z / y) + Real.log (y / B) := by
      rw [← Real.log_mul (div_pos hz0 hy0).ne' (div_pos hy0 hB).ne']
      congr 1
      field_simp
    rw [h2]
    nlinarith

/-- The tangent bound for `envelopeCap` at `A`. -/
theorem envelopeCap_le_tangent {A B y : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    envelopeCap B y ≤ B * Real.log (A / B) + B * (y / A) := by
  have hA : 0 < A := hB.trans_le hBA
  unfold envelopeCap
  split_ifs with h
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hA hB)
    rw [inv_div] at h1
    have h2 : y * (1 - B / A) ≤ B * (1 - B / A) := by
      have : 0 ≤ 1 - B / A := sub_nonneg.2 ((div_le_one hA).2 hBA)
      gcongr
    have h3 : B * (1 - B / A) ≤ B * Real.log (A / B) := by gcongr
    have h4 : B * (y / A) = y * (B / A) := by ring
    linarith
  · have hy : 0 < y := hB.trans (not_le.1 h)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hA)
    have h2 : Real.log (y / B) = Real.log (y / A) + Real.log (A / B) := by
      rw [← Real.log_mul (div_pos hy hA).ne' (div_pos hA hB).ne']
      congr 1
      field_simp
    rw [h2]
    nlinarith

/-- **An envelope of lines collects only logarithmically more than its best line.** At points
`x` with weights `q x ≥ 0` and `z x ≥ 0`, line `i` pays `q x * α i + z x * β i`, where
`α i ≤ 0 ≤ β i ≤ N`. If the positive part of every line collects at most `B`, any function
below the envelope of the lines and zero collects at most `envelopeCap B (N * ∑ z)`. -/
theorem sum_le_envelopeCap {X ι : Type*} (s : Finset X) (q z : X → ℝ) (α β : ι → ℝ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hz : ∀ x ∈ s, 0 ≤ z x) {B : ℝ} (hB : 0 < B) :
    ∀ (S : Finset ι) (N : ℝ) (v : X → ℝ), 0 ≤ N →
      (∀ i ∈ S, α i ≤ 0 ∧ 0 ≤ β i ∧ β i ≤ N) →
      (∀ i ∈ S, ∑ x ∈ s, max (q x * α i + z x * β i) 0 ≤ B) →
      (∀ x ∈ s, v x ≤ 0 ∨ ∃ i ∈ S, v x ≤ q x * α i + z x * β i) →
      ∑ x ∈ s, v x ≤ envelopeCap B (N * ∑ x ∈ s, z x) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro N v hN hS hcol hv
  have hC : 0 ≤ ∑ x ∈ s, z x := Finset.sum_nonneg hz
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∑ x ∈ s, v x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ (hv x hx).resolve_right (by simp)
    exact le_envelopeCap_of_le hB (h0.trans (by positivity)) (h0.trans hB.le)
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image β hne
  obtain ⟨hαi, hβi, hβN⟩ := hS i hi
  refine le_trans ?_ (envelopeCap_mono hB (mul_le_mul_of_nonneg_right hβN hC))
  -- the envelope never exceeds the steepest line through the origin
  have hlin : ∑ x ∈ s, v x ≤ β i * ∑ x ∈ s, z x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases hv x hx with h | ⟨j, hj, h⟩
    · exact h.trans (mul_nonneg hβi (hz x hx))
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (hq x hx) (hS j hj).1
      have h2 := mul_le_mul_of_nonneg_left (hmax j hj) (hz x hx)
      linarith
  by_cases hy : β i * ∑ x ∈ s, z x ≤ B
  · rw [envelopeCap, ite_eq_left hy]
    exact hlin
  have hy := not_le.1 hy
  have hβ0 : 0 < β i := by
    rcases hβi.eq_or_lt with h | h
    · rw [← h, zero_mul] at hy
      exact absurd hy (not_lt.2 hB.le)
    · exact h
  rcases (S.erase i).eq_empty_or_nonempty with he | hne'
  · refine le_envelopeCap_of_le hB hlin ((Finset.sum_le_sum fun x hx ↦ ?_).trans (hcol i hi))
    rcases hv x hx with h | ⟨j, hj, h⟩
    · exact h.trans (le_max_right _ _)
    · have : j = i := by
        by_contra hji
        exact Finset.notMem_empty j (he ▸ Finset.mem_erase.2 ⟨hji, hj⟩)
      exact (this ▸ h).trans (le_max_left _ _)
  obtain ⟨j, hj, hmax'⟩ := (S.erase i).exists_max_image β hne'
  have hjS := Finset.mem_of_mem_erase hj
  obtain ⟨hαj, hβj, -⟩ := hS j hjS
  have hβji := hmax j hjS
  have ht0 : 0 ≤ β j / β i := div_nonneg hβj hβi
  have ht1 : β j / β i ≤ 1 := (div_le_one hβ0).2 hβji
  have htβ : β j / β i * β i = β j := div_mul_cancel₀ _ hβ0.ne'
  by_cases hcase : β j / β i * α i ≤ α j
  · -- split off the steepest line
    have hrec := ih (S.erase i) (Finset.erase_ssubset hi) (β j)
      (fun x ↦ v x - (1 - β j / β i) * max (q x * α i + z x * β i) 0) hβj
      (fun l hl ↦ ⟨(hS l (Finset.mem_of_mem_erase hl)).1,
        (hS l (Finset.mem_of_mem_erase hl)).2.1, hmax' l hl⟩)
      (fun l hl ↦ hcol l (Finset.mem_of_mem_erase hl)) (fun x hx ↦ ?_)
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hrec
      have h1 := mul_le_mul_of_nonneg_left (hcol i hi) (sub_nonneg.2 ht1)
      have hC0 : 0 < ∑ x ∈ s, z x := by
        by_contra h
        have : ∑ x ∈ s, z x = 0 := le_antisymm (not_lt.1 h) hC
        rw [this, mul_zero] at hy
        exact absurd hy (not_lt.2 hB.le)
      have h2 := envelopeCap_step (y := β j * ∑ x ∈ s, z x) hB hy
      rw [mul_div_mul_right _ _ hC0.ne'] at h2
      linarith
    · have hp : 0 ≤ (1 - β j / β i) * max (q x * α i + z x * β i) 0 :=
        mul_nonneg (sub_nonneg.2 ht1) (le_max_right _ _)
      rcases hv x hx with h | ⟨l, hl, h⟩
      · left; linarith
      by_cases hli : l = i
      · subst hli
        rcases le_total (q x * α l + z x * β l) 0 with h0 | h0
        · left; linarith
        · right
          refine ⟨j, hj, ?_⟩
          rw [max_eq_left h0]
          have h3 := mul_le_mul_of_nonneg_left hcase (hq x hx)
          have h4 : z x * (β j / β l * β l) = z x * β j := by rw [htβ]
          linarith
      · right
        exact ⟨l, Finset.mem_erase.2 ⟨hli, hl⟩, by linarith⟩
  · -- the second steepest line is never needed
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hiS : i ∈ S.erase j := Finset.mem_erase.2 ⟨hji.symm, hi⟩
    refine ih (S.erase j) (Finset.erase_ssubset hjS) (β i) v hβi
      (fun l hl ↦ ⟨(hS l (Finset.mem_of_mem_erase hl)).1,
        (hS l (Finset.mem_of_mem_erase hl)).2.1, hmax l (Finset.mem_of_mem_erase hl)⟩)
      (fun l hl ↦ hcol l (Finset.mem_of_mem_erase hl)) fun x hx ↦ ?_
    rcases hv x hx with h | ⟨l, hl, h⟩
    · exact Or.inl h
    by_cases hlj : l = j
    · subst hlj
      have h3 := mul_le_mul_of_nonneg_left (not_le.1 hcase).le (hq x hx)
      have h4 : z x * (β l / β i * β i) = z x * β l := by rw [htβ]
      have h5 : v x ≤ β l / β i * (q x * α i + z x * β i) := by linarith
      rcases le_total (q x * α i + z x * β i) 0 with h0 | h0
      · exact Or.inl (h5.trans (mul_nonpos_of_nonneg_of_nonpos ht0 h0))
      · exact Or.inr ⟨i, hiS, h5.trans (mul_le_of_le_one_left h0 ht1)⟩
    · exact Or.inr ⟨l, Finset.mem_erase.2 ⟨hlj, hl⟩, h⟩

/-! ### Two states -/

/-- How far the signals move beliefs about a binary state: the prior variance `p₁ * p₀` times
the total variation distance between the two signal laws. It is half the expected distance
between posterior and prior. -/
noncomputable def beliefSpread {X : Type*} [Fintype X] (p : Bool → ℝ)
    (E : FiniteExperiment Bool X) : ℝ :=
  p true * p false * ((∑ x, |E.kernel true x - E.kernel false x|) / 2)

section Binary

variable {X A : Type*} [Fintype X] [Fintype A] [Nonempty A] (p : Bool → ℝ)
  (E : FiniteExperiment Bool X) (u : Bool → A → ℝ)

/-- Adding one action to the uninformed choice gives a lower bound for the value of one bit. -/
theorem sum_max_le_messageValue_two_sub {a₀ : A}
    (h₀ : priorValue p u = ∑ θ, p θ * u θ a₀) (a : A) :
    ∑ x, max (signalPayoff p E u x a - signalPayoff p E u x a₀) 0 ≤
      messageValue p E u 2 - priorValue p u := by
  classical
  have h := sum_sup'_le_messageValue p E u (k := 2) {a₀, a} (Finset.insert_nonempty _ _)
    (Finset.card_le_two)
  rw [h₀, ← sum_signalPayoff p E u a₀]
  refine le_trans ?_ (sub_le_sub_right h _)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ max_le ?_ ?_
  · exact sub_le_sub_right (Finset.le_sup' _ (by simp)) _
  · exact sub_nonneg.2 (Finset.le_sup' (signalPayoff p E u x) (by simp))

variable {p u}

/-- The two one-sided envelope bounds, for beliefs above and below the prior. -/
theorem exists_gain_le_envelopeCap_add (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hu : ∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hB : 0 < B)
    (hBit : messageValue p E u 2 - priorValue p u ≤ B) :
    ∃ N ∈ Set.Icc (0 : ℝ) 2, experimentValue p E u - priorValue p u ≤
      envelopeCap B (N * beliefSpread p E) + envelopeCap B ((2 - N) * beliefSpread p E) := by
  classical
  obtain ⟨a₀, _, h₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    Finset.univ_nonempty (fun a ↦ ∑ θ, p θ * u θ a)
  have h₀ : priorValue p u = ∑ θ, p θ * u θ a₀ := h₀
  have hopt (a : A) : ∑ θ, p θ * u θ a ≤ ∑ θ, p θ * u θ a₀ :=
    h₀ ▸ Finset.le_sup' (fun a ↦ ∑ θ, p θ * u θ a) (Finset.mem_univ a)
  have hbest (x : X) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p E u x)
  choose b _ hb using hbest
  simp only [Fintype.sum_bool] at hp1 hopt
  let q : X → ℝ := fun x ↦ p true * E.kernel true x + p false * E.kernel false x
  let z : X → ℝ := fun x ↦ p true * p false * (E.kernel true x - E.kernel false x)
  let α : A → ℝ := fun a ↦
    p true * (u true a - u true a₀) + p false * (u false a - u false a₀)
  let β : A → ℝ := fun a ↦ (u true a - u true a₀) - (u false a - u false a₀)
  have hgain (x : X) (a : A) :
      signalPayoff p E u x a - signalPayoff p E u x a₀ = q x * α a + z x * β a := by
    simp only [signalPayoff, Fintype.sum_bool, q, z, α, β]
    linear_combination (-(p true * E.kernel true x * (u true a - u true a₀)) -
      p false * E.kernel false x * (u false a - u false a₀)) * hp1
  have hq (x : X) : 0 ≤ q x := add_nonneg (mul_nonneg (hp _) (E.kernel_nonneg _ _))
    (mul_nonneg (hp _) (E.kernel_nonneg _ _))
  have hα (a : A) : α a ≤ 0 := by
    have := hopt a
    simp only [α]
    linarith
  have hcol (s : Finset X) (a : A) : ∑ x ∈ s, max (q x * α a + z x * β a) 0 ≤ B := by
    refine le_trans ?_ hBit
    refine le_trans ?_ (sum_max_le_messageValue_two_sub p E u h₀ a)
    simp only [hgain]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun _ _ _ ↦ le_max_right _ _
  -- the mass moved up equals the mass moved down
  have hzsum : ∑ x, z x = 0 := by
    simp only [z]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, E.kernel_sum_one, E.kernel_sum_one]
    ring
  have hzabs : ∑ x, |z x| = 2 * beliefSpread p E := by
    simp only [z, beliefSpread, abs_mul, abs_of_nonneg (hp true), abs_of_nonneg (hp false)]
    rw [← Finset.mul_sum]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ z x) z
  have hsplit' := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ z x)
    (fun x ↦ |z x|)
  have habs1 : ∑ x with 0 ≤ z x, |z x| = ∑ x with 0 ≤ z x, z x :=
    Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.1 hx).2
  have habs2 : ∑ x with ¬ 0 ≤ z x, |z x| = ∑ x with ¬ 0 ≤ z x, -z x :=
    Finset.sum_congr rfl fun x hx ↦ abs_of_neg (not_le.1 (Finset.mem_filter.1 hx).2)
  have hneg : ∑ x with ¬ 0 ≤ z x, -z x = -∑ x with ¬ 0 ≤ z x, z x := Finset.sum_neg_distrib _
  have hup : ∑ x with 0 ≤ z x, z x = beliefSpread p E := by linarith
  have hdown : ∑ x with ¬ 0 ≤ z x, -z x = beliefSpread p E := by linarith
  have hu' (θ : Bool) (a : A) := Set.mem_Icc.1 (hu θ a)
  refine ⟨1 - (u true a₀ - u false a₀), ⟨?_, ?_⟩, ?_⟩
  · linarith [(hu' true a₀).2, (hu' false a₀).1]
  · linarith [(hu' true a₀).1, (hu' false a₀).2]
  have hfull : experimentValue p E u - priorValue p u =
      ∑ x with 0 ≤ z x, (q x * α (b x) + z x * β (b x)) +
        ∑ x with ¬ 0 ≤ z x, (q x * α (b x) + z x * β (b x)) := by
    rw [Finset.sum_filter_add_sum_filter_not, h₀, ← sum_signalPayoff p E u a₀]
    simp only [← hgain]
    rw [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ hb x
  rw [hfull]
  refine add_le_add ?_ ?_
  · rw [← hup]
    refine sum_le_envelopeCap _ q z α β (fun x _ ↦ hq x)
      (fun x hx ↦ (Finset.mem_filter.1 hx).2) hB (Finset.univ.filter fun a ↦ 0 ≤ β a) _ _
      (by linarith [(hu' true a₀).2, (hu' false a₀).1])
      (fun a ha ↦ ⟨hα a, (Finset.mem_filter.1 ha).2, ?_⟩) (fun a _ ↦ hcol _ a) fun x hx ↦ ?_
    · simp only [β]
      linarith [(hu' true a).2, (hu' false a).1]
    · by_cases h : 0 ≤ β (b x)
      · exact Or.inr ⟨b x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, le_rfl⟩
      · left
        have h1 := mul_nonpos_of_nonneg_of_nonpos (hq x) (hα (b x))
        have h2 := mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.1 hx).2 (not_le.1 h).le
        linarith
  · rw [← hdown]
    have e (x : X) (a : A) : q x * α a + z x * β a = q x * α a + -z x * -β a := by ring
    simp only [e] at hcol ⊢
    refine sum_le_envelopeCap _ q (fun x ↦ -z x) α (fun a ↦ -β a) (fun x _ ↦ hq x)
      (fun x hx ↦ by linarith [not_le.1 (Finset.mem_filter.1 hx).2]) hB
      (Finset.univ.filter fun a ↦ β a ≤ 0) _ _
      (by linarith [(hu' true a₀).1, (hu' false a₀).2])
      (fun a ha ↦ ⟨hα a, by linarith [(Finset.mem_filter.1 ha).2], ?_⟩)
      (fun a _ ↦ hcol _ a) fun x hx ↦ ?_
    · simp only [β]
      linarith [(hu' true a).1, (hu' false a).2]
    · by_cases h : β (b x) ≤ 0
      · exact Or.inr ⟨b x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, le_rfl⟩
      · left
        have h1 := mul_nonpos_of_nonneg_of_nonpos (hq x) (hα (b x))
        have h2 := mul_nonpos_of_nonpos_of_nonneg
          (not_le.1 (Finset.mem_filter.1 hx).2).le (not_le.1 h).le
        linarith

theorem beliefSpread_nonneg (hp : ∀ θ, 0 ≤ p θ) : 0 ≤ beliefSpread p E :=
  mul_nonneg (mul_nonneg (hp _) (hp _))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) two_pos.le)

/-- With payoffs in `[0, 1]`, signals about a binary state are worth at most twice the
belief spread. -/
theorem experimentValue_sub_le_two_mul_beliefSpread (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hu : ∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) :
    experimentValue p E u - priorValue p u ≤ 2 * beliefSpread p E := by
  obtain ⟨N, -, h⟩ := exists_gain_le_envelopeCap_add E hp hp1 hu
    (B := max (messageValue p E u 2 - priorValue p u) 1) (by positivity) (le_max_left _ _)
  have hB : 0 < max (messageValue p E u 2 - priorValue p u) 1 := by positivity
  linarith [envelopeCap_le_self (y := N * beliefSpread p E) hB,
    envelopeCap_le_self (y := (2 - N) * beliefSpread p E) hB]

/-- **The one-bit law for two states.** Let a decision maker with payoffs in `[0, 1]` face a
binary state and any finite set of signals. If one bit about the signal is worth `B`, the
signal itself is worth at most `2 * B * (1 + log⁺ (A / B))`, where `A` is the belief spread.
The number of signals and actions does not matter. -/
theorem experimentValue_sub_le_oneBit (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hu : ∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) :
    experimentValue p E u - priorValue p u ≤
      2 * (messageValue p E u 2 - priorValue p u) *
        (1 + Real.posLog (beliefSpread p E / (messageValue p E u 2 - priorValue p u))) := by
  have hB0 : 0 ≤ messageValue p E u 2 - priorValue p u :=
    sub_nonneg.2 (priorValue_le_messageValue p E u two_pos)
  rcases hB0.eq_or_lt with hB | hB
  · -- a worthless bit means a worthless signal
    rw [← hB, mul_zero, zero_mul]
    obtain ⟨a₀, _, h₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
      Finset.univ_nonempty (fun a ↦ ∑ θ, p θ * u θ a)
    have h₀ : priorValue p u = ∑ θ, p θ * u θ a₀ := h₀
    have hle (x : X) (a : A) : signalPayoff p E u x a ≤ signalPayoff p E u x a₀ := by
      have h1 := sum_max_le_messageValue_two_sub p E u h₀ a
      rw [← hB] at h1
      have h2 := Finset.single_le_sum
        (f := fun x ↦ max (signalPayoff p E u x a - signalPayoff p E u x a₀) 0)
        (fun x _ ↦ le_max_right _ _) (Finset.mem_univ x)
      have h3 := le_max_left (signalPayoff p E u x a - signalPayoff p E u x a₀) 0
      linarith
    rw [sub_nonpos, h₀, ← sum_signalPayoff p E u a₀]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sup'_le _ _ fun a _ ↦ hle x a
  · obtain ⟨N, -, h⟩ := exists_gain_le_envelopeCap_add E hp hp1 hu hB le_rfl
    set B := messageValue p E u 2 - priorValue p u
    set A := beliefSpread p E
    refine h.trans ?_
    rcases le_total B A with hBA | hAB
    · have hA : 0 < A := hB.trans_le hBA
      rw [Real.posLog_eq_log (by
        rw [abs_of_pos (div_pos hA hB)]; exact (one_le_div hB).2 hBA)]
      have h1 := envelopeCap_le_tangent (y := N * A) hB hBA
      have h2 := envelopeCap_le_tangent (y := (2 - N) * A) hB hBA
      rw [mul_div_cancel_right₀ _ hA.ne'] at h1 h2
      linarith
    · have h1 := envelopeCap_le_self (y := N * A) hB
      have h2 := envelopeCap_le_self (y := (2 - N) * A) hB
      have h3 : 0 ≤ 2 * B * Real.posLog (A / B) :=
        mul_nonneg (by positivity) Real.posLog_nonneg
      linarith

/-- The belief spread is at most `1 / 4`. -/
theorem beliefSpread_le_quarter (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1) :
    beliefSpread p E ≤ 1 / 4 := by
  have h1 : ∑ x, |E.kernel true x - E.kernel false x| ≤ 2 := by
    calc ∑ x, |E.kernel true x - E.kernel false x|
        ≤ ∑ x, (E.kernel true x + E.kernel false x) := by
          refine Finset.sum_le_sum fun x _ ↦ abs_le.2 ⟨?_, ?_⟩ <;>
            linarith [E.kernel_nonneg true x, E.kernel_nonneg false x]
      _ = 2 := by rw [Finset.sum_add_distrib, E.kernel_sum_one, E.kernel_sum_one]; norm_num
  rw [Fintype.sum_bool] at hp1
  have h2 : p true * p false ≤ 1 / 4 := by nlinarith [sq_nonneg (p true - p false)]
  calc beliefSpread p E ≤ 1 / 4 * (2 / 2) := by
        unfold beliefSpread
        have := mul_nonneg (hp true) (hp false)
        gcongr
    _ = 1 / 4 := by norm_num

/-- **The one-bit law, in terms of the bit alone.** If one bit about a signal is worth `B`, the
signal is worth at most `2 * B * (1 + log⁺ (1 / (4 * B)))`. -/
theorem experimentValue_sub_le_oneBit_of_quarter (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hu : ∀ θ a, u θ a ∈ Set.Icc (0 : ℝ) 1) :
    experimentValue p E u - priorValue p u ≤
      2 * (messageValue p E u 2 - priorValue p u) *
        (1 + Real.posLog (1 / (4 * (messageValue p E u 2 - priorValue p u)))) := by
  have hB : 0 ≤ messageValue p E u 2 - priorValue p u :=
    sub_nonneg.2 (priorValue_le_messageValue p E u two_pos)
  refine (experimentValue_sub_le_oneBit E hp hp1 hu).trans ?_
  have h1 : 0 ≤ beliefSpread p E / (messageValue p E u 2 - priorValue p u) :=
    div_nonneg (beliefSpread_nonneg E hp) hB
  have h2 : beliefSpread p E / (messageValue p E u 2 - priorValue p u) ≤
      1 / (4 * (messageValue p E u 2 - priorValue p u)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (beliefSpread_le_quarter E hp hp1) hB
  have h3 := Real.posLog_le_posLog (by linarith) h2
  gcongr

end Binary

end MathEconLib.Decision
