/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Decision.LimitedMessages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Persuasion with a limited number of messages

In Bayesian persuasion a sender designs the experiment and is paid according to
the posterior it induces.  `senderValue p E v` is the sender's expected payoff.
How much can the sender still get with `k` messages?

* `exists_share_mul_senderValue_le`: if the sender's payoff is nonnegative, some
  way of merging `m` signals into `k` messages keeps at least the fraction
  `(k - 1) / m` of the sender's value.
* `isGreatest_senderShare`: for every prior with full support on `n > k` states
  the exact share is `(k - 1) / n`, among all experiments with `k` signals,
  random ones included.

The sender keeps the `k - 1` best signals and pools the rest.  The bound is
attained by a sender who is paid only when the receiver is certain of the state.

The model is Kamenica and Gentzkow's.  Aybas and Turkel study it with a limited
number of signals and prove a tight bound for giving up one signal, which is the
case `n = k + 1` here.  We are not aware of a published statement of the exact
share for `k < n - 1`.

## References

* Emir Kamenica and Matthew Gentzkow (2011), "Bayesian Persuasion", *American
  Economic Review* 101(6), 2590--2615. <https://doi.org/10.1257/aer.101.6.2590>
* Yunus C. Aybas and Eray Turkel (2019), "Persuasion with Coarse
  Communication", <https://arxiv.org/abs/1910.13547>.
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

variable {Θ X : Type*} [Fintype Θ] [Fintype X]

/-- A sender's value of an experiment: `v` assigns a payoff to the weights `p θ * E.kernel θ x`
that a signal puts on the states. For a payoff `w` of the posterior, `v` is the probability of
the signal times `w` at its posterior. -/
def senderValue (p : Θ → ℝ) (E : FiniteExperiment Θ X) (v : (Θ → ℝ) → ℝ) : ℝ :=
  ∑ x, v fun θ ↦ p θ * E.kernel θ x

omit [Fintype Θ] in
/-- **The share a sender keeps with `k` messages.** If the sender's payoff is never negative,
then some way of merging `m` signals into `k` messages keeps at least the fraction
`(k - 1) / m` of the sender's value. -/
theorem exists_share_mul_senderValue_le (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ)
    (E : FiniteExperiment Θ X) {v : (Θ → ℝ) → ℝ} (hv : ∀ P, (∀ θ, 0 ≤ P θ) → 0 ≤ v P)
    {k : ℕ} (hk : 0 < k) (hkm : k ≤ Fintype.card X) :
    ∃ c : X → Fin k, ((k : ℝ) - 1) / Fintype.card X * senderValue p E v ≤
      senderValue p (E.coarsen c) v := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨T, hT, hle⟩ := exists_card_eq_mul_sum_le
    (fun x ↦ v fun θ ↦ p θ * E.kernel θ x) (show j ≤ Fintype.card X by omega)
  let e : T ≃ Fin j := T.equivFinOfCardEq hT
  let c : X → Fin (j + 1) := fun x ↦ if h : x ∈ T then (e ⟨x, h⟩).castSucc else Fin.last j
  have hc (i : Fin j) (x : X) : c x = i.castSucc ↔ x = e.symm i := by
    by_cases h : x ∈ T
    · simp only [c, dite_eq_left h, Fin.castSucc_inj]
      rw [← e.eq_symm_apply, Subtype.ext_iff]
    · simp only [c, dite_eq_right h]
      refine ⟨fun h' ↦ absurd h' (Fin.castSucc_lt_last i).ne', fun h' ↦ ?_⟩
      exact absurd (h' ▸ (e.symm i).2) h
  refine ⟨c, ?_⟩
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast hk.trans_le hkm
  have hlast : 0 ≤ v fun θ ↦ p θ * (E.coarsen c).kernel θ (Fin.last j) :=
    hv _ fun θ ↦ mul_nonneg (hp θ) ((E.coarsen c).kernel_nonneg θ _)
  have hkeep : ∑ x ∈ T, v (fun θ ↦ p θ * E.kernel θ x) =
      ∑ i : Fin j, v fun θ ↦ p θ * (E.coarsen c).kernel θ i.castSucc := by
    rw [← Finset.sum_coe_sort T, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib : (Finset.univ.filter fun x ↦ c x = i.castSucc) = {(e.symm i : X)} := by
      ext x
      simp [hc]
    simp only [FiniteExperiment.coarsen, hfib, Finset.sum_singleton]
  have hval : ∑ x ∈ T, v (fun θ ↦ p θ * E.kernel θ x) ≤ senderValue p (E.coarsen c) v := by
    rw [senderValue, Fin.sum_univ_castSucc, hkeep]
    exact le_add_of_nonneg_right hlast
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  push_cast
  rw [add_sub_cancel_right]
  calc (j : ℝ) * senderValue p E v ≤ _ := hle
    _ ≤ Fintype.card X * senderValue p (E.coarsen c) v := by gcongr
    _ = _ := mul_comm _ _

open Classical in
/-- The sender is paid only for certainty: weights carried by a single state `θ` pay their
share of `p θ`, all other weights pay nothing. -/
noncomputable def certaintyPay (p : Θ → ℝ) (P : Θ → ℝ) : ℝ :=
  if ∃ θ, ∀ θ', θ' ≠ θ → P θ' = 0 then ∑ θ, P θ / p θ else 0

theorem certaintyPay_nonneg {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ) (P : Θ → ℝ) (hP : ∀ θ, 0 ≤ P θ) :
    0 ≤ certaintyPay p P := by
  unfold certaintyPay
  split_ifs
  · exact Finset.sum_nonneg fun θ _ ↦ div_nonneg (hP θ) (hp θ).le
  · exact le_rfl

theorem certaintyPay_le_one {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ) (E : FiniteExperiment Θ X) (x : X) :
    certaintyPay p (fun θ ↦ p θ * E.kernel θ x) ≤ 1 := by
  classical
  unfold certaintyPay
  split_ifs with h
  · obtain ⟨θ, hθ⟩ := h
    rw [Finset.sum_eq_single θ (fun θ' _ hne ↦ by rw [hθ θ' hne, zero_div]) (by simp),
      mul_div_cancel_left₀ _ (hp θ).ne', ← E.kernel_sum_one θ]
    exact Finset.single_le_sum (fun x _ ↦ E.kernel_nonneg θ x) (Finset.mem_univ x)
  · exact zero_le_one

/-- With fewer messages than states, one message always leaves doubt. -/
theorem senderValue_certaintyPay_le {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ) {k : ℕ}
    (hkn : k < Fintype.card Θ) (F : FiniteExperiment Θ (Fin k)) :
    senderValue p F (certaintyPay p) ≤ (k : ℝ) - 1 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, ¬ ∃ θ, ∀ θ', θ' ≠ θ → p θ' * F.kernel θ' y = 0 := by
    by_contra hall
    push Not at hall
    choose d hd using hall
    obtain ⟨θ, hθ⟩ : ∃ θ, ∀ y, d y ≠ θ := by
      by_contra hsurj
      push Not at hsurj
      have := Fintype.card_le_of_surjective d hsurj
      rw [Fintype.card_fin] at this
      omega
    have hzero : ∑ y, F.kernel θ y = 0 := Finset.sum_eq_zero fun y _ ↦
      (mul_eq_zero.1 (hd y θ (hθ y).symm)).resolve_left (hp θ).ne'
    rw [F.kernel_sum_one] at hzero
    exact one_ne_zero hzero
  have h0 : certaintyPay p (fun θ ↦ p θ * F.kernel θ y) = 0 := by
    rw [certaintyPay, ite_eq_right hy]
  rw [senderValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ y), h0, zero_add]
  calc ∑ x ∈ Finset.univ.erase y, certaintyPay p (fun θ ↦ p θ * F.kernel θ x)
      ≤ ∑ x ∈ Finset.univ.erase y, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ certaintyPay_le_one hp F x
    _ = (k : ℝ) - 1 := by
        have hk : 0 < k := y.pos
        simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt hk)]

theorem senderValue_certaintyPay_full [DecidableEq Θ] {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ) :
    senderValue p (FiniteExperiment.full Θ) (certaintyPay p) = Fintype.card Θ := by
  have h (x : Θ) : certaintyPay p (fun θ ↦ p θ * (FiniteExperiment.full Θ).kernel θ x) = 1 := by
    have hx : ∃ θ, ∀ θ', θ' ≠ θ → p θ' * (FiniteExperiment.full Θ).kernel θ' x = 0 :=
      ⟨x, fun θ' hne ↦ by simp [FiniteExperiment.full, hne.symm]⟩
    rw [certaintyPay, ite_eq_left hx, Finset.sum_eq_single x]
    · simp [FiniteExperiment.full, (hp x).ne']
    · intro θ' _ hne
      simp [FiniteExperiment.full, hne.symm]
    · simp
  simp [senderValue, h]

/-- **The exact share for persuasion with `k` messages** is `(k - 1) / n` for every prior with
full support on `n > k` states: it is the largest constant `c` such that, for every
nonnegative sender payoff and every experiment with `n` signals, some experiment with `k`
signals keeps the fraction `c` of the sender's value. The experiments with `k` signals are
arbitrary, random ones included. -/
theorem isGreatest_senderShare {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ) {k : ℕ}
    (hk : 0 < k) (hkn : k < Fintype.card Θ) :
    IsGreatest {c : ℝ | ∀ (v : (Θ → ℝ) → ℝ), (∀ P, (∀ θ, 0 ≤ P θ) → 0 ≤ v P) →
      ∀ E : FiniteExperiment Θ Θ, ∃ F : FiniteExperiment Θ (Fin k),
        c * senderValue p E v ≤ senderValue p F v}
      (((k : ℝ) - 1) / Fintype.card Θ) := by
  classical
  refine ⟨fun v hv E ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_share_mul_senderValue_le p (fun θ ↦ (hp θ).le) E hv hk hkn.le
    exact ⟨E.coarsen c, hc⟩
  · obtain ⟨F, hF⟩ := hc (certaintyPay p) (certaintyPay_nonneg hp) (FiniteExperiment.full Θ)
    rw [senderValue_certaintyPay_full hp] at hF
    have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hk.trans hkn
    exact (le_div_iff₀ hn).2 (hF.trans (senderValue_certaintyPay_le hp hkn F))

end MathEconLib.Decision
