/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.BilateralBargaining
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complementary binary information with costly communication

Two independent fair binary reports determine a correct binary decision by
their parity. The receiving party knows the second report, and the sender
can transmit a deterministic message depending on the first. The exact
one-way coding condition is separation of the sender's two possible
reports. The ex ante benefit from correct decisions belongs to the receiver;
both parties pay their respective fixed costs if communication is activated.

The native bilateral bargaining model then prices compensation for the sender
under direction-specific lossy transfers. Neither information complementarity
nor positive total surplus alone guarantees voluntary implementation. This
is a finite, truthful, deterministic-report example, not an empirical claim
or an incentive mechanism for private reporting.

The bargaining layer follows Coase (1960), DOI 10.1086/466560.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ComplementaryCommunication

open MathEconLib.Probability
open MathEconLib.Competition.BilateralBargaining

/-- The correct decision is the parity of the two private bits. -/
def answer (w : Fin 2 × Fin 2) : Fin 2 :=
  if w.1 = w.2 then 0 else 1

/-- Expected correct-decision probability under a deterministic one-way code. -/
def accuracy {M : Type*} (enc : Fin 2 → M) (dec : M → Fin 2 → Fin 2) : ℝ :=
  (FinDist.uniform (α := Fin 2 × Fin 2)).expect
    (fun w => if dec (enc w.1) w.2 = answer w then 1 else 0)

theorem accuracy_le_one {M : Type*} (enc : Fin 2 → M) (dec : M → Fin 2 → Fin 2) :
    accuracy enc dec ≤ 1 := by
  calc
    accuracy enc dec ≤ (FinDist.uniform (α := Fin 2 × Fin 2)).expect (fun _ => 1) := by
      unfold accuracy
      exact FinDist.expect_mono _ _ _ fun w => by split <;> norm_num
    _ = 1 := FinDist.expect_const _ _

/-- If the message cannot distinguish the two first-report states, then
the receiver's own report is insufficient under the fair product law. -/
theorem accuracy_constant {M : Type*} (enc : Fin 2 → M) (dec : M → Fin 2 → Fin 2)
    (h : enc 0 = enc 1) : accuracy enc dec = 1 / 2 := by
  rw [accuracy, FinDist.expect_uniform, Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, ← h]
  generalize dec (enc 0) 0 = u
  generalize dec (enc 0) 1 = v
  fin_cases u <;> fin_cases v <;> norm_num [answer]

/-- A separating code has a decoder with exact success probability one. -/
theorem exists_perfect_decoder {M : Type*} (enc : Fin 2 → M) (h : enc 0 ≠ enc 1) :
    ∃ dec : M → Fin 2 → Fin 2, accuracy enc dec = 1 := by
  classical
  let dec : M → Fin 2 → Fin 2 := fun m b =>
    answer (if m = enc 0 then 0 else 1, b)
  refine ⟨dec, ?_⟩
  have hc (w : Fin 2 × Fin 2) : dec (enc w.1) w.2 = answer w := by
    rcases w with ⟨a,b⟩
    fin_cases a
    · simp [dec]
    · simp [dec, Ne.symm h]
  simp only [accuracy, hc, ite_true, FinDist.expect_const]

/-- One-way deterministic exact prediction is possible iff the message distinguishes both states. -/
theorem perfect_decoder_iff {M : Type*} (enc : Fin 2 → M) :
    (∃ dec : M → Fin 2 → Fin 2, accuracy enc dec = 1) ↔ enc 0 ≠ enc 1 := by
  constructor
  · rintro ⟨dec, hd⟩ h
    rw [accuracy_constant enc dec h] at hd
    norm_num at hd
  · exact exists_perfect_decoder enc

/-- Receiver's expected gross monetary gain over a private-report-only decision, net of its
own verification fee, with correct-decision benefit V. -/
def receiverGain {M : Type*} (V cR : ℝ) (enc : Fin 2 → M)
    (dec : M → Fin 2 → Fin 2) : ℝ :=
  V * (accuracy enc dec - 1 / 2) - cR

theorem receiverGain_le {M : Type*} (V cR : ℝ) (hV : 0 ≤ V)
    (enc : Fin 2 → M) (dec : M → Fin 2 → Fin 2) :
    receiverGain V cR enc dec ≤ V / 2 - cR := by
  unfold receiverGain
  nlinarith [mul_nonneg hV (sub_nonneg.mpr (accuracy_le_one enc dec))]

/-- The sender bears a nonnegative activation cost. Receiving a payment is then
the only necessary transfer direction, including the zero-cost boundary. -/
theorem communication_transfer_iff (ηL ηR x cS : ℝ)
    (hL : 0 ≤ ηL) (hR : 0 ≤ ηR) (hcS : 0 ≤ cS) :
    Implementable ηL ηR x (-cS) ↔ 0 ≤ x ∧ cS ≤ ηL * x := by
  rw [implementable_iff hL hR]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨hx, by linarith⟩
    · have hz : cS = 0 := by linarith
      subst cS
      simp only [neg_zero, mul_zero, add_zero] at hx
      exact ⟨hx, mul_nonneg hL hx⟩
  · rintro ⟨hx, hy⟩
    exact Or.inl ⟨hx, by linarith⟩

/-- Sharp ex ante fee threshold for some deterministic one-way message protocol
and voluntary participation, with arbitrary message alphabet containing two symbols. -/
theorem efficient_communication_iff {M : Type*} (m0 m1 : M) (hm : m0 ≠ m1)
    (V cR cS ηL ηR : ℝ) (hV : 0 ≤ V) (hcS : 0 ≤ cS)
    (hL : 0 ≤ ηL) (hR : 0 ≤ ηR) :
    (∃ enc : Fin 2 → M, ∃ dec : M → Fin 2 → Fin 2,
      Implementable ηL ηR (receiverGain V cR enc dec) (-cS)) ↔
        cR ≤ V / 2 ∧ cS ≤ ηL * (V / 2 - cR) := by
  constructor
  · rintro ⟨enc, dec, h⟩
    obtain ⟨hx, hy⟩ := (communication_transfer_iff _ _ _ _ hL hR hcS).mp h
    have hb := receiverGain_le V cR hV enc dec
    exact ⟨by linarith, hy.trans (mul_le_mul_of_nonneg_left hb hL)⟩
  · rintro ⟨hx, hy⟩
    let enc : Fin 2 → M := fun b => if b = 0 then m0 else m1
    have he : enc 0 ≠ enc 1 := by simpa [enc] using hm
    obtain ⟨dec, hd⟩ := exists_perfect_decoder enc he
    refine ⟨enc, dec, (communication_transfer_iff _ _ _ _ hL hR hcS).mpr ?_⟩
    have hgain : receiverGain V cR enc dec = V / 2 - cR := by
      rw [receiverGain, hd]
      ring
    rw [hgain]
    exact ⟨sub_nonneg.mpr hx, hy⟩

/-- The strict bilateral threshold keeps the sender's positive cost explicit. -/
theorem strict_communication_iff {M : Type*} (m0 m1 : M) (hm : m0 ≠ m1)
    (V cR cS ηL ηR : ℝ) (hV : 0 ≤ V) (hcS : 0 ≤ cS)
    (hL : 0 ≤ ηL) :
    (∃ enc : Fin 2 → M, ∃ dec : M → Fin 2 → Fin 2,
      StrictlyImplementable ηL ηR (receiverGain V cR enc dec) (-cS)) ↔
        cR < V / 2 ∧ cS < ηL * (V / 2 - cR) := by
  constructor
  · rintro ⟨enc, dec, h⟩
    rcases h with h | ⟨t, ht, hs, _⟩
    · obtain ⟨hx, hy⟩ := (left_strict_iff hL).mp h
      have hb := receiverGain_le V cR hV enc dec
      exact ⟨by linarith, (show cS < ηL * receiverGain V cR enc dec by linarith).trans_le
        (mul_le_mul_of_nonneg_left hb hL)⟩
    · linarith
  · rintro ⟨hx, hy⟩
    let enc : Fin 2 → M := fun b => if b = 0 then m0 else m1
    have he : enc 0 ≠ enc 1 := by simpa [enc] using hm
    obtain ⟨dec, hd⟩ := exists_perfect_decoder enc he
    refine ⟨enc, dec, Or.inl ((left_strict_iff hL).mpr ?_)⟩
    have hgain : receiverGain V cR enc dec = V / 2 - cR := by
      rw [receiverGain, hd]
      ring
    rw [hgain]
    exact ⟨sub_pos.mpr hx, by linarith⟩

/-- Total gains are positive, but a half-delivery transfer cannot fund this
communication. Three-quarter delivery is exactly sufficient. -/
theorem friction_obstruction :
    (¬ ∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      Implementable (1/2) 1 (receiverGain 4 0 enc dec) (-(3/2))) ∧
    (∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      Implementable (3/4) 1 (receiverGain 4 0 enc dec) (-(3/2))) ∧
    (¬ ∃ enc : Fin 2 → Fin 2, ∃ dec : Fin 2 → Fin 2 → Fin 2,
      StrictlyImplementable (3/4) 1 (receiverGain 4 0 enc dec) (-(3/2))) := by
  rw [efficient_communication_iff (0 : Fin 2) 1 (by decide) 4 0 (3/2) (1/2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    efficient_communication_iff (0 : Fin 2) 1 (by decide) 4 0 (3/2) (3/4) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    strict_communication_iff (0 : Fin 2) 1 (by decide) 4 0 (3/2) (3/4) 1
      (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end MathEconLib.Examples.ComplementaryCommunication
