/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ScoreRegret
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exact Brier dimension cost, both parities

`ScoreRegret.four_mul_tv_sq_le_card_mul_brierRegret` proves the Brier interface
inequality with constant `c = 4 / d` on an alphabet of size `d`, and
`ScoreRegret.halfLaw_brier_sharp` shows equality is attained for even `d = 2m`, whence
no dimension-free constant exists (`ScoreRegret.not_exists_dimension_free_brier_constant`).
That file notes the best odd-`d` constant is strictly better than `4 / d` and does not
compute it. This file computes it, closing the Brier side symmetric to
`PinskerSharp.pinsker_constant_two_sharp` on the log side.

The mechanism is sign-splitting. For `x a = μ a - ν a`, the positive coordinates and the
negative coordinates each carry total mass `TV(μ, ν)` (the signed sum is `0`), so
Cauchy–Schwarz on each side separately gives, with `k` positive coordinates,

`brierRegret μ ν ≥ TV ^ 2 * (1 / k + 1 / (d - k)) = TV ^ 2 * d / (k * (d - k))`.

The worst split maximizes `k * (d - k)`: `m ^ 2` for `d = 2m`, and `m * (m + 1)` for
`d = 2m + 1`. Hence the exact optimal constants are

* even `d = 2m`: `c = 2 / m = 4 / d` (`even_brier_constant_sharp`: no larger constant
  works on `Bool × Fin m`, by the half-uniform pair);
* odd `d = 2m + 1` (`m ≥ 1`): `c = (2m + 1) / (m * (m + 1))`
  (`odd_card_mul_tv_sq_le_brierRegret`, in interface form
  `odd_card_brier_constant_mul_tv_sq_le`), strictly larger than `4 / (2m + 1)`, and best
  possible (`odd_brier_constant_sharp`: no larger constant works on
  `Fin m ⊕ Fin (m + 1)`, by the split-uniform pair `oddHalfLaw`, which attains
  `TV = 1` and `brierRegret = (2m + 1) / (m * (m + 1))` exactly).

So the fixed-alphabet statement "no `c' > 4 / d` works" is true exactly for even `d`;
for odd `d` it is false, with the gap quantified above, and for `d = 1` every constant
works vacuously (`ScoreRegret.tv_eq_zero_of_subsingleton`). The dimension cost itself
is unavoidable either way: `c = Θ(1 / d)` in both parities, against the dimension-free
log-score constant `2`, whose sharpness is `PinskerSharp.pinsker_constant_two_sharp`.

## Labels

Classical: Cauchy–Schwarz and the standard extremal split-uniform laws. No novelty is
claimed (priority audit: this is the textbook equality case of Cauchy–Schwarz under
the zero-sum constraint, formalized); the contribution is the exact odd-parity constant
the stack previously left uncomputed, in interface form the replay bound can consume.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.ScoreRegret

variable {α : Type*} [Fintype α]

/-- Cauchy–Schwarz on a finset, in the form `(∑ a ∈ s, x a) ^ 2 ≤ |s| * ∑ a ∈ s, (x a) ^ 2`. -/
private theorem sum_sq_le_card_mul_sum_sq {β : Type*} (s : Finset β) (x : β → ℝ) :
    (∑ a ∈ s, x a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (x a) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := x) (f := fun _ => (1 : ℝ)) (g := fun a => (x a) ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun a _ => le_of_eq (by rw [one_mul]))
  simpa using h

/-- **Odd alphabet: the improved Brier constant, multiplied form.** On an alphabet of
size `2m + 1` with `m ≥ 1`, `(2m + 1) * TV ^ 2 ≤ m * (m + 1) * brierRegret`, i.e. the
interface constant is `(2m + 1) / (m * (m + 1))`, strictly better than the
parity-blind `4 / (2m + 1)`. Proof: split coordinates by the sign of `μ a - ν a`; each
side carries mass `TV`, Cauchy–Schwarz bounds each side's squared mass below by
`TV ^ 2 / (side size)`, and the worst split of `2m + 1` is `m` against `m + 1`. -/
theorem odd_card_mul_tv_sq_le_brierRegret (m : ℕ) (_hm : 0 < m)
    (hcard : Fintype.card α = 2 * m + 1) (μ ν : FinDist α) :
    ((2 * m + 1 : ℕ) : ℝ) * (tv μ ν) ^ 2
      ≤ ((m * (m + 1) : ℕ) : ℝ) * brierRegret μ ν := by
  classical
  set P : Finset α := Finset.univ.filter (fun a => 0 ≤ μ a - ν a) with hP
  set Q : Finset α := Finset.univ.filter (fun a => ¬ 0 ≤ μ a - ν a) with hQ
  set x : α → ℝ := fun a => μ a - ν a with hx
  have hsumx : (∑ a, x a) = 0 := by
    simp only [hx, Finset.sum_sub_distrib]
    have hμ1 : (∑ a, μ a) = 1 := μ.sum_one
    have hν1 : (∑ a, ν a) = 1 := ν.sum_one
    rw [hμ1, hν1, sub_self]
  have hsplit : (∑ a ∈ P, x a) + (∑ a ∈ Q, x a) = 0 := by
    rw [hP, hQ, Finset.sum_filter_add_sum_filter_not]
    exact hsumx
  have habs : (∑ a, |x a|) = (∑ a ∈ P, x a) - (∑ a ∈ Q, x a) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 ≤ μ a - ν a)
      (fun a => |x a|)]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter] at ha
      exact abs_of_nonneg ha.2
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter] at ha
      exact abs_of_nonpos (le_of_not_ge ha.2)
  have htvP : tv μ ν = ∑ a ∈ P, x a := by
    unfold tv
    have : (∑ a, |μ a - ν a|) = ∑ a, |x a| := rfl
    rw [this, habs]
    linarith [hsplit]
  have htvQ : tv μ ν = -(∑ a ∈ Q, x a) := by
    rw [htvP]
    linarith [hsplit]
  have hbrier : brierRegret μ ν = (∑ a ∈ P, (x a) ^ 2) + (∑ a ∈ Q, (x a) ^ 2) := by
    unfold brierRegret
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 ≤ μ a - ν a)
      (fun a => (μ a - ν a) ^ 2)]
  have hcardPQ : P.card + Q.card = 2 * m + 1 := by
    rw [hP, hQ, Finset.card_filter_add_card_filter_not, Finset.card_univ, hcard]
  have hCS_P : (tv μ ν) ^ 2 ≤ (P.card : ℝ) * ∑ a ∈ P, (x a) ^ 2 := by
    rw [htvP]
    exact sum_sq_le_card_mul_sum_sq P x
  have hCS_Q : (tv μ ν) ^ 2 ≤ (Q.card : ℝ) * ∑ a ∈ Q, (x a) ^ 2 := by
    rw [htvQ, neg_sq]
    exact sum_sq_le_card_mul_sum_sq Q x
  -- The worst split of `2m + 1` is `m` against `m + 1`: `|P| * |Q| ≤ m * (m + 1)`.
  have hprod : P.card * Q.card ≤ m * (m + 1) := by
    have hsumZ : (P.card : ℤ) + (Q.card : ℤ) = 2 * m + 1 := by exact_mod_cast hcardPQ
    have ht : (0 : ℤ) ≤ ((P.card : ℤ) - m) * ((P.card : ℤ) - m - 1) := by
      by_cases hle : (P.card : ℤ) - m ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
      · exact mul_nonneg (by linarith) (by
          have : (1 : ℤ) ≤ (P.card : ℤ) - m := by omega
          linarith)
    have hgoalZ : (P.card : ℤ) * (Q.card : ℤ) ≤ (m : ℤ) * (m + 1) := by
      nlinarith [ht, hsumZ]
    exact_mod_cast hgoalZ
  have hprodR : (P.card : ℝ) * (Q.card : ℝ) ≤ ((m * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hprod
  have hBp : 0 ≤ ∑ a ∈ P, (x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBq : 0 ≤ ∑ a ∈ Q, (x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcardR : (P.card : ℝ) + (Q.card : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardPQ
  -- Multiply each Cauchy–Schwarz bound by the complementary side size and add:
  -- `(2m + 1) * TV ^ 2 ≤ |P| * |Q| * brierRegret ≤ m * (m + 1) * brierRegret`.
  have hmulP : (Q.card : ℝ) * (tv μ ν) ^ 2
      ≤ ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ P, (x a) ^ 2 := by
    calc (Q.card : ℝ) * (tv μ ν) ^ 2
        ≤ (Q.card : ℝ) * ((P.card : ℝ) * ∑ a ∈ P, (x a) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS_P (by positivity)
      _ = ((P.card : ℝ) * (Q.card : ℝ)) * ∑ a ∈ P, (x a) ^ 2 := by ring
      _ ≤ ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ P, (x a) ^ 2 :=
          mul_le_mul_of_nonneg_right hprodR hBp
  have hmulQ : (P.card : ℝ) * (tv μ ν) ^ 2
      ≤ ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ Q, (x a) ^ 2 := by
    calc (P.card : ℝ) * (tv μ ν) ^ 2
        ≤ (P.card : ℝ) * ((Q.card : ℝ) * ∑ a ∈ Q, (x a) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS_Q (by positivity)
      _ = ((P.card : ℝ) * (Q.card : ℝ)) * ∑ a ∈ Q, (x a) ^ 2 := by ring
      _ ≤ ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ Q, (x a) ^ 2 :=
          mul_le_mul_of_nonneg_right hprodR hBq
  rw [hbrier]
  have h := add_le_add hmulP hmulQ
  have hleft : (Q.card : ℝ) * (tv μ ν) ^ 2 + (P.card : ℝ) * (tv μ ν) ^ 2
      = ((2 * m + 1 : ℕ) : ℝ) * (tv μ ν) ^ 2 := by
    rw [← add_mul, add_comm (Q.card : ℝ), hcardR]
  have hright : ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ P, (x a) ^ 2
      + ((m * (m + 1) : ℕ) : ℝ) * ∑ a ∈ Q, (x a) ^ 2
      = ((m * (m + 1) : ℕ) : ℝ)
        * ((∑ a ∈ P, (x a) ^ 2) + ∑ a ∈ Q, (x a) ^ 2) := by ring
  rw [hleft, hright] at h
  exact h

/-- **Odd alphabet: the improved Brier constant, interface form.**
`((2m + 1) / (m * (m + 1))) * TV ^ 2 ≤ brierRegret` on an alphabet of size `2m + 1`. -/
theorem odd_card_brier_constant_mul_tv_sq_le (m : ℕ) (hm : 0 < m)
    (hcard : Fintype.card α = 2 * m + 1) (μ ν : FinDist α) :
    ((2 * m + 1 : ℝ) / (m * (m + 1))) * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m : ℝ) * (m + 1) := by positivity
  have h := odd_card_mul_tv_sq_le_brierRegret m hm hcard μ ν
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have e1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * m + 1 := by push_cast; ring
  have e2 : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * (m + 1) := by push_cast; ring
  rw [e1, e2] at h
  linarith [h]

/-- Odd-alphabet Brier recovery radius: `TV ≤ √((m * (m + 1) / (2m + 1)) * Δ)` from a
Brier regret budget `Δ`, the exact-constant analogue of
`tv_le_sqrt_card_mul_brierRegret_div_four`. -/
theorem tv_le_sqrt_odd_brierRegret (m : ℕ) (hm : 0 < m)
    (hcard : Fintype.card α = 2 * m + 1) (μ ν : FinDist α) :
    tv μ ν ≤ Real.sqrt (brierRegret μ ν / ((2 * m + 1 : ℝ) / (m * (m + 1)))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact tv_le_sqrt_of_regret (by positivity)
    (odd_card_brier_constant_mul_tv_sq_le m hm hcard μ ν)

/-- Split-uniform law on `Fin m ⊕ Fin (m + 1)`: `oddHalfLaw m hm true` is uniform on
the `m` left points, `oddHalfLaw m hm false` is uniform on the `m + 1` right points.
The pair is the odd-parity Brier sharpness example, attaining equality in
`odd_card_mul_tv_sq_le_brierRegret`. -/
noncomputable def oddHalfLaw (m : ℕ) (hm : 0 < m) (b : Bool) :
    FinDist (Fin m ⊕ Fin (m + 1)) :=
  ⟨fun x => match x with
    | Sum.inl _ => if b then 1 / (m : ℝ) else 0
    | Sum.inr _ => if b then 0 else 1 / ((m : ℝ) + 1), by
    constructor
    · intro x
      cases x <;> cases b <;> dsimp only <;> positivity
    · rw [Fintype.sum_sum_type]
      cases b <;>
        simp [Finset.sum_const, Finset.card_univ] <;>
        field_simp⟩

@[simp] theorem oddHalfLaw_inl (m : ℕ) (hm : 0 < m) (b : Bool) (i : Fin m) :
    oddHalfLaw m hm b (Sum.inl i) = if b then 1 / (m : ℝ) else 0 := rfl

@[simp] theorem oddHalfLaw_inr (m : ℕ) (hm : 0 < m) (b : Bool) (i : Fin (m + 1)) :
    oddHalfLaw m hm b (Sum.inr i) = if b then 0 else 1 / ((m : ℝ) + 1) := rfl

theorem oddHalfLaw_tv (m : ℕ) (hm : 0 < m) :
    tv (oddHalfLaw m hm true) (oddHalfLaw m hm false) = 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold tv
  rw [Fintype.sum_sum_type]
  simp only [oddHalfLaw_inl, oddHalfLaw_inr]
  simp [Finset.sum_const, Finset.card_univ, abs_of_pos hmR,
    abs_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
  field_simp
  ring

theorem oddHalfLaw_brierRegret (m : ℕ) (hm : 0 < m) :
    brierRegret (oddHalfLaw m hm true) (oddHalfLaw m hm false)
      = (2 * m + 1 : ℝ) / (m * (m + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold brierRegret
  rw [Fintype.sum_sum_type]
  simp only [oddHalfLaw_inl, oddHalfLaw_inr]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp
  ring

/-- **Falsifier: the odd Brier constant is best possible.** No `c > (2m + 1) / (m * (m + 1))`
satisfies `c * TV ^ 2 ≤ brierRegret` for all laws on `Fin m ⊕ Fin (m + 1)`: the
split-uniform pair has `TV = 1` and regret exactly `(2m + 1) / (m * (m + 1))`.
Together with `odd_card_brier_constant_mul_tv_sq_le` this pins the exact optimal
constant at odd alphabet size `2m + 1`. -/
theorem odd_brier_constant_sharp (m : ℕ) (hm : 0 < m) :
    ¬ ∃ c : ℝ, (2 * m + 1 : ℝ) / (m * (m + 1)) < c ∧
      ∀ μ ν : FinDist (Fin m ⊕ Fin (m + 1)), c * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  rintro ⟨c, hc, h⟩
  have hle := h (oddHalfLaw m hm true) (oddHalfLaw m hm false)
  rw [oddHalfLaw_tv, oddHalfLaw_brierRegret] at hle
  simp at hle
  linarith

/-- **Falsifier: the even Brier constant is best possible.** No `c > 2 / m = 4 / (2m)`
satisfies `c * TV ^ 2 ≤ brierRegret` for all laws on `Bool × Fin m`: the half-uniform
pair of `ScoreRegret.halfLaw` has `TV = 1` and regret exactly `2 / m`. This is the
fixed-alphabet form of `halfLaw_brier_sharp`; by `odd_brier_constant_sharp` the
analogous statement at `4 / d` is false for odd `d`, where the optimal constant is
strictly larger. -/
theorem even_brier_constant_sharp (m : ℕ) (hm : 0 < m) :
    ¬ ∃ c : ℝ, 2 / (m : ℝ) < c ∧
      ∀ μ ν : FinDist (Bool × Fin m), c * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  rintro ⟨c, hc, h⟩
  have hle := h (halfLaw m hm true) (halfLaw m hm false)
  rw [halfLaw_tv, halfLaw_brierRegret] at hle
  simp at hle
  linarith

end MathEconLib.Probability.ScoreRegret
