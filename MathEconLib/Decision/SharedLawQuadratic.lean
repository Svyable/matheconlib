/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact stationary-policy comparison under a common parameter

One live state has reward `r` and retention probability `p`; exit is absorbing with
zero reward. A constant action's discounted value is `r / (1 - β * p)`.
Compare two such policies at the *same* unknown parameter in the unit interval.
With affine rewards and retentions the comparison is quadratic, not affine.

The exact test checks the endpoints and checks the discriminant only when a
strictly convex quadratic has an interior vertex. The fixture shows a sharp fee
threshold and a strictly wrong prediction from the endpoint-only test.
-/

@[expose] public section

namespace MathEconLib.Decision

/-- The endpoint and (when needed) interior tests for a quadratic to be nonnegative. -/
def UnitQuadraticCertificate (a b c : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ a + b + c ∧ (0 < a → 0 < -b → -b < 2 * a → b ^ 2 ≤ 4 * a * c)

/-- The division-free certificate is necessary and sufficient, including vertex ties
and the degenerate linear or concave cases. -/
theorem unitQuadraticCertificate_iff (a b c : ℝ) :
    UnitQuadraticCertificate a b c ↔
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ a * u ^ 2 + b * u + c := by
  constructor
  · rintro ⟨h0, h1, hv⟩ u hu0 hu1
    by_cases ha : 0 < a
    · by_cases hb : 0 ≤ b
      · exact add_nonneg (add_nonneg (mul_nonneg ha.le (sq_nonneg u))
          (mul_nonneg hb hu0)) h0
      · by_cases hc : 2 * a ≤ -b
        · have hu : a * (u + 1) ≤ 2 * a := by
            calc
              a * (u + 1) ≤ a * (1 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith only [hu1]) ha.le
              _ = 2 * a := by ring
          have hprod : 0 ≤ (u - 1) * (a * (u + 1) + b) :=
            mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu1) (by linarith)
          linarith only [h1, hprod, show
            a * u ^ 2 + b * u + c =
              a + b + c + (u - 1) * (a * (u + 1) + b) by ring]
        · have hdisc := hv ha (by linarith) (lt_of_not_ge hc)
          have hmul : 0 ≤ (4 * a) * (a * u ^ 2 + b * u + c) := by
            calc
              0 ≤ (2 * a * u + b) ^ 2 + (4 * a * c - b ^ 2) :=
                add_nonneg (sq_nonneg _) (sub_nonneg.mpr hdisc)
              _ = (4 * a) * (a * u ^ 2 + b * u + c) := by ring
          exact nonneg_of_mul_nonneg_right hmul (by positivity)
    · have huv : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
      have hprod := mul_nonneg (show 0 ≤ -a by linarith) huv
      have hs := add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) h0) (mul_nonneg hu0 h1)
      linarith only [hs, hprod, show
        a * u ^ 2 + b * u + c =
          (1 - u) * c + u * (a + b + c) + (-a) * (u * (1 - u)) by ring]
  · intro h
    refine ⟨by simpa using h 0 (by norm_num) (by norm_num),
      by simpa using h 1 (by norm_num) (by norm_num), ?_⟩
    intro ha hb hab
    let u : ℝ := -b / (2 * a)
    have hd : 0 < 2 * a := by positivity
    have hu0 : 0 ≤ u := div_nonneg hb.le hd.le
    have hu1 : u ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hab.le)
    have he : 2 * a * u = -b := by
      dsimp [u]
      field_simp <;> ring
    have hn := mul_nonneg (show 0 ≤ 4 * a by positivity) (h u hu0 hu1)
    have hid : (4 * a) * (a * u ^ 2 + b * u + c) =
        (2 * a * u + b) ^ 2 + (4 * a * c - b ^ 2) := by ring
    rw [he, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), zero_add] at hid
    rw [hid] at hn
    exact sub_nonneg.mp hn

/-- Stationary discounted value in the live state, with zero value after exit. -/
noncomputable def liveStateValue (β r p : ℝ) : ℝ := r / (1 - β * p)

/-- For affine rewards `rᵢ + sᵢ u` and retentions `pᵢ + tᵢ u`, an exact
three-check characterization of common-parameter stationary dominance.
The positive-denominator conditions do not impose probability semantics;
they are implied by discounting strictly below one and valid probabilities. -/
theorem liveStateDominance_iff (β rA sA pA tA rB sB pB tB : ℝ)
    (hA : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 < 1 - β * (pA + tA * u))
    (hB : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 < 1 - β * (pB + tB * u)) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      liveStateValue β (rB + sB * u) (pB + tB * u) ≤
        liveStateValue β (rA + sA * u) (pA + tA * u)) ↔
    UnitQuadraticCertificate
      (β * (sB * tA - sA * tB))
      (sA * (1 - β * pB) - β * rA * tB - sB * (1 - β * pA) + β * rB * tA)
      (rA * (1 - β * pB) - rB * (1 - β * pA)) := by
  rw [unitQuadraticCertificate_iff]
  constructor
  · intro h u hu0 hu1
    have hv := (div_le_div_iff₀ (hB u hu0 hu1) (hA u hu0 hu1)).mp
      (h u hu0 hu1)
    rw [show
      β * (sB * tA - sA * tB) * u ^ 2 +
          (sA * (1 - β * pB) - β * rA * tB - sB * (1 - β * pA) + β * rB * tA) * u +
          (rA * (1 - β * pB) - rB * (1 - β * pA)) =
        (rA + sA * u) * (1 - β * (pB + tB * u)) -
          (rB + sB * u) * (1 - β * (pA + tA * u)) by ring]
    exact sub_nonneg.mpr hv
  · intro h u hu0 hu1
    apply (div_le_div_iff₀ (hB u hu0 hu1) (hA u hu0 hu1)).mpr
    apply sub_nonneg.mp
    rw [← show
      β * (sB * tA - sA * tB) * u ^ 2 +
          (sA * (1 - β * pB) - β * rA * tB - sB * (1 - β * pA) + β * rB * tA) * u +
          (rA * (1 - β * pB) - rB * (1 - β * pA)) =
        (rA + sA * u) * (1 - β * (pB + tB * u)) -
          (rB + sB * u) * (1 - β * (pA + tA * u)) by ring]
    exact h u hu0 hu1

/-- The inequality holds for every common parameter exactly up to fee `1/16`;
the two actions' retention probabilities are `u` and `0`, respectively. -/
theorem liveStateFee_iff (fee : ℝ) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      liveStateValue (1 / 2) (2 * u) 0 ≤ liveStateValue (1 / 2) (u + 5 / 16 - fee) u) ↔
      fee ≤ 1 / 16 := by
  have hs (u : ℝ) : (u + 5 / 16 - fee) * (1 - (1 / 2 : ℝ) * 0) -
      (2 * u) * (1 - (1 / 2 : ℝ) * u) = (u - 1 / 2) ^ 2 + 1 / 16 - fee := by ring
  constructor
  · intro h
    have hv := (div_le_div_iff₀ (by norm_num : 0 < 1 - (1 / 2 : ℝ) * 0)
      (by norm_num : 0 < 1 - (1 / 2 : ℝ) * (1 / 2))).mp
      (h (1 / 2) (by norm_num) (by norm_num))
    have he := sub_nonneg.mpr hv
    rw [hs] at he
    norm_num at he
    linarith only [he]
  · intro h u _ hu1
    apply (div_le_div_iff₀ (by norm_num : 0 < 1 - (1 / 2 : ℝ) * 0)
      (by linarith : 0 < 1 - (1 / 2 : ℝ) * u)).mpr
    apply sub_nonneg.mp
    rw [hs]
    linarith only [sq_nonneg (u - 1 / 2), h]

/-- Despite affine model inputs, endpoint tests accept fee `1/8`, which
strictly reverses the comparison at the midpoint. -/
theorem liveStateEndpointTestFails :
    liveStateValue (1 / 2) 0 0 < liveStateValue (1 / 2) (5 / 16 - 1 / 8) 0 ∧
    liveStateValue (1 / 2) 2 0 < liveStateValue (1 / 2) (1 + 5 / 16 - 1 / 8) 1 ∧
    liveStateValue (1 / 2) (1 / 2 + 5 / 16 - 1 / 8) (1 / 2) < liveStateValue (1 / 2) 1 0 := by
  norm_num [liveStateValue]

/-- At zero fee the common-model comparison holds everywhere although an
independent comparison of the A value at zero with the B value at one fails. -/
theorem liveStateIndependentComparisonFails :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      liveStateValue (1 / 2) (2 * u) 0 ≤ liveStateValue (1 / 2) (u + 5 / 16) u) ∧
    liveStateValue (1 / 2) (5 / 16) 0 < liveStateValue (1 / 2) 2 0 := by
  constructor
  · simpa using (liveStateFee_iff 0).mpr (by norm_num)
  · norm_num [liveStateValue]

end MathEconLib.Decision
