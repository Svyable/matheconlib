/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.AssetMarket.ClaimPricing
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contingent claim prices with fixed binary state-price marginals

The four states are ordered (0,0), (0,1), (1,0), (1,1). A unit bond and
the two marginal Arrow securities are traded. Their prices determine
both state-price marginals, but not the dependence structure. Normalized
nonnegative state-price vectors are transport couplings; strictly positive
vectors price claims without arbitrage in the native one-period market.

A general four-state payoff is affine in the free joint mass. Its mixed
difference controls the direction of worst-case valuation. Independence
is one interior coupling, not a restriction imposed by market prices.
This is a binary specialization of elementary finite transport and
the existing native claim-pricing theorem, not a continuous pricing model.
-/

@[expose] public noncomputable section

open BigOperators Matrix

namespace MathEconLib.AssetMarket.BinaryCoupling

/-- Bond and two binary marginal claims with prices `p` and `q`. -/
def market (p q : ℝ) : Market (Fin 3) (Fin 4) where
  price := ![1, p, q]
  payoff ω a :=
    (![![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] :
      Fin 4 → Fin 3 → ℝ) ω a

/-- Unique state-price vector given its final joint mass. -/
def coupling (p q t : ℝ) : Fin 4 → ℝ := ![1 - p - q + t, q - t, p - t, t]

/-- Lower Fréchet bound on joint mass. -/
def lower (p q : ℝ) : ℝ := max 0 (p + q - 1)

/-- Upper Fréchet bound on joint mass. -/
def upper (p q : ℝ) : ℝ := min p q

/-- Native state-price constraints are exactly the two marginals and unit total. -/
theorem statePrice_iff (p q : ℝ) (w : Fin 4 → ℝ) :
    (market p q).IsStatePrice w ↔
      w 0 + w 1 + w 2 + w 3 = 1 ∧ w 2 + w 3 = p ∧ w 1 + w 3 = q := by
  rw [Market.isStatePrice_iff_forall_asset]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [market, Matrix.col, Matrix.transpose_apply, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩
  · rintro ⟨h0, h1, h2⟩ a
    fin_cases a <;>
      norm_num [market, Matrix.col, Matrix.transpose_apply, dotProduct, Fin.sum_univ_succ] <;>
      linarith

/-- Every native state-price vector is exactly the one-parameter coupling. -/
theorem statePrice_eq_coupling {p q : ℝ} {w : Fin 4 → ℝ}
    (h : (market p q).IsStatePrice w) : w = coupling p q (w 3) := by
  obtain ⟨h0, h1, h2⟩ := (statePrice_iff p q w).1 h
  funext ω
  fin_cases ω <;> simp [coupling] <;> linarith

theorem coupling_isStatePrice (p q t : ℝ) :
    (market p q).IsStatePrice (coupling p q t) := by
  rw [statePrice_iff]
  norm_num [coupling]

/-- Closed transport interval: both endpoint vectors are genuine nonnegative
couplings even when some marginal masses vanish. -/
theorem coupling_nonneg_iff (p q t : ℝ) :
    (∀ ω, 0 ≤ coupling p q t ω) ↔ lower p q ≤ t ∧ t ≤ upper p q := by
  constructor
  · intro h
    have h0 : 0 ≤ 1 - p - q + t := by simpa [coupling] using h 0
    have h1 : 0 ≤ q - t := by simpa [coupling] using h 1
    have h2 : 0 ≤ p - t := by simpa [coupling] using h 2
    have h3 : 0 ≤ t := by simpa [coupling] using h 3
    exact ⟨max_le h3 (by linarith), le_min (by linarith) (by linarith)⟩
  · rintro ⟨hl, hu⟩ ω
    have h0 := le_trans (le_max_left 0 (p + q - 1)) hl
    have h1 := le_trans (le_max_right 0 (p + q - 1)) hl
    have h2 := le_trans hu (min_le_left p q)
    have h3 := le_trans hu (min_le_right p q)
    fin_cases ω <;> simp [coupling] <;> linarith

/-- Strict interior transport interval: exactly the vectors with full support. -/
theorem coupling_pos_iff (p q t : ℝ) :
    (∀ ω, 0 < coupling p q t ω) ↔ lower p q < t ∧ t < upper p q := by
  constructor
  · intro h
    have h0 : 0 < 1 - p - q + t := by simpa [coupling] using h 0
    have h1 : 0 < q - t := by simpa [coupling] using h 1
    have h2 : 0 < p - t := by simpa [coupling] using h 2
    have h3 : 0 < t := by simpa [coupling] using h 3
    exact ⟨max_lt h3 (by linarith), lt_min (by linarith) (by linarith)⟩
  · rintro ⟨hl, hu⟩ ω
    have h0 := lt_of_le_of_lt (le_max_left 0 (p + q - 1)) hl
    have h1 := lt_of_le_of_lt (le_max_right 0 (p + q - 1)) hl
    have h2 := lt_of_lt_of_le hu (min_le_left p q)
    have h3 := lt_of_lt_of_le hu (min_le_right p q)
    fin_cases ω <;> simp [coupling] <;> linarith

/-- The interaction coefficient cannot be priced by the marginal asset prices alone. -/
def mixedDifference (y : Fin 4 → ℝ) : ℝ := y 3 - y 2 - y 1 + y 0

/-- The additive part has an exact price from the already-traded assets. -/
def basePrice (p q : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  y 0 + p * (y 2 - y 0) + q * (y 1 - y 0)

/-- The full contingent claim price at a chosen coupling. -/
def value (p q : ℝ) (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  basePrice p q y + mixedDifference y * t

theorem coupling_value (p q t : ℝ) (y : Fin 4 → ℝ) :
    coupling p q t ⬝ᵥ y = value p q y t := by
  norm_num [coupling, dotProduct, Fin.sum_univ_succ, value, basePrice, mixedDifference]
  ring

/-- Exact closed range of transport valuations, expressed by its joint mass. -/
theorem nonneg_valuation_iff (p q r : ℝ) (y : Fin 4 → ℝ) :
    (∃ w : Fin 4 → ℝ, (∀ ω, 0 ≤ w ω) ∧
      (market p q).IsStatePrice w ∧ w ⬝ᵥ y = r) ↔
    ∃ t, lower p q ≤ t ∧ t ≤ upper p q ∧ value p q y t = r := by
  constructor
  · rintro ⟨w, hw, hs, hr⟩
    have he := statePrice_eq_coupling hs
    have hb := (coupling_nonneg_iff p q (w 3)).1 (by rw [← he]; exact hw)
    refine ⟨w 3, hb.1, hb.2, ?_⟩
    rw [← coupling_value, ← he]
    exact hr
  · rintro ⟨t, hl, hu, hr⟩
    exact ⟨coupling p q t, (coupling_nonneg_iff p q t).2 ⟨hl, hu⟩,
      coupling_isStatePrice p q t, (coupling_value p q t y).trans hr⟩

/-- Exact native no-arbitrage quote characterization. Strict positivity, rather
than nonnegativity, is the load-bearing distinction from transport bounds. -/
theorem admissible_valuation_iff (p q r : ℝ) (y : Fin 4 → ℝ) :
    ((market p q).adjoinClaim y r).NoArbitrage ↔
      ∃ t, lower p q < t ∧ t < upper p q ∧ value p q y t = r := by
  rw [Market.noArbitrage_adjoinClaim_iff]
  constructor
  · rintro ⟨w, hw, hs, hr⟩
    have he := statePrice_eq_coupling hs
    have hb := (coupling_pos_iff p q (w 3)).1 (by rw [← he]; exact hw)
    refine ⟨w 3, hb.1, hb.2, ?_⟩
    rw [← coupling_value, ← he]
    exact hr
  · rintro ⟨t, hl, hu, hr⟩
    exact ⟨coupling p q t, (coupling_pos_iff p q t).2 ⟨hl, hu⟩,
      coupling_isStatePrice p q t, (coupling_value p q t y).trans hr⟩

/-- The sign of the mixed difference chooses the least expensive admissible
dependence endpoint in the nonnegative transport relaxation. -/
theorem value_mono_of_nonneg {p q : ℝ} {y : Fin 4 → ℝ}
    (h : 0 ≤ mixedDifference y) : Monotone (value p q y) := by
  intro a b hab
  unfold value
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hab h)

theorem value_antitone_of_nonpos {p q : ℝ} {y : Fin 4 → ℝ}
    (h : mixedDifference y ≤ 0) : Antitone (value p q y) := by
  intro a b hab
  rw [value, value]
  have hh := mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hab)
  nlinarith only [hh]

/-- Both extremal transport prices are attained, and every feasible transport
valuation is between them. In particular no generic LP attainment is assumed. -/
theorem sharp_transport_bounds {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin 4 → ℝ) :
    let a := value p q y (lower p q)
    let b := value p q y (upper p q)
    (∃ w : Fin 4 → ℝ, (∀ ω, 0 ≤ w ω) ∧ (market p q).IsStatePrice w ∧
      w ⬝ᵥ y = min a b) ∧
    (∃ w : Fin 4 → ℝ, (∀ ω, 0 ≤ w ω) ∧ (market p q).IsStatePrice w ∧
      w ⬝ᵥ y = max a b) ∧
    (∀ w : Fin 4 → ℝ, (∀ ω, 0 ≤ w ω) → (market p q).IsStatePrice w →
      min a b ≤ w ⬝ᵥ y ∧ w ⬝ᵥ y ≤ max a b) := by
  have hl : lower p q ≤ upper p q := by
    exact max_le (le_min hp.1 hq.1) (le_min (by linarith [hq.2]) (by linarith [hp.2]))
  have ha := (nonneg_valuation_iff p q (value p q y (lower p q)) y).2
    ⟨lower p q, le_rfl, hl, rfl⟩
  have hb := (nonneg_valuation_iff p q (value p q y (upper p q)) y).2
    ⟨upper p q, hl, le_rfl, rfl⟩
  dsimp only
  by_cases hd : 0 ≤ mixedDifference y
  · have hm := value_mono_of_nonneg (p := p) (q := q) hd
    rw [min_eq_left (hm hl), max_eq_right (hm hl)]
    refine ⟨ha, hb, ?_⟩
    intro w hw hs
    obtain ⟨t, htl, htu, ht⟩ := (nonneg_valuation_iff p q (w ⬝ᵥ y) y).1
      ⟨w, hw, hs, rfl⟩
    exact ⟨by simpa only [ht] using hm htl, by simpa only [ht] using hm htu⟩
  · have hm := value_antitone_of_nonpos (p := p) (q := q) (le_of_not_ge hd)
    rw [min_eq_right (hm hl), max_eq_left (hm hl)]
    refine ⟨hb, ha, ?_⟩
    intro w hw hs
    obtain ⟨t, htl, htu, ht⟩ := (nonneg_valuation_iff p q (w ⬝ᵥ y) y).1
      ⟨w, hw, hs, rfl⟩
    exact ⟨by simpa only [ht] using hm htu, by simpa only [ht] using hm htl⟩

/-- Independence is always a strictly positive supporting state-price vector
when both marginal prices are strictly between zero and one. -/
theorem independent_support {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ ω, 0 < coupling p q (p * q) ω := by
  intro ω
  have h00 := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have h01 := mul_pos (sub_pos.mpr hp.2) hq.1
  have h10 := mul_pos hp.1 (sub_pos.mpr hq.2)
  have h11 := mul_pos hp.1 hq.1
  fin_cases ω <;> simp [coupling] <;> nlinarith only [h00, h01, h10, h11]

theorem independent_quote_admissible {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (y : Fin 4 → ℝ) :
    ((market p q).adjoinClaim y (value p q y (p * q))).NoArbitrage := by
  rw [Market.noArbitrage_adjoinClaim_iff]
  exact ⟨coupling p q (p * q), independent_support hp hq,
    coupling_isStatePrice p q _, coupling_value p q _ y⟩

/-- If interaction vanishes, all couplings give the same claim quote. -/
theorem admissible_additive_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {y : Fin 4 → ℝ}
    (hy : mixedDifference y = 0) (r : ℝ) :
    ((market p q).adjoinClaim y r).NoArbitrage ↔ r = basePrice p q y := by
  constructor
  · intro h
    obtain ⟨t, _, _, ht⟩ := (admissible_valuation_iff p q r y).1 h
    simpa [value, hy] using ht.symm
  · intro hr
    rw [hr]
    simpa [value, hy] using independent_quote_admissible hp hq y

end MathEconLib.AssetMarket.BinaryCoupling
