/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import RobustSlope.Optimal

/-!
# Identifying a signed marginal demand response from contaminated price experiments

A model is a common intercept, a signed slope and a vector of response errors.
At most `k` observations may be unrestricted. Prices are fixed and measured exactly.
A nonpositive sign restriction is not imposed. The model describes local linear response,
with no utility rationalization, stochastic independence or exogeneity conclusion.
-/

@[expose] public section

namespace MathEconLib.Identification

open RobustSlope

variable {ι : Type*} {n k : ℕ}

/-- Admissible intercepts, slopes and response errors. -/
def demandModels (e : ι → ℝ) (k : ℕ) : Set (ℝ × ℝ × (ι → ℝ)) :=
  {m | ∃ U : Finset ι, U.card ≤ k ∧ ∀ i ∉ U, |m.2.2 i| ≤ e i}

/-- Recorded demand at the supplied prices. -/
noncomputable def demandRecord (p : ι → ℝ) (m : ℝ × ℝ × (ι → ℝ)) (i : ι) : ℝ :=
  m.1 + p i * m.2.1 + m.2.2 i

/-- Exact identification with the native model and observation maps. -/
theorem mem_identifiedSet_demand_iff {p e y : ι → ℝ} {u : ℝ} :
    u ∈ identifiedSet (demandModels e k) (demandRecord p) (fun m => m.2.1) y ↔
      Fits p e k y u := by
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨b, t, z⟩, ⟨U, hU, hz⟩, rfl, rfl⟩
    exact ⟨U, hU, b, fun i hi => by simpa [demandRecord] using hz i hi⟩
  · rintro ⟨U, hU, b, h⟩
    refine ⟨(b, u, fun i => y i - (b + p i * u)), ⟨U, hU, h⟩, ?_, rfl⟩
    funext i
    simp [demandRecord]

/-- Test a proposed marginal response by observable price and demand contrasts alone. -/
theorem mem_identifiedSet_demand_iff_contrasts {p e y : ι → ℝ} {u : ℝ} :
    u ∈ identifiedSet (demandModels e k) (demandRecord p) (fun m => m.2.1) y ↔
      ∃ U : Finset ι, U.card ≤ k ∧
        ∀ i ∉ U, ∀ j ∉ U, y j - y i - (p j - p i) * u ≤ e i + e j :=
  mem_identifiedSet_demand_iff.trans fits_iff

/-- Sharp price experiment. Both the price schedule and the data-only estimate are
chosen before any response is observed. Every feasible slope must be covered. -/
theorem demand_minimax {L ε : ℝ} (hn : 2 * k + 2 ≤ n) (hL : 0 < L) (he : 0 < ε) :
    IsLeast {R : ℝ | ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ L) ∧
      ∃ f : (Fin n → ℝ) → ℝ, ∀ y, ∀ u ∈ identifiedSet
        (demandModels (fun _ => ε) k) (demandRecord p) (fun m => m.2.1) y, |f y - u| ≤ R}
        (2 * ε * steps n k / L) := by
  simpa only [Attainable, CanEstimate, Set.mem_univ, true_implies,
    mem_identifiedSet_demand_iff] using minimax hn hL he

end MathEconLib.Identification
