# Calibrating two-film conductance

This example needs the separate FormalChem toolchain pinned in [the replay script](replay.sh).
The workflow extracts the two Lean blocks below verbatim and checks them in that environment.

## Film.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import FormalChem.ChemicalEngineering.FilmInterfacialResistance
public import MathEconLibExamples.RobustSlope.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust conductance calibration for a passive two-film system

## Physical Scope

Hold film conductances and Henry slope fixed. Vary the known bulk driving force,
allowing a common unknown additive instrument offset and some arbitrary flux readings.
At fixed positive conductances and Henry slope, the interfacial resistance is nonnegative.
The bulk driving forces are exact. No bound covers uncertainty in those settings.
The target is the overall conductance, the reciprocal of total resistance. A finite
absolute error in this target need not give a finite absolute error in resistance.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.FilmTheory

open RobustSlope

variable {ι : Type*} {kG kL m : ℝ}

/-- Every positive conductance up to the ceiling at zero interface resistance
occurs at a nonnegative interfacial resistance. -/
theorem conductance_range (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m) :
    (fun r => 1 / resistiveTotal kG kL m r) '' Set.Ici (0 : ℝ) =
      Set.Ioc 0 (1 / resistiveTotal kG kL m 0) := by
  have ha := resistiveTotal_pos hg hl hm (le_refl (0 : ℝ))
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : 0 ≤ r := hr
    exact ⟨one_div_pos.mpr (resistiveTotal_pos hg hl hm hr'),
      one_div_le_one_div_of_le ha (by unfold resistiveTotal; linarith)⟩
  · rintro ⟨hu, hcap⟩
    let r := 1 / u - resistiveTotal kG kL m 0
    have hr : 0 ≤ r := by
      apply sub_nonneg.mpr
      rw [le_div_iff₀ hu, mul_comm]
      exact (le_div_iff₀ ha).mp hcap
    refine ⟨r, hr, ?_⟩
    have ht : resistiveTotal kG kL m r = 1 / u := by
      unfold r resistiveTotal
      ring
    change 1 / resistiveTotal kG kL m r = u
    rw [ht, one_div_one_div]

/-- The native flux model with one instrument offset and up to `k` bad responses. -/
def FitsFlux (kG kL m : ℝ) (p c e : ι → ℝ) (k : ℕ) (y : ι → ℝ) (r : ℝ) : Prop :=
  ∃ U : Finset ι, U.card ≤ k ∧ ∃ b : ℝ, ∀ i ∉ U,
    |y i - (b + resistiveFlux kG kL m r (p i) (c i))| ≤ e i

/-- The independent setting is the signed driving force. -/
theorem fitsFlux_iff {p c e y : ι → ℝ} {k : ℕ} {r : ℝ} :
    FitsFlux kG kL m p c e k y r ↔
      Fits (fun i => p i - m * c i) e k y (1 / resistiveTotal kG kL m r) := by
  simp only [FitsFlux, Fits, resistiveFlux, div_eq_mul_inv, one_mul]

/-- Exact uniform conductance precision under arbitrary response corruption.
A sufficiently small physical range alone can make precise calibration possible.
The driving forces are known exactly, and the offset is unrestricted. -/
theorem conductance_calibration_iff [Fintype ι] [DecidableEq ι]
    (hg : 0 < kG) (hl : 0 < kL) (hm : 0 < m)
    (p c e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∃ f : (ι → ℝ) → ℝ, ∀ y r, 0 ≤ r → FitsFlux kG kL m p c e k y r →
      |f y - 1 / resistiveTotal kG kL m r| ≤ R) ↔
      1 / resistiveTotal kG kL m 0 ≤ 2 * R ∨
        HasContrast (fun i => p i - m * c i) e k R := by
  rw [← canEstimate_Ioc_iff he hR, ← conductance_range hg hl hm]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rintro y _ ⟨r, hr, rfl⟩ hy
    exact hf y r hr (fitsFlux_iff.mpr hy)
  · rintro ⟨f, hf⟩
    exact ⟨f, fun y r hr hy => hf y _ ⟨r, hr, rfl⟩ (fitsFlux_iff.mp hy)⟩

end FormalChem.ChemicalEngineering.FilmTheory

```

## AuditChem.lean

```lean
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Film

#print axioms RobustSlope.canEstimate_Ioc_iff
#print axioms FormalChem.ChemicalEngineering.FilmTheory.conductance_range
#print axioms FormalChem.ChemicalEngineering.FilmTheory.fitsFlux_iff
#print axioms FormalChem.ChemicalEngineering.FilmTheory.conductance_calibration_iff
```
