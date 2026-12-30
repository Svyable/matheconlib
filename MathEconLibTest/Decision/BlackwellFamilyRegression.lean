/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import MathEconLib.Decision.BlackwellFamily

@[expose] public section
namespace MathEconLib.Decision.BlackwellFamilyRegression
open MathEconLib.Probability

/-- Two disjoint degenerate priors: each comparison is feasible in isolation. -/
noncomputable def priors (i : Fin 2) : FinDist (Fin 2) := FinDist.pure i
/-- A single deterministic report, independent of the state. -/
noncomputable def powerless (_θ : Fin 2) : FinDist (Fin 1) := FinDist.pure 0
/-- The target reports the state itself. -/
noncomputable def reveal (θ : Fin 2) : FinDist (Fin 2) := FinDist.pure θ

/-- Degenerate priors cannot distinguish the experiments by decision value. -/
theorem individualDominance (i : Fin 2) :
    ∀ u : Fin 2 → Fin 2 → ℝ,
      decisionValue (priors i) reveal u ≤ decisionValue (priors i) powerless u := by
  classical
  apply (decisionValue_le_iff_exists_garbling_on_support (priors i) powerless reveal).mpr
  refine ⟨fun _ => FinDist.pure i, ?_⟩
  intro θ hθ
  have he : θ = i := by
    by_contra hn
    simpa [priors, FinDist.pure_pmf, Ne.symm hn] using hθ
  subst θ
  simp [powerless, reveal, FinDist.finMixture_pure_left]

/-- The two positive-support states nevertheless cannot share one garbling. -/
theorem noCommonGarbling :
    ¬∃ M : Fin 1 → FinDist (Fin 2),
      ∀ θ, familySupport priors θ → (powerless θ).finMixture M = reveal θ := by
  classical
  rintro ⟨M, hM⟩
  have hs (θ : Fin 2) : familySupport priors θ :=
    ⟨θ, by simp [priors, FinDist.pure_pmf_self]⟩
  have h0 := hM 0 (hs 0)
  have h1 := hM 1 (hs 1)
  rw [powerless, FinDist.finMixture_pure_left, reveal] at h0 h1
  have h := congrArg (fun d : FinDist (Fin 2) => d.pmf 1) (h0.symm.trans h1)
  simp [FinDist.pure_pmf] at h

end MathEconLib.Decision.BlackwellFamilyRegression
