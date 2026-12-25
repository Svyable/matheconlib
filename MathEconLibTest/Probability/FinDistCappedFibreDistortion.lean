/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.CappedFibreDistortion

/-!
# Capped likelihood reweighting: exact finite controls

A fair binary risk, with likelihood cap 4/3 on the replacement row, cannot
be eliminated: its smallest probability is one third. This attains the
quarter-distortion second-moment bound. Keeping a first-stage state
marginal does not change that price in the constant-row example.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.CappedFibreDistortion

/-- The fair binary risk. -/
noncomputable def fair : FinDist (Fin 2) := FinDist.uniform

/-- Outcome one is bad. -/
def bad : Set (Fin 2) := {x | x = 1}

instance : DecidablePred (· ∈ bad) := fun x ↦
  inferInstanceAs (Decidable (x = 1))

theorem bad_mass : fair.probEvent bad = 1 / 2 := by
  rw [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two]
  norm_num [bad, fair, FinDist.uniform_apply]

/-- An explicit feasibility optimum at δ=1/4. In particular perfect
elimination of this event is impossible under this cap. -/
theorem sharp_binary_cap :
    ∃ q : FinDist (Fin 2), (∀ x, (3 / 4 : ℝ) * q x ≤ fair x) ∧
      q.probEvent bad = 1 / 3 ∧
      ∀ r : FinDist (Fin 2), (∀ x, (3 / 4 : ℝ) * r x ≤ fair x) →
        1 / 3 ≤ r.probEvent bad := by
  obtain ⟨q, hq, heq, hmin⟩ := fair.exists_cap_min_event bad (δ := 1 / 4)
    (by norm_num) (by norm_num)
  have hc : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hc] at hq hmin
  norm_num [bad_mass] at heq
  refine ⟨q, hq, heq, ?_⟩
  intro r hr
  rw [← heq]
  exact hmin r hr

/-- The quadratic estimate is exact at the same fair risk and quarter distortion. -/
theorem sharp_quadratic : FinDist.cappedEventCoefficient (1 / 4) * (1 / 2 : ℝ) ^ 2 =
    1 / 3 := by
  norm_num [FinDist.cappedEventCoefficient]

/-- For large distortion the sharp coefficient is one, not the old
unrestricted scalar estimate 4/3. -/
theorem sharp_large_distortion : FinDist.cappedEventCoefficient (3 / 4) = 1 := by
  norm_num [FinDist.cappedEventCoefficient]

/-- Two fair first-stage types with the same risk row. The old type
marginal is preserved, and the exact optimized joint bad-event mass
is the same one third. -/
theorem fibre_example :
    ∃ q : Fin 2 → FinDist (Fin 2),
      (∀ a b, (3 / 4 : ℝ) * q a b ≤ fair b) ∧
      (FinDist.compProd fair q).map Prod.fst = fair ∧
      (FinDist.compProd fair q).probEvent {x | x.2 ∈ bad} = 1 / 3 := by
  obtain ⟨q, hq, hfst, heq, _⟩ := fair.exists_capped_fibre_extension
    (fun _ : Fin 2 ↦ fair) (fun _ : Fin 2 ↦ bad) (δ := 1/4) (by norm_num) (by norm_num)
  have hc : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hc] at hq
  norm_num [bad_mass, FinDist.expect_const] at heq
  exact ⟨q,hq,hfst,heq⟩

end MathEconLibTest.CappedFibreDistortion
