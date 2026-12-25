/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalCopyTower
public import MathEconLibTest.Probability.FinDistConditionalCopy

/-! Regression tests for finite towers of conditional copies. -/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.ConditionalCopy

/-- The fair common hidden state, arbitrarily many fresh reports. Their
entropy remains just the entropy of the original state. -/
theorem tower_common_entropy (k : Nat) :
    FinDist.shannon (fair.copyN id id k) = FinDist.shannon fair := by
  rw [FinDist.shannon_copyN]
  have h₁ : fair.map id = fair := by
    ext x
    rw [FinDist.map_apply, Finset.sum_filter]
    simp
  have h₂ : FinDist.shannon (fair.map (fun x ↦ (id x, id x))) = FinDist.shannon fair :=
    FinDist.shannon_map_of_injOn fair (fun x ↦ (id x,id x))
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
  rw [h₁, h₂]
  ring

/-- Three fresh reports plus the old report are all one with probability
one half; treating them as four unconditionally independent fair reports
would give one sixteenth. The key is retained. -/
theorem tower_common_joint :
    let x : CopyTower (Fin 2 × Fin 2) (Fin 2) 3 := ((((1,1),1),1),1)
    ((fair.copyN id id 3).map (CopyTower.project (fun z ↦ (id z,id z)) 3)) x = 1 / 2 := by
  dsimp only
  rw [FinDist.copyN_project_factorization]
  have hkey : fair.map id (1 : Fin 2) = 1 / 2 := by
    rw [FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [fair, FinDist.uniform_apply]
  have hrow : fair.conditionalValue id id (1 : Fin 2) 1 = 1 := by
    rw [row_mass]
    simp
  simp [CopyTower.root, CopyTower.weight, hkey, hrow]

/-- Even for three copies the null key cannot acquire positive law mass. -/
theorem tower_null_key :
    let x : CopyTower (Fin 2 × Fin 2) (Fin 2) 3 := ((((1,0),0),0),0)
    (((FinDist.pure (0 : Fin 2)).copyN id id 3).map
      (CopyTower.project (fun z ↦ (id z,id z)) 3)) x = 0 := by
  dsimp only
  apply FinDist.copyN_project_zero_key
  norm_num [CopyTower.root, FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_two,
    FinDist.pure_pmf]

end MathEconLibTest.ConditionalCopy
