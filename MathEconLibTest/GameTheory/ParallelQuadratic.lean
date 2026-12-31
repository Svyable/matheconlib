/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.ParallelQuadratic
import Mathlib.Tactic

/-! Regression controls for the exact parallel-response stability certificate. -/

@[expose] public section

namespace MathEconLibTest.ParallelQuadratic

open MathEconLib.GameTheory.ParallelQuadratic
open scoped BigOperators

noncomputable section

private def network : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then 0 else 1

private def profit : Fin 2 → ℝ → ℝ :=
  fun i a => if i = 0 then -(3 / 4 : ℝ) * a else -(1 / 4 : ℝ) * a

private def old : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
private def new : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

private theorem network_symm : ∀ i j, network i j = network j i := by
  intro i j
  simp [network, eq_comm]

/-- Both firms report strict gains in frozen local profit, but the joint
change destroys half a unit of potential. The menus can be {0,1}. -/
theorem profitable_local_changes_destroy_joint_value :
    (∀ i, localGain network 0 profit old i (new i) = 1 / 4) ∧
      potential network profit new - potential network profit old = -(1 / 2) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [localGain, network, profit, old, new, Fin.sum_univ_two]
  · norm_num [potential, bilinear, network, profit, old, new, Fin.sum_univ_two]

/-- The example consists of actual two-point menu maximizers, not merely
individually favorable proposed directions. -/
theorem unstabilized_menu_maximizers :
    IsMenuResponse network 0 profit (fun _ => {0, 1}) old new := by
  classical
  intro i
  fin_cases i
  · refine ⟨by simp [new], ?_⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      norm_num [localGain, network, profit, old, new, Fin.sum_univ_two]
  · refine ⟨by simp [new], ?_⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      norm_num [localGain, network, profit, old, new, Fin.sum_univ_two]

/-- The exact uniform adjustment weight threshold for the two-firm network.
The form is the square of the sum at d=1; a signed opposite move falsifies
every d<1. -/
theorem uniform_weight_iff (d : ℝ) :
    Stable network (fun _ => d) ↔ 1 ≤ d := by
  have hf (z : Fin 2 → ℝ) :
      correction network (fun _ => d) z =
        (z 0 + z 1)^2 + (d - 1) * ((z 0)^2 + (z 1)^2) := by
    norm_num [correction, bilinear, network, Fin.sum_univ_two]
    ring
  constructor
  · intro h
    have hz := h (fun i => if i = 0 then (1 : ℝ) else -1)
    rw [hf] at hz
    norm_num at hz
    linarith
  · intro hd z
    rw [hf]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Unit adjustment weights make every two-menu response monotone, including
the concrete network above; this is the universal, sharp threshold. -/
theorem unit_weight_menu_guarantee
    (u : Fin 2 → ℝ → ℝ) (M : Fin 2 → Finset ℝ) (x y : Fin 2 → ℝ)
    (hx : ∀ i, x i ∈ M i)
    (hy : IsMenuResponse network (fun _ => 1) u M x y) :
    potential network u x ≤ potential network u y :=
  (stable_iff_universal_menu_response network (fun _ => 1) network_symm).1
    ((uniform_weight_iff 1).2 le_rfl) u M x y hx hy

end
end MathEconLibTest.ParallelQuadratic
