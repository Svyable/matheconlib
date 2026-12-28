/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Probability.InventoryTransport
import Mathlib.Tactic.Linarith

/-!
# How much should a retailer pay to revise a joint order?

Shared capacity and fixed charges can couple the stock choices. The expected
shortage and surplus costs are additive, so marginal demand laws suffice.
The revision fee is paid once, after learning the new laws.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.InventoryRevision

open MathEconLib.Probability MathEconLib.Examples.InventoryTransport Finset

variable {I α : Type*} [Fintype I] [Fintype α] [LinearOrder α]

/-- Expected total cost including any law-independent joint ordering charge. -/
def cost (p : I → FinDist α) (b : I → ℝ) (w : I → α → ℝ)
    (u o : I → ℝ) (charge : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  charge x + ∑ i, risk (p i) (b i) (w i) (u i) (o i) (x i)

/-- The nominal optimality margin for each proposed revision reduces its value
dollar for dollar. The menu can encode any shared constraint. -/
theorem revision_bound (p q : I → FinDist α) (b : I → ℝ) (w : I → α → ℝ)
    (u o : I → ℝ) (charge : (I → ℝ) → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hu : ∀ i, 0 ≤ u i) (ho : ∀ i, 0 ≤ o i)
    (menu : Set (I → ℝ)) (x : I → ℝ)
    (opt : ∀ y ∈ menu, cost p b w u o charge x ≤ cost p b w u o charge y)
    (y : I → ℝ) (hy : y ∈ menu) :
    cost q b w u o charge x - cost q b w u o charge y ≤
      (∑ i, (u i + o i) * wasserstein (p i) (q i) (w i)) -
        (cost p b w u o charge y - cost p b w u o charge x) ∧
    cost q b w u o charge x - cost q b w u o charge y ≤
      ∑ i, (u i + o i) * wasserstein (p i) (q i) (w i) := by
  have h := sum_le_sum (s := univ) fun i _ ↦
    transfer (p i) (q i) (b i) (w i) (hw i) (hu i) (ho i) (x i) (y i)
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at h
  have hm := opt y hy
  unfold cost at hm ⊢
  constructor <;> linarith

/-- All items can attain their individual bounds simultaneously. Thus charging
only the largest item exposure can underprice a joint revision. -/
theorem simultaneous_attainment (u o : I → ℝ) (hu : ∀ i, 0 < u i) (ho : ∀ i, 0 < o i) :
    let b := fun _ : I ↦ (1 : ℝ)
    let w := fun (_ : I) (_ : Fin 2) ↦ (1 : ℝ)
    let c := fun _ : I → ℝ ↦ (0 : ℝ)
    ∃ p q : I → FinDist (Fin 2),
      (∀ i, 0 < wasserstein (p i) (q i) (w i)) ∧
      (∀ x, cost p b w u o c 0 ≤ cost p b w u o c x) ∧
      (∀ x, cost q b w u o c 1 ≤ cost q b w u o c x) ∧
      cost q b w u o c 0 - cost q b w u o c 1 =
        ∑ i, (u i + o i) * wasserstein (p i) (q i) (w i) := by
  intro b w c
  have hs := fun i ↦ sharp (hu i) (ho i)
  dsimp only at hs
  choose p q hp hq hd _ he using hs
  refine ⟨p, q, hd, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · exact add_le_add le_rfl (sum_le_sum fun i _ ↦ hp i (x i))
  · exact add_le_add le_rfl (sum_le_sum fun i _ ↦ hq i (x i))
  · simp only [cost, c, zero_add, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ he i

end MathEconLib.Examples.InventoryRevision
