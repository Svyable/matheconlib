/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.IndexNumber.TransportComposition

/-! Synthetic exact index and expenditure-share controls. -/

@[expose] public section

set_option autoImplicit false

open MathEconLib.IndexNumber MathEconLib.Probability

namespace MathEconLibTest.IndexNumber

/-- Two unlike base prices, two different pure baskets, exact relative
price spread three. Quantity amounts alone cannot determine the weights. -/
theorem sharp_transport_price_gap :
    let p₀ : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
    let p₁ : Fin 2 → ℝ := fun i => if i = 0 then 2 else 4
    let q₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let q₁ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    |priceLaspeyres p₀ p₁ q₀ q₁ - pricePaasche p₀ p₁ q₀ q₁| =
      (FinDist.pure ((0,1) : Fin 2 × Fin 2)).expect (fun _ => (3 : ℝ)) := by
  dsimp only
  rw [FinDist.expect_pure]
  norm_num [priceLaspeyres, pricePaasche, expenditure, dotProduct, Fin.sum_univ_two]

/-- The point-mass coupling has exactly the native expenditure-share
marginals for these two baskets. -/
theorem sharp_native_coupling :
    let p₀ : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
    let q₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let q₁ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    ∃ (hp : ∀ i, 0 ≤ p₀ i) (hq₀ : ∀ i, 0 ≤ q₀ i) (hq₁ : ∀ i, 0 ≤ q₁ i)
      (ht₀ : 0 < expenditure p₀ q₀) (ht₁ : 0 < expenditure p₀ q₁),
      (FinDist.pure ((0,1) : Fin 2 × Fin 2)).map Prod.fst =
        expenditureShares p₀ q₀ hp hq₀ ht₀ ∧
      (FinDist.pure ((0,1) : Fin 2 × Fin 2)).map Prod.snd =
        expenditureShares p₀ q₁ hp hq₁ ht₁ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [expenditure, dotProduct, Fin.sum_univ_two]
  · norm_num [expenditure, dotProduct, Fin.sum_univ_two]
  · rw [FinDist.map, FinDist.finMixture_pure_left]
    apply FinDist.ext
    intro i
    rw [FinDist.pure_pmf]
    change (if (0 : Fin 2) = i then (1 : ℝ) else 0) =
      (if i = 0 then (2 : ℝ) else 1) * (if i = 0 then 1 else 0) /
        expenditure (fun k : Fin 2 => if k = 0 then 2 else 1)
          (fun k => if k = 0 then 1 else 0)
    fin_cases i <;> norm_num [expenditure, dotProduct, Fin.sum_univ_two]
  · rw [FinDist.map, FinDist.finMixture_pure_left]
    apply FinDist.ext
    intro i
    rw [FinDist.pure_pmf]
    change (if (1 : Fin 2) = i then (1 : ℝ) else 0) =
      (if i = 0 then (2 : ℝ) else 1) * (if i = 0 then 0 else 1) /
        expenditure (fun k : Fin 2 => if k = 0 then 2 else 1)
          (fun k => if k = 0 then 0 else 1)
    fin_cases i <;> norm_num [expenditure, dotProduct, Fin.sum_univ_two]

/-- Equal quantities do not imply equal expenditure weights: the two
shares are 2/3 and 1/3, and the index is 2 rather than 5/2. -/
theorem unequal_base_price_boundary :
    let p₀ : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
    let p₁ : Fin 2 → ℝ := fun i => if i = 0 then 2 else 4
    let q : Fin 2 → ℝ := fun _ => 1
    priceLaspeyres p₀ p₁ q q = 2 ∧ priceLaspeyres p₀ p₁ q q ≠ 5 / 2 := by
  dsimp only
  norm_num [priceLaspeyres, expenditure, dotProduct, Fin.sum_univ_two]

end MathEconLibTest.IndexNumber
