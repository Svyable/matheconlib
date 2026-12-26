/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Exact balanced rotation lotteries and a three-worker obstruction
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Matching Finset

namespace MathEconLibTest.BalancedRotations

/-- Four workers, four periods and four projects. Parity-compatible assignments
have probability 9/32; the other assignments have probability 7/32. -/
noncomputable def fourTable (i j k : Fin 4) : ℝ :=
  if (i.val + j.val + k.val) % 2 = 0 then 9 / 32 else 7 / 32

theorem fourTable_balanced : Marginals.Full.Tristochastic fourTable := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fourTable, Fin.sum_univ_four]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [fourTable, Fin.sum_univ_four]
  · intro j k
    fin_cases j <;> fin_cases k <;> norm_num [fourTable, Fin.sum_univ_four]

theorem fourTable_near_uniform : ∀ i j k : Fin 4, |fourTable i j k - 1 / 4| ≤ 1 / (8 * 4) := by
  intro i j k
  unfold fourTable
  split_ifs <;> norm_num

/-- The nonconstant table is implemented by an exact lottery of balanced
rotations, not by independently drawing the assignments. -/
theorem fourTable_realized :
    ∃ d : FinDist (Marginals.LatinSquare 4), ∀ i j k, rotationMarginal d i j k = fourTable i j k :=
  exists_rotationLottery_of_near_uniform (by decide) fourTable fourTable_balanced fourTable_near_uniform

/-- Integer numerator of the fractional obstruction; entries are 0, 1, 2. -/
def threeNumerator (i j k : Fin 3) : ℕ :=
  if i = 0 ∧ j = 0 then if k = 0 then 2 else 0
  else if i = 0 ∨ j = 0 then if k = 0 then 0 else 1
  else if k = 0 then 1
  else if (i = j ∧ k = 1) ∨ (i ≠ j ∧ k = 2) then 1 else 0

noncomputable def threeTable (i j k : Fin 3) : ℝ := threeNumerator i j k / 2

theorem threeTable_nonneg (i j k : Fin 3) : 0 ≤ threeTable i j k := by
  unfold threeTable
  positivity

theorem threeTable_balanced : Marginals.Full.Tristochastic threeTable := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [threeTable, threeNumerator, Fin.sum_univ_three]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [threeTable, threeNumerator, Fin.sum_univ_three]
  · intro j k
    fin_cases j <;> fin_cases k <;> norm_num [threeTable, threeNumerator, Fin.sum_univ_three]

/-- Six cells suffice to see that the prescribed support cannot contain a
Latin square: both bottom rows must be distinct, as must the three columns. -/
theorem six_cell_obstruction :
    ∀ x y a b c d : Fin 3,
      x ≠ y → x ≠ a → x ≠ b → y ≠ c → y ≠ d → a ≠ c → b ≠ d →
      0 < threeNumerator 1 0 x → 0 < threeNumerator 2 0 y →
      0 < threeNumerator 1 1 a → 0 < threeNumerator 1 2 b →
      0 < threeNumerator 2 1 c → 0 < threeNumerator 2 2 d → False := by
  intro x y a b c d hxy hxa hxb hyc hyd hac hbd hx hy ha hb hc hd
  have hxx : x = 1 ∨ x = 2 := by fin_cases x <;> norm_num [threeNumerator] at hx <;> norm_num
  have hyy : y = 1 ∨ y = 2 := by fin_cases y <;> norm_num [threeNumerator] at hy <;> norm_num
  have haa : a = 0 ∨ a = 1 := by fin_cases a <;> norm_num [threeNumerator] at ha <;> norm_num
  have hbb : b = 0 ∨ b = 2 := by fin_cases b <;> norm_num [threeNumerator] at hb <;> norm_num
  have hcc : c = 0 ∨ c = 2 := by fin_cases c <;> norm_num [threeNumerator] at hc <;> norm_num
  have hdd : d = 0 ∨ d = 1 := by fin_cases d <;> norm_num [threeNumerator] at hd <;> norm_num
  rcases hxx with hx1 | hx2
  · have hy2 := hyy.resolve_left (fun hy1 ↦ hxy (hx1.trans hy1.symm))
    have ha0 := haa.resolve_right (fun ha1 ↦ hxa (hx1.trans ha1.symm))
    have hc0 := hcc.resolve_right (fun hc2 ↦ hyc (hy2.trans hc2.symm))
    exact hac (ha0.trans hc0.symm)
  · have hy1 := hyy.resolve_right (fun hy2 ↦ hxy (hx2.trans hy2.symm))
    have hb0 := hbb.resolve_right (fun hb2 ↦ hxb (hx2.trans hb2.symm))
    have hd0 := hdd.resolve_right (fun hd1 ↦ hyd (hy1.trans hd1.symm))
    exact hbd (hb0.trans hd0.symm)

/-- All local line sums and nonnegativity still do not imply existence of a
lottery of complete balanced rotations. No Latin square fits this support. -/
theorem threeTable_not_realized :
    ¬ ∃ d : FinDist (Marginals.LatinSquare 3), ∀ i j k, rotationMarginal d i j k = threeTable i j k := by
  rintro ⟨d, hd⟩
  obtain ⟨L, hL⟩ := d.exists_pmf_pos
  have support (i j : Fin 3) : 0 < threeNumerator i j (L.1 i j) := by
    have h := pmf_le_rotationMarginal d L i j
    rw [hd] at h
    change d.pmf L ≤ (threeNumerator i j (L.1 i j) : ℝ) / 2 at h
    exact_mod_cast (show (0 : ℝ) < (threeNumerator i j (L.1 i j) : ℝ) by linarith only [h, hL])
  have row_ne (i : Fin 3) {j k : Fin 3} (hne : j ≠ k) : L.1 i j ≠ L.1 i k :=
    fun h ↦ hne ((L.2.1 i).1 h)
  have col_ne (j : Fin 3) {i k : Fin 3} (hne : i ≠ k) : L.1 i j ≠ L.1 k j :=
    fun h ↦ hne ((L.2.2 j).1 h)
  exact six_cell_obstruction (L.1 1 0) (L.1 2 0) (L.1 1 1) (L.1 1 2) (L.1 2 1) (L.1 2 2)
    (col_ne 0 (by decide)) (row_ne 1 (by decide)) (row_ne 1 (by decide))
    (row_ne 2 (by decide)) (row_ne 2 (by decide)) (col_ne 1 (by decide)) (col_ne 2 (by decide))
    (support 1 0) (support 2 0) (support 1 1) (support 1 2) (support 2 1) (support 2 2)

#print axioms rotationMarginal_tristochastic
#print axioms exists_rotationLottery_iff_realizable
#print axioms exists_rotationLottery_of_radius
#print axioms exists_rotationLottery_of_near_uniform
#print axioms exists_rotationLottery_two
#print axioms fourTable_realized
#print axioms threeTable_nonneg
#print axioms threeTable_balanced
#print axioms six_cell_obstruction
#print axioms threeTable_not_realized

end MathEconLibTest.BalancedRotations
