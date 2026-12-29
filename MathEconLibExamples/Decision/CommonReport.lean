/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.BinaryLoss
public import MathEconLib.Decision.CommonAction
public import MathEconLib.Decision.MenuLoss
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common report for multiple binary decisions

The sender sees a fine report, not which job will be performed. The decoder
knows the job and may select a separate optimal binary action for each job
and message. Losses are additive across jobs, with no encoder fees, capital
constraint or shared action. Margins already include the joint probability
of the fine report. A null report or a tied action creates no conflict.

Motivation: H. Witsenhausen (1976), *The zero-error side information problem
and chromatic numbers*, IEEE Transactions on Information Theory 22(5),
592–593, https://doi.org/10.1109/TIT.1976.1055607.
The graph characterization here concerns decision welfare rather than exact
reconstruction of the source. The positive-loss formula reuses MEL #1042.
MEL #999 supplies the common-action criterion and #1219 the menu-loss ceiling.
The weighted triangle has one dedicated job per edge; arbitrary margins
do not in general admit a pairwise weighted-edge loss formula.
Prepared with OpenAI Codex; no mathematical priority claim.
-/

@[expose] public noncomputable section

open Finset MathEconLib.Probability
namespace MathEconLib.Decision.CommonReport

variable {J Y Z : Type*} [Fintype J] [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- Positive joint-weighted margin at one job and message. -/
def positive (g : J → Y → ℝ) (e : Y → Z) (j : J) (z : Z) : ℝ :=
  ∑ y, if e y = z then max (g j y) 0 else 0

/-- Total sacrificed gain when each job chooses one action per message. -/
def loss (g : J → Y → ℝ) (e : Y → Z) : ℝ :=
  ∑ j, ∑ z, min (positive g e j z) (positive (fun j y => -g j y) e j z)

theorem positive_nonneg (g : J → Y → ℝ) (e : Y → Z) (j : J) (z : Z) :
    0 ≤ positive g e j z := by
  unfold positive
  exact sum_nonneg fun y _ => by split_ifs <;> positivity

theorem loss_nonneg (g : J → Y → ℝ) (e : Y → Z) : 0 ≤ loss g e := by
  unfold loss
  exact sum_nonneg fun j _ => sum_nonneg fun z _ =>
    le_min (positive_nonneg g e j z) (positive_nonneg _ e j z)

theorem positive_pos_iff (g : J → Y → ℝ) (e : Y → Z) (j : J) (z : Z) :
    0 < positive g e j z ↔ ∃ y, e y = z ∧ 0 < g j y := by
  unfold positive
  rw [sum_pos_iff_of_nonneg (fun y _ => by split_ifs <;> positivity)]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    by_cases h : e y = z
    · exact ⟨y, h, by simpa [h, lt_max_iff] using hy⟩
    · simp [h] at hy
  · rintro ⟨y, he, hg⟩
    exact ⟨y, by simp [he, lt_max_iff, hg]⟩

/-- Positive common-report loss iff one message joins opposed strict margins. -/
theorem loss_pos_iff (g : J → Y → ℝ) (e : Y → Z) :
    0 < loss g e ↔ ∃ j y y', e y = e y' ∧ 0 < g j y ∧ g j y' < 0 := by
  unfold loss
  rw [sum_pos_iff_of_nonneg (fun j _ => sum_nonneg fun z _ =>
    le_min (positive_nonneg g e j z) (positive_nonneg _ e j z))]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨z, _, hz⟩ := (sum_pos_iff_of_nonneg (fun z _ =>
      le_min (positive_nonneg g e j z) (positive_nonneg _ e j z))).mp hj
    obtain ⟨y, hy, hp⟩ := (positive_pos_iff g e j z).mp ((lt_min_iff.mp hz).1)
    obtain ⟨y', hy', hn⟩ :=
      (positive_pos_iff (fun j y => -g j y) e j z).mp ((lt_min_iff.mp hz).2)
    exact ⟨j, y, y', hy.trans hy'.symm, hp, neg_pos.mp hn⟩
  · rintro ⟨j, y, y', he, hp, hn⟩
    refine ⟨j, (sum_pos_iff_of_nonneg (fun z _ =>
      le_min (positive_nonneg g e j z) (positive_nonneg _ e j z))).2 ?_⟩
    exact ⟨e y, mem_univ _, lt_min
      ((positive_pos_iff g e j (e y)).2 ⟨y, rfl, hp⟩)
      ((positive_pos_iff (fun j y => -g j y) e j (e y)).2
        ⟨y', he.symm, neg_pos.mpr hn⟩)⟩

/-- Fine reports conflict exactly if some job strictly prefers opposite actions. -/
def conflictGraph (g : J → Y → ℝ) : SimpleGraph Y where
  Adj y y' := ∃ j, (0 < g j y ∧ g j y' < 0) ∨ (g j y < 0 ∧ 0 < g j y')
  symm := by
    intro y y'
    rintro ⟨j, h | h⟩
    · exact ⟨j, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨j, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    rintro y ⟨j, h | h⟩ <;> linarith [h.1,h.2]

/-- Zero loss is exactly the proper-coloring condition for the conflict graph. -/
theorem loss_zero_iff_coloring (g : J → Y → ℝ) (e : Y → Z) :
    loss g e = 0 ↔ ∀ y y', (conflictGraph g).Adj y y' → e y ≠ e y' := by
  constructor
  · intro hz y y'
    rintro ⟨j, h | h⟩ he
    · have hp := (loss_pos_iff g e).2 ⟨j,y,y',he,h.1,h.2⟩
      linarith
    · have hp := (loss_pos_iff g e).2 ⟨j,y',y,he.symm,h.2,h.1⟩
      linarith
  · intro h
    by_contra hz
    obtain ⟨j,y,y',he,hp,hn⟩ := (loss_pos_iff g e).mp
      (lt_of_le_of_ne (loss_nonneg g e) (Ne.symm hz))
    exact h y y' ⟨j, Or.inl ⟨hp,hn⟩⟩ he

section Native

variable {Θ : Type*} [Fintype Θ]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : J → Bool → Θ → ℝ)

/-- Original report payoffs are joint weighted, not conditional means. -/
def margin (j : J) (y : Y) : ℝ :=
  signalPayoff π P (u j) y true - signalPayoff π P (u j) y false

/-- Every job uses the same deterministic encoder, but may choose its own rule. -/
def commonLoss (e : Y → Z) : ℝ :=
  ∑ j, (decisionValue π P (u j) -
    decisionValue π (fun θ => FinDist.finMixture (P θ) (fun y => FinDist.pure (e y))) (u j))

/-- Reuse the native binary-loss identity, once for each downstream job. -/
theorem commonLoss_eq_loss (e : Y → Z) :
    commonLoss π P u e = loss (margin π P u) e := by
  unfold commonLoss loss
  apply sum_congr rfl
  intro j _
  rw [decisionValue_sub_garble_eq_sum_min]
  simp only [positive, margin, FinDist.pure_pmf]
  apply sum_congr rfl
  intro z _
  congr 1
  · apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  · apply sum_congr rfl
    intro y _
    split_ifs <;> simp [neg_sub]

/-- Direct decision-value version of the graph coloring characterization. -/
theorem commonLoss_zero_iff_coloring (e : Y → Z) :
    commonLoss π P u e = 0 ↔
      ∀ y y', (conflictGraph (margin π P u)).Adj y y' → e y ≠ e y' := by
  rw [commonLoss_eq_loss, loss_zero_iff_coloring]

/-- Alternative native common-action certificate from MEL #999, job by job. -/
theorem commonLoss_zero_iff_actions (e : Y → Z) :
    commonLoss π P u e = 0 ↔
      ∀ j z, ∃ a, ∀ y, e y = z → ∀ b,
        signalPayoff π P (u j) y b ≤ signalPayoff π P (u j) y a := by
  unfold commonLoss
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
    (decisionValue_garble_le π P (u j) (fun y => FinDist.pure (e y))))]
  simp only [mem_univ, true_implies, sub_eq_zero]
  constructor
  · intro h j
    have hh := (decisionValue_garble_eq_iff π P (u j) (fun y => FinDist.pure (e y))).mp
      (h j).symm
    intro z
    obtain ⟨a, ha⟩ := hh z
    refine ⟨a, fun y hy b => ha y (by simp [FinDist.pure_pmf,hy]) b⟩
  · intro h j
    symm
    apply (decisionValue_garble_eq_iff π P (u j) (fun y => FinDist.pure (e y))).2
    intro z
    obtain ⟨a, ha⟩ := h j z
    refine ⟨a, fun y hy b => ha y ?_ b⟩
    by_contra hn
    simp [FinDist.pure_pmf,hn] at hy

/-- Unit-spread losses are at most one native menu-loss allowance per job. -/
theorem commonLoss_le_menuLoss [Nonempty Y] (e : Y → Z)
    (hu : ∀ j a b θ, |u j b θ - u j a θ| ≤ 1) :
    commonLoss π P u e ≤ Fintype.card J *
      menuLoss π P (fun θ => FinDist.finMixture (P θ) (fun y => FinDist.pure (e y))) := by
  unfold commonLoss
  calc
    _ ≤ ∑ _ : J, menuLoss π P
        (fun θ => FinDist.finMixture (P θ) (fun y => FinDist.pure (e y))) := by
      exact sum_le_sum fun j _ => decisionValue_sub_le_menuLoss π P _ (u j) (hu j)
    _ = _ := by simp

end Native
end MathEconLib.Decision.CommonReport

namespace MathEconLib.Examples.CommonReport

open MathEconLib.Decision MathEconLib.Decision.CommonReport

/-- Three downstream jobs, each creating exactly one weighted edge. -/
def triangle (j y : Fin 3) : ℝ :=
  if j = 0 then (if y = 0 then 1 else if y = 1 then -1 else 0)
  else if j = 1 then (if y = 1 then 2 else if y = 2 then -2 else 0)
  else if y = 0 then 3 else if y = 2 then -3 else 0

variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem sum_same (a b : M) (c : ℝ) :
    (∑ z, (if a = z ∧ b = z then c else 0)) = if a = b then c else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · have hn (z : M) : ¬ (a = z ∧ b = z) := fun hh => h (hh.1.trans hh.2.symm)
    simp [hn, h]

/-- The dedicated-edge-job realization reduces loss to weighted monochromatic edges.
This formula is not asserted for arbitrary margin tables. -/
theorem triangle_loss (e : Fin 3 → M) :
    loss triangle e =
      (if e 0 = e 1 then 1 else 0) + (if e 1 = e 2 then 2 else 0) +
        (if e 0 = e 2 then 3 else 0) := by
  have h0 (z : M) :
      min (positive triangle e 0 z) (positive (fun j y => -triangle j y) e 0 z) =
        if e 0 = z ∧ e 1 = z then 1 else 0 := by
    by_cases ha : e 0 = z <;> by_cases hb : e 1 = z <;>
      norm_num [positive, triangle, Fin.sum_univ_three, ha, hb]
  have h1 (z : M) :
      min (positive triangle e 1 z) (positive (fun j y => -triangle j y) e 1 z) =
        if e 1 = z ∧ e 2 = z then 2 else 0 := by
    by_cases ha : e 1 = z <;> by_cases hb : e 2 = z <;>
      norm_num [positive, triangle, Fin.sum_univ_three, ha, hb]
  have h2 (z : M) :
      min (positive triangle e 2 z) (positive (fun j y => -triangle j y) e 2 z) =
        if e 0 = z ∧ e 2 = z then 3 else 0 := by
    by_cases ha : e 0 = z <;> by_cases hb : e 2 = z <;>
      norm_num [positive, triangle, Fin.sum_univ_three, ha, hb]
  unfold loss
  rw [Fin.sum_univ_three]
  simp_rw [h0, h1, h2, sum_same]

theorem triangle_one_symbol (e : Fin 3 → Unit) : loss triangle e = 6 := by
  rw [triangle_loss]
  have h01 : e 0 = e 1 := Subsingleton.elim _ _
  have h12 : e 1 = e 2 := Subsingleton.elim _ _
  have h02 : e 0 = e 2 := Subsingleton.elim _ _
  norm_num [h01,h12,h02]

theorem triangle_two_symbol_lower (e : Fin 3 → Bool) : 1 ≤ loss triangle e := by
  rw [triangle_loss]
  cases h0 : e 0 <;> cases h1 : e 1 <;> cases h2 : e 2 <;> norm_num [h0,h1,h2]

theorem triangle_two_symbol_attained :
    loss triangle (fun y : Fin 3 => decide (y = 2)) = 1 := by
  norm_num [triangle_loss]

theorem triangle_three_symbol_attained : loss triangle (id : Fin 3 → Fin 3) = 0 := by
  norm_num [triangle_loss]

/-- Removing the edge of weight three leaves a two-colorable path. -/
def path (j y : Fin 3) : ℝ := if j = 2 then 0 else triangle j y

theorem path_two_symbol_attained : loss path (fun y : Fin 3 => decide (y = 1)) = 0 := by
  norm_num [loss, positive, path, triangle, Fin.sum_univ_three, Fintype.sum_bool]

/-- A uniform prior and fully revealing fine report realize the weighted margins exactly.
The factor of three converts per-state rewards into joint-weighted margins. -/
theorem realized_margin (g : Fin 3 → Fin 3 → ℝ) :
    margin (FinDist.uniform : FinDist (Fin 3)) FinDist.pure
      (fun j a y => if a then 3 * g j y else 0) = g := by
  funext j y
  fin_cases y <;>
    norm_num [margin, signalPayoff, FinDist.uniform_pmf, FinDist.pure_pmf,
      Fin.sum_univ_three] <;> ring

theorem realized_triangle_loss (e : Fin 3 → M) :
    commonLoss (FinDist.uniform : FinDist (Fin 3)) FinDist.pure
      (fun j a y => if a then 3 * triangle j y else 0) e = loss triangle e := by
  rw [commonLoss_eq_loss, realized_margin]

end MathEconLib.Examples.CommonReport

#print axioms MathEconLib.Decision.CommonReport.positive_nonneg
#print axioms MathEconLib.Decision.CommonReport.loss_nonneg
#print axioms MathEconLib.Decision.CommonReport.positive_pos_iff
#print axioms MathEconLib.Decision.CommonReport.loss_pos_iff
#print axioms MathEconLib.Decision.CommonReport.loss_zero_iff_coloring
#print axioms MathEconLib.Decision.CommonReport.commonLoss_eq_loss
#print axioms MathEconLib.Decision.CommonReport.commonLoss_zero_iff_coloring
#print axioms MathEconLib.Decision.CommonReport.commonLoss_zero_iff_actions
#print axioms MathEconLib.Decision.CommonReport.commonLoss_le_menuLoss
#print axioms MathEconLib.Examples.CommonReport.triangle_loss
#print axioms MathEconLib.Examples.CommonReport.triangle_one_symbol
#print axioms MathEconLib.Examples.CommonReport.triangle_two_symbol_lower
#print axioms MathEconLib.Examples.CommonReport.triangle_two_symbol_attained
#print axioms MathEconLib.Examples.CommonReport.triangle_three_symbol_attained
#print axioms MathEconLib.Examples.CommonReport.path_two_symbol_attained
#print axioms MathEconLib.Examples.CommonReport.realized_margin
#print axioms MathEconLib.Examples.CommonReport.realized_triangle_loss
