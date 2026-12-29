import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Strict-majority score tables and constrained action menus

A finite extension motivated by Yu. I. Zhuravlev and A. F. Mukhamedgaliev,
ZhVMiMF 16 (1976), 1551–1558, §3. Each observable selects one column
common to all classes. The nonnegative factor and menu results below are
modern statements. Zero activation implements abstention.
-/

open Finset MathEconLib.Probability
noncomputable section
namespace MatchedMenu

variable {I C R : Type} [Fintype C] [Fintype R]

/-- A strict majority of total score. -/
def Wins (v : C → ℝ) (c : C) : Prop := ∑ a, v a < 2 * v c

theorem wins_iff [DecidableEq C] (v : C → ℝ) (c : C) :
    Wins v c ↔ ∑ a ∈ univ.erase c, v a < v c := by
  unfold Wins
  rw [← sum_erase_add _ _ (mem_univ c)]
  constructor <;> intro h <;> linarith

theorem unique {v : C → ℝ} (hv : ∀ c, 0 ≤ v c) {c d : C}
    (hc : Wins v c) (hd : Wins v d) : c = d := by
  classical
  by_contra ne
  have h : v d ≤ ∑ a ∈ univ.erase c, v a :=
    single_le_sum (fun a _ => hv a) (mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩)
  have g : v c ≤ ∑ a ∈ univ.erase d, v a :=
    single_le_sum (fun a _ => hv a) (mem_erase.mpr ⟨ne, mem_univ _⟩)
  exact (not_lt_of_ge (g.trans ((wins_iff _ _).mp hd).le)) (h.trans_lt ((wins_iff _ _).mp hc))

/-- A profile per component and arbitrary nonnegative activations per column. -/
def scores (w : R → C → ℝ) (x : I → R → ℝ) (i : I) (c : C) : ℝ :=
  ∑ j, x i j * w j c

theorem component {w : R → C → ℝ} {x : I → R → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    {i : I} {c : C} (h : Wins (scores w x i) c) : ∃ j, Wins (w j) c := by
  by_contra hn
  apply (not_le_of_gt h)
  unfold scores
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt fun g => hn ⟨j, g⟩) (hx i j)

/-- None represents fallback. The equivalence also certifies no unintended winner. -/
def Implements (R : Type) [Fintype R] (f : I → Option C) : Prop :=
  ∃ (w : R → C → ℝ) (x : I → R → ℝ), (∀ j c, 0 ≤ w j c) ∧
    (∀ i j, 0 ≤ x i j) ∧ ∀ i c, f i = some c ↔ Wins (scores w x i) c

/-- The menu may repeat entries. No fee is charged for fallback. -/
def Menu (R : Type) (f : I → Option C) : Prop :=
  ∃ b : R → C, ∀ i c, f i = some c → ∃ j, b j = c

theorem compress [Nonempty C] {f : I → Option C} (h : Implements R f) : Menu R f := by
  classical
  obtain ⟨w,x,hw,hx,hf⟩ := h
  have hb : ∀ j, ∃ d, ∀ c, Wins (w j) c → d = c := by
    intro j
    by_cases he : ∃ c, Wins (w j) c
    · obtain ⟨d,hd⟩ := he
      exact ⟨d, fun _ hc => unique (hw j) hd hc⟩
    · exact ⟨Classical.arbitrary C, fun c hc => (he ⟨c,hc⟩).elim⟩
  choose b hb' using hb
  refine ⟨b, fun i c h => ?_⟩
  obtain ⟨j,hj⟩ := component hx ((hf i c).mp h)
  exact ⟨j, hb' j c hj⟩

theorem realize {f : I → Option C} (h : Menu R f) : Implements R f := by
  classical
  obtain ⟨b,hb⟩ := h
  let w : R → C → ℝ := fun j c => if c = b j then 1 else 0
  let x : I → R → ℝ := fun i j => if f i = some (b j) then 1 else 0
  have hw : ∀ j c, 0 ≤ w j c := by intro j c; unfold w; split <;> simp
  have hx : ∀ i j, 0 ≤ x i j := by intro i j; unfold x; split <;> simp
  refine ⟨w,x,hw,hx,fun i c => ?_⟩
  have zero : ∀ a, f i ≠ some a → scores w x i a = 0 := by
    intro a ha
    refine sum_eq_zero fun j _ => ?_
    by_cases e : a = b j
    · simp [x, ← e, ha]
    · simp [w,e]
  have nn : ∀ a, 0 ≤ scores w x i a :=
    fun a => sum_nonneg fun j _ => mul_nonneg (hx i j) (hw j a)
  rw [wins_iff]
  constructor
  · intro hc
    have hz : ∑ a ∈ univ.erase c, scores w x i a = 0 := by
      refine sum_eq_zero fun a ha => zero a ?_
      rw [hc]
      exact fun e => (mem_erase.mp ha).1 (Option.some.inj e).symm
    rw [hz]
    obtain ⟨j,hj⟩ := hb i c hc
    have pos : 0 < x i j * w j c := by simp [x,w,hj,hc]
    exact pos.trans_le (single_le_sum (f := fun k => x i k * w k c)
      (fun k _ => mul_nonneg (hx i k) (hw k c)) (mem_univ j))
  · intro hc
    by_contra hn
    rw [zero c hn] at hc
    exact (not_lt_of_ge (sum_nonneg fun a _ => nn a)) hc

theorem exact_menu [Nonempty C] (f : I → Option C) : Implements R f ↔ Menu R f :=
  ⟨compress, realize⟩

end MatchedMenu
