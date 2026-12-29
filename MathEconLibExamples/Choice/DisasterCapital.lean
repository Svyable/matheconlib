/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.DisasterCoverage
public import MathEconLibExamples.Choice.NoHarmService
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Earmarks conditional on regional disasters

The disaster events may overlap. A fixed allocation must meet each conditional
service target under every admissible law. National joint coverage and
preservation of existing regional service are separate constraints.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DisasterCapital

open MathEconLib.Probability StockChance RegionalReserve EquitableReserve
open NoHarmReserve NoHarmService DisasterCoverage

variable {I Ω : Type*} [Fintype Ω]
variable (c : I → Ω → ℝ) (p : FinDist Ω) (D : I → Set Ω) (δ : ℝ) (r : I → ℝ)

/-- Amounts protecting a region conditional on its own disaster event. -/
def amounts (i : I) : Set ℝ :=
  {a | 0 ≤ a ∧ service p (D i) {w | c i w ≤ a} δ (r i)}

/-- Nominal test on the finite bill grid. -/
def candidates (i : I) : Set ℝ :=
  {a | a ∈ grid c i ∧ 0 ≤ a ∧ ((∀ w ∈ D i, c i w ≤ a) ∨
    r i * mass p (D i) + δ ≤ mass p (D i ∩ {w | c i w ≤ a}))}

variable {δ : ℝ} {i : I} {a b : ℝ}

theorem extend (ha : a ∈ amounts c p D δ r i) (hb : 0 ≤ b)
    (h : ∀ w, c i w ≤ a → c i w ≤ b) : b ∈ amounts c p D δ r i := by
  refine ⟨hb, fun q hq => (ha.2 q hq).trans (q.expect_mono _ _ ?_)⟩
  intro w
  unfold score
  split
  · rename_i hw
    exact le_of_eq (ite_eq_left (show w ∈ D i ∩ {w | c i w ≤ b} from
      ⟨hw.1, h w hw.2⟩)).symm
  · split <;> simp

theorem upward (ha : a ∈ amounts c p D δ r i) (hab : a ≤ b) :
    b ∈ amounts c p D δ r i :=
  extend c p D r ha (ha.1.trans hab) (fun _ hw => hw.trans hab)

/-- The smallest passing grid point minimizes over all real earmarks. -/
theorem floor_exists (hd : 0 ≤ δ) (hr : ∀ j, 0 < r j) (hu : ∀ j, r j ≤ 1) (j : I) :
    ∃ f, IsLeast (candidates c p D δ r j) f ∧ IsLeast (amounts c p D δ r j) f := by
  have he (z : ℝ) : z ∈ candidates c p D δ r j ↔
      z ∈ grid c j ∧ z ∈ amounts c p D δ r j := by
    simp only [candidates, amounts, Set.mem_ofPred_eq, exact_test p _ _ hd (hr j) (hu j)]
    rfl
  let S := grid c j
  have hz : 0 ∈ S := by simp [S, grid]
  have hn : S.Nonempty := ⟨_, hz⟩
  have hm : S.max' hn ∈ candidates c p D δ r j :=
    ⟨S.max'_mem hn, Finset.le_max' _ _ hz, Or.inl fun w _ =>
      Finset.le_max' S _ (by simp [S, grid])⟩
  obtain ⟨f, hf⟩ := attained ⟨_, hm⟩ (S.finite_toSet.subset fun _ h => h.1)
  refine ⟨f, hf, (he f |>.mp hf.1).2, ?_⟩
  intro z ha
  obtain ⟨v, hv, h0, hl, h⟩ := round_down c j ha.1
  exact (hf.2 ((he v).mpr ⟨hv, extend c p D r ha h0 h⟩)).trans hl

variable [Fintype I] {t : ℝ} {f x : I → ℝ}

/-- Budgets that meet regional conditional targets and national joint reliability. -/
def budgets (δ t : ℝ) : Set ℝ :=
  {b | ∃ y, joint c p δ t y ∧ (∀ j, y j ∈ amounts c p D δ r j) ∧ (∑ j, y j) ≤ b}

/-- The exact minimum is attained by raising a finite national plan to the floors. -/
theorem national (ht : t ≤ 1) (hf : ∀ j, IsLeast (amounts c p D δ r j) (f j)) :
    ∃ m, IsLeast (budgets c p D r δ t) m ∧
      IsLeast ((fun y : I → ℝ => ∑ j, max (y j) (f j)) '' plans c p δ t) m := by
  let pay := fun y : I → ℝ => ∑ j, max (y j) (f j)
  obtain ⟨m, hm⟩ := attained ((plans_nonempty c p ht (δ := δ)).image pay)
    ((plans_finite c p).image pay)
  obtain ⟨y, hy, rfl⟩ := hm.1
  refine ⟨_, ⟨⟨fun j => max (y j) (f j), joint_mono c p hy.1 (fun _ => le_max_left _ _),
    fun j => upward c p D r (hf j).1 (le_max_right _ _), le_rfl⟩, ?_⟩, hm⟩
  rintro b ⟨v, hv, ha, hb⟩
  obtain ⟨z, hz, hl⟩ := reduce c p hv
  exact (hm.2 ⟨z, hz, rfl⟩).trans ((Finset.sum_le_sum fun j _ =>
    max_le (hl j) ((hf j).2 (ha j))).trans hb)

/-- A zero national target leaves exactly the sum of the regional floors. -/
theorem regional (hf : ∀ j, IsLeast (amounts c p D δ r j) (f j)) :
    IsLeast (budgets c p D r δ 0) (∑ j, f j) := by
  refine ⟨⟨f, ⟨fun j => (hf j).1.1, Set.mem_univ _, fun q _ =>
    (chance_bounds _ _ _).1⟩, fun j => (hf j).1, le_rfl⟩, ?_⟩
  rintro b ⟨v, _, ha, hb⟩
  exact (Finset.sum_le_sum fun j _ => (hf j).2 (ha j)).trans hb

/-- Preserve every regional service probability under each common law. -/
def protectedFunds (δ t : ℝ) (old : I → ℝ) : Set ℝ :=
  {b | ∃ y, joint c p δ t y ∧ protects c p δ old y ∧
    (∀ j, y j ∈ amounts c p D δ r j) ∧ (∑ j, y j) ≤ b}

/-- At positive radius the old service commitment combines with the new
conditional floor by a maximum. The old plan already meets the national target. -/
theorem no_harm (hd : 0 < δ) (hr : ∀ j, 0 < r j) (hu : ∀ j, r j ≤ 1)
    (hx : joint c p δ t x) :
    ∃ h f : I → ℝ, (∀ j, IsLeast (retained c x j) (h j)) ∧
      (∀ j, IsLeast (candidates c p D δ r j) (f j)) ∧
      IsLeast (protectedFunds c p D r δ t x) (∑ j, max (h j) (f j)) := by
  choose h hh using retained_least c hx.1
  choose f hf using floor_exists c p D r hd.le hr hu
  have hp : preserves c x (fun j => max (h j) (f j)) :=
    fun j w hw => ((hh j).1.1.2 w hw).trans (le_max_left _ _)
  refine ⟨h, f, fun j => (hh j).1, fun j => (hf j).1,
    ⟨_, keep_joint c p hx (fun j => (hh j).1.1.1.trans (le_max_left _ _)) hp,
      of_preserves c p hp, fun j => upward c p D r (hf j).2.1 (le_max_right _ _), le_rfl⟩, ?_⟩
  rintro b ⟨v, hv, hk, ha, hb⟩
  have hs := (protects_iff c p hd).mp hk
  exact (Finset.sum_le_sum fun j _ =>
    max_le ((hh j).1.2 ⟨hv.1 j, hs j⟩) ((hf j).2.2 (ha j))).trans hb

/-- Three states with masses 3/4 (calm), 3/16 (moderate) and 1/16 (severe). -/
def weather : FinDist (Fin 3) :=
  ⟨fun w => if w = 0 then 3 / 4 else if w = 1 then 3 / 16 else 1 / 16,
    fun _ => by dsimp only; split <;> norm_num; split <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

/-- One region, with bills zero, one and four. -/
def loss (_ : Unit) (w : Fin 3) : ℝ := if w = 0 then 0 else if w = 1 then 1 else 4

/-- Ignore calm periods when measuring service. -/
def disaster (_ : Unit) : Set (Fin 3) := {w | w ≠ 0}

theorem weather_mass (z : ℝ) :
    mass weather (disaster ()) = 1 / 4 ∧
    mass weather (disaster () ∩ {w | loss () w ≤ z}) =
      (if 1 ≤ z then 3 / 16 else 0) + (if 4 ≤ z then 1 / 16 else 0) := by
  have hm (w : Fin 3) : weather.pmf w =
      if w = 0 then 3 / 4 else if w = 1 then 3 / 16 else 1 / 16 := rfl
  simp only [mass, chance, FinDist.expect, Fin.sum_univ_succ, hm, smul_eq_mul]
  by_cases h : 1 ≤ z <;> by_cases k : 4 ≤ z <;>
    norm_num [score, disaster, loss, h, k]

/-- One suffices nominally. A radius of 1/16 raises the 75 percent conditional
minimum to four, although one still meets the unconditional requirement. -/
theorem rare_shock :
    IsLeast (amounts loss weather disaster 0 (fun _ => 3 / 4) ()) 1 ∧
    IsLeast (amounts loss weather disaster (1 / 16) (fun _ => 3 / 4) ()) 4 ∧
    (1 : ℝ) ∈ localFunds loss weather (1 / 16) (fun _ => 3 / 4) () := by
  have test (z d : ℝ) (hd : 0 ≤ d) :
      z ∈ amounts loss weather disaster d (fun _ => 3 / 4) () ↔
      0 ≤ z ∧ (4 ≤ z ∨ 3 / 4 * (1 / 4) + d ≤
        (if 1 ≤ z then 3 / 16 else 0) + (if 4 ≤ z then 1 / 16 else 0)) := by
    have hall : disaster () ⊆ {w | loss () w ≤ z} ↔ 4 ≤ z := by
      constructor
      · intro h
        have he : loss () 2 ≤ z := h (show (2 : Fin 3) ∈ disaster () by norm_num [disaster])
        simpa [loss] using he
      · intro h w _
        change loss () w ≤ z
        unfold loss
        split <;> first | linarith | split <;> linarith
    simp only [amounts, Set.mem_ofPred_eq, exact_test _ _ _ hd (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num), hall, (weather_mass z).1, (weather_mass z).2]
  refine ⟨⟨(test 1 0 le_rfl).mpr (by norm_num), ?_⟩,
    ⟨(test 4 _ (by norm_num)).mpr (by norm_num), ?_⟩, ?_⟩
  · intro z hz
    have h := (test z 0 le_rfl).mp hz
    by_contra! hl
    have hk : z < 4 := by linarith
    norm_num [hl.not_ge, hk.not_ge] at h
  · intro z hz
    have h := (test z _ (by norm_num)).mp hz
    by_contra! hl
    by_cases hk : 1 ≤ z <;> norm_num [hl.not_ge, hk] at h
  · apply (robust_iff _ _ _ (by norm_num) (by norm_num) (by norm_num)).mpr
    refine ⟨by norm_num, Or.inr ?_⟩
    have hm (w : Fin 3) : weather.pmf w =
        if w = 0 then 3 / 4 else if w = 1 then 3 / 16 else 1 / 16 := rfl
    simp only [chance, FinDist.expect, Fin.sum_univ_succ, hm, smul_eq_mul]
    norm_num [score, loss]

end MathEconLib.Examples.DisasterCapital
