/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.NoHarmReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# No harm under every admissible law

Compare old and new service under the same law, for every law in the TV ball.
With deterministic scalar earmarks and positive radius this preserves every
previously covered bill. A two-region switch attains the factor two.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.NoHarmService

open MathEconLib.Probability StockChance RegionalReserve EquitableReserve NoHarmReserve

variable {I Ω : Type*} [Fintype Ω] (c : I → Ω → ℝ) (p : FinDist Ω)
variable (δ : ℝ) (x y : I → ℝ)

/-- Compare probabilities law by law. Comparing two worst-case values alone
would not impose this requirement. -/
def protects : Prop :=
  ∀ i, ∀ q : FinDist Ω, p.tv q ≤ δ →
    chance (fun a w => c i w ≤ a) q (x i) ≤ chance (fun a w => c i w ≤ a) q (y i)

variable {δ : ℝ} {x y : I → ℝ}

theorem of_preserves (h : preserves c x y) : protects c p δ x y := by
  intro i q _
  apply q.expect_mono
  intro w
  unfold score
  split
  · rename_i hw
    simp [h i w hw]
  · split <;> simp

/-- Nested bill events turn any lost success into a probability decrease
for some law, even if the lost scenario has zero nominal mass. -/
theorem protects_iff (hd : 0 < δ) : protects c p δ x y ↔ preserves c x y := by
  refine ⟨?_, of_preserves c p⟩
  intro h i
  by_cases hxy : x i ≤ y i
  · exact fun _ hw => hw.trans hxy
  let E := fun (_ : ℝ) (w : Ω) => c i w ≤ x i → c i w ≤ y i
  let A := fun (a : ℝ) (w : Ω) => c i w ≤ a
  have hall : 0 ∈ robust E Set.univ p δ 1 := by
    refine ⟨Set.mem_univ _, fun q hq => ?_⟩
    have eqn : score E 0 = fun w => (1 : ℝ) - (score A (x i) w - score A (y i) w) := by
      funext w
      by_cases hx : c i w ≤ x i
      · by_cases hy : c i w ≤ y i <;> simp [score, E, A, hx, hy]
      · have hy : ¬ c i w ≤ y i := fun hh => hx (hh.trans (le_of_not_ge hxy))
        simp [score, E, A, hx, hy]
    have hh : q.expect (score A (x i)) ≤ q.expect (score A (y i)) := h i q hq
    rw [chance, eqn, FinDist.expect_sub, FinDist.expect_const, FinDist.expect_sub]
    linarith
  rw [robust_above_one _ _ _ hd.le zero_lt_one le_rfl (by linarith)] at hall
  exact hall.2

open TwoStocks

/-- At radius zero a loss solely in an impossible state is invisible. -/
theorem null_loss :
    protects (fun (_ : Unit) (w : Bool) => if w then 0 else 1) favorable 0
      (fun _ => 1) (fun _ => 0) ∧
    ¬ preserves (fun (_ : Unit) (w : Bool) => if w then 0 else 1)
      (fun _ => 1) (fun _ => 0) := by
  constructor
  · intro i q hq
    refine (chance_bounds _ _ _).2.trans (safe _ favorable q hq ?_)
    simp only [chance, favorable, FinDist.expect, law_mass, smul_eq_mul]
    norm_num [score]
  · intro h
    have hh := h () false (by norm_num)
    norm_num at hh

/-- Unit shocks with a positive TV margin. Either region alone suffices
for national coverage. -/
theorem either_region (v : Bool → ℝ) :
    joint shock adverse (1 / 8) (3 / 8) v ↔
      (∀ i, 0 ≤ v i) ∧ (1 ≤ v false ∨ 1 ≤ v true) := by
  unfold joint
  rw [robust_eq_shift _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  refine and_congr_right fun h => ?_
  have hf := h false
  have ht := h true
  simp only [eligible, chance, FinDist.expect, adverse, law_mass, smul_eq_mul]
  by_cases h₁ : 1 ≤ v false <;> by_cases h₂ : 1 ≤ v true <;>
    norm_num [score, shock, Bool.forall_bool, hf, ht, h₁, h₂]

/-- The high-priority region requires certainty. -/
theorem priority (v : Bool → ℝ) :
    (∀ i, v i ∈ localFunds shock adverse (1 / 8) Example.target i) ↔
      0 ≤ v false ∧ 1 ≤ v true := by
  rw [Bool.forall_bool]
  unfold localFunds
  simp only [Example.target, Bool.false_eq_true, ↓reduceIte]
  rw [robust_nonpos _ _ _ le_rfl,
    robust_above_one _ _ _ (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [Bool.forall_bool, shock]
  intros; linarith

/-- Existing earmarks serve the other region. -/
def old (i : Bool) : ℝ := if i then 0 else 1

/-- An efficient incumbent and the unconstrained equity optimum each cost
one. Preserving prior service doubles required capital. -/
theorem sharp_two :
    joint shock adverse (1 / 8) (3 / 8) old ∧
    IsLeast (fixedFunds shock adverse (1 / 8) (3 / 8)) (∑ i, old i) ∧
    IsLeast (equitable shock adverse (1 / 8) (3 / 8) Example.target) 1 ∧
    IsLeast (feasible shock adverse (1 / 8) (3 / 8) Example.target old) 2 := by
  have hj := (either_region old).mpr (by norm_num [old, Bool.forall_bool])
  have ha : IsLeast (fixedFunds shock adverse (1 / 8) (3 / 8)) 1 := by
    refine ⟨(fixed_iff _ _).mpr ⟨old, hj, by norm_num [old]⟩, ?_⟩
    intro b hb
    obtain ⟨v, hv, hl⟩ := (fixed_iff _ _).mp hb
    rw [Fintype.sum_bool] at hl
    obtain ⟨hn, h₁ | h₂⟩ := (either_region v).mp hv <;> linarith [hn true, hn false]
  refine ⟨hj, by simpa [old] using ha, ⟨⟨fun i => if i then 1 else 0,
    (either_region _).mpr (by norm_num [Bool.forall_bool]),
    (priority _).mpr (by norm_num), by norm_num⟩, ?_⟩,
    ⟨⟨fun _ => 1, (either_region _).mpr (by norm_num),
      ?_, (priority _).mpr (by norm_num), by norm_num⟩, ?_⟩⟩
  · rintro b ⟨v, hv, _, hb⟩
    exact ha.2 ((fixed_iff _ _).mpr ⟨v, hv, hb⟩)
  · intro i w _
    unfold shock
    split <;> norm_num
  · rintro b ⟨v, _, hp, hr, hb⟩
    have hf : 1 ≤ v false := by simpa [shock] using hp false false (by norm_num [shock, old])
    rw [Fintype.sum_bool] at hb
    linarith [((priority v).mp hr).2]

end MathEconLib.Examples.NoHarmService
