/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.EquitableReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exact cost of preserving regional service

Keep every previously covered bill covered, including in nominally null states.
An incumbent can release spending above its largest covered bill. All choices
are made before observing the state. Regional floors use unconditional service.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.NoHarmReserve

open MathEconLib.Probability StockChance EquitableReserve RegionalReserve

variable {I Ω : Type*} [Fintype I] [Fintype Ω]
variable (c : I → Ω → ℝ) (p : FinDist Ω) (δ t : ℝ) (r : I → ℝ) (x y : I → ℝ)

/-- Every old success must survive in the same state and region. -/
def preserves : Prop := ∀ i w, c i w ≤ x i → c i w ≤ y i

/-- Budgets supporting the incumbent's service and the new standards. -/
def feasible : Set ℝ :=
  {b | ∃ v, joint c p δ t v ∧ preserves c x v ∧
    (∀ i, v i ∈ localFunds c p δ r i) ∧ (∑ i, v i) ≤ b}

/-- An incumbent's effective commitment is the highest covered bill or zero. -/
def retained (i : I) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ w, c i w ≤ x i → c i w ≤ a}

variable {δ t : ℝ} {x y : I → ℝ}

omit [Fintype I] [Fintype Ω] in
theorem retained_least [Finite Ω] (hx : ∀ i, 0 ≤ x i) (i : I) :
    ∃ h, IsLeast (retained c x i) h ∧ h ≤ x i := by
  let := Fintype.ofFinite Ω
  obtain ⟨z, hz, h0, hl, he⟩ := round_down c i (hx i)
  refine ⟨z, ⟨⟨h0, he⟩, ?_⟩, hl⟩
  intro a ha
  rcases Finset.mem_insert.mp hz with h | h
  · rw [h]
    exact ha.1
  · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
    exact hw ▸ ha.2 w (hw.le.trans hl)

omit [Fintype I] in
theorem keep_joint (hx : joint c p δ t x) (hy : ∀ i, 0 ≤ y i) (h : preserves c x y) :
    joint c p δ t y := by
  refine ⟨hy, Set.mem_univ _, fun q hq =>
    (hx.2.2 q hq).trans (q.expect_mono _ _ ?_)⟩
  intro w
  unfold score
  split
  · rename_i hw
    have he : ∀ i, c i w ≤ y i := fun i => h i w (hw i)
    simp [he]
  · split <;> simp

/-- The coordinatewise maximum is feasible and is dominated by every
feasible allocation, so the optimum is attained without a search over plans. -/
theorem least {h f : I → ℝ} (hx : joint c p δ t x)
    (hh : ∀ i, IsLeast (retained c x i) (h i))
    (hf : ∀ i, IsLeast (localFunds c p δ r i) (f i)) :
    IsLeast (feasible c p δ t r x) (∑ i, max (h i) (f i)) := by
  have hp : preserves c x (fun i => max (h i) (f i)) :=
    fun i w hw => ((hh i).1.2 w hw).trans (le_max_left _ _)
  refine ⟨⟨_, keep_joint c p hx (fun i => (hh i).1.1.trans (le_max_left _ _)) hp,
    hp, fun i => local_mono c p r (hf i).1 (le_max_right _ _), le_rfl⟩, ?_⟩
  rintro b ⟨v, hv, hk, hr, hb⟩
  exact (Finset.sum_le_sum fun i _ =>
    max_le ((hh i).2 ⟨hv.1 i, hk i⟩) ((hf i).2 (hr i))).trans hb

/-- For any incumbent the new money needed is the positive part of total
shortfalls above retained service less all released slack. -/
theorem additional (hx : joint c p δ t x) (hr : ∀ i, r i ≤ 1) :
    ∃ h f : I → ℝ, (∀ i, IsLeast (retained c x i) (h i) ∧ h i ≤ x i) ∧
      (∀ i, IsLeast (localFunds c p δ r i) (f i)) ∧
      IsLeast (feasible c p δ t r x) (∑ i, max (h i) (f i)) ∧
      IsLeast {d : ℝ | 0 ≤ d ∧ (∑ i, x i) + d ∈ feasible c p δ t r x}
        (max 0 ((∑ i, max 0 (f i - h i)) - ∑ i, (x i - h i))) := by
  choose h hh using retained_least c hx.1
  choose f hf using local_attained c p r hr (δ := δ)
  have hm := least c p r hx (fun i => (hh i).1) hf
  refine ⟨h, f, hh, hf, hm, ?_⟩
  have eqn : (∑ i, max 0 (f i - h i)) - (∑ i, (x i - h i)) =
      (∑ i, max (h i) (f i)) - ∑ i, x i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_sub_eq_add_sub, add_comm (max _ _), add_max, add_zero, add_sub_cancel]
  rw [eqn]
  constructor
  · obtain ⟨v, hv, hp, hl, hb⟩ := hm.1
    exact ⟨le_max_left _ _, v, hv, hp, hl, hb.trans (by
      linarith [le_max_right (0 : ℝ) ((∑ i, max (h i) (f i)) - ∑ i, x i)])⟩
  · rintro d ⟨hd, he⟩
    exact max_le hd (by linarith [hm.2 he])

/-- If the incumbent minimizes national expenditure, it contains no
releasable slack. Every local shortfall must be funded in full. -/
theorem efficient (hx : joint c p δ t x) (hr : ∀ i, r i ≤ 1)
    (ha : IsLeast (fixedFunds c p δ t) (∑ i, x i)) :
    ∃ f : I → ℝ, (∀ i, IsLeast (localFunds c p δ r i) (f i)) ∧
      IsLeast (feasible c p δ t r x) ((∑ i, x i) + ∑ i, max 0 (f i - x i)) := by
  obtain ⟨h, f, hh, hf, hm, _⟩ := additional c p r hx hr
  have hj := keep_joint c p hx (y := h) (fun i => (hh i).1.1.1) (fun i => (hh i).1.1.2)
  have hl := ha.2 ((fixed_iff c p).mpr ⟨h, hj, le_rfl⟩)
  have he : h = x := by
    funext i
    refine le_antisymm (hh i).2 (le_of_not_gt fun hi => ?_)
    exact hl.not_gt (Finset.sum_lt_sum (fun j _ => (hh j).2) ⟨i, Finset.mem_univ i, hi⟩)
  subst h
  refine ⟨f, hf, ?_⟩
  rw [← Finset.sum_add_distrib]
  simpa only [add_max, add_zero, add_sub_cancel] using hm

/-- The no-harm premium over reoptimized equity is bounded by the entire
incumbent budget. An efficient incumbent therefore costs at most a factor two. -/
theorem bound {e n : ℝ} (hx : joint c p δ t x)
    (ha : IsLeast (fixedFunds c p δ t) (∑ i, x i))
    (he : IsLeast (equitable c p δ t r) e)
    (hn : IsLeast (feasible c p δ t r x) n) :
    e ≤ n ∧ n - e ≤ ∑ i, x i ∧ n ≤ 2 * e := by
  obtain ⟨v, hv, hr, hb⟩ := he.1
  obtain ⟨w, hw, _, hwr, hwb⟩ := hn.1
  have hle := ha.2 ((fixed_iff c p).mpr ⟨v, hv, hb⟩)
  have hu : n ≤ (∑ i, x i) + e := by
    refine hn.2 ⟨fun i => x i + v i,
      joint_mono c p hx (fun i => le_add_of_nonneg_right (hv.1 i)),
      fun i _ h => h.trans (le_add_of_nonneg_right (hv.1 i)),
      fun i => local_mono c p r (hr i) (le_add_of_nonneg_left (hx.1 i)), ?_⟩
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl hb
  exact ⟨he.2 ⟨w, hw, hwr, hwb⟩, by linarith, by linarith⟩

open EquitableReserve.Example TwoStocks

/-- In the switching example, unrestricted equity costs two. Preserving
the cheap region's previous service forces exactly three. -/
theorem switch_price :
    IsLeast (equitable bill adverse (1 / 8) (3 / 8) target) 2 ∧
    IsLeast (feasible bill adverse (1 / 8) (3 / 8) target
      (fun i => if i then 0 else 1)) 3 := by
  refine ⟨switch.2.1, ⟨⟨fun i => if i then 2 else 1,
    (joint_iff _).mpr (by norm_num [Bool.forall_bool]), ?_,
    (floor_iff _).mpr (by norm_num), by norm_num⟩, ?_⟩⟩
  · intro i w _
    cases i <;> cases w <;> norm_num [bill]
  · rintro b ⟨v, _, hp, hr, hb⟩
    have h : 1 ≤ v false := by simpa [bill] using hp false false (by norm_num [bill])
    exact (switch.2.2 v h hr).trans hb

end MathEconLib.Examples.NoHarmReserve
