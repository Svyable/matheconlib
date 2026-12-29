/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.RegionalReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The capital cost of regional protection

Apply the same TV ambiguity set to the joint coverage test and each regional
bill. A single earmark vector must pass them all. Regional targets are
unconditional service probabilities, including states with zero demand.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.EquitableReserve

open MathEconLib.Probability StockChance RegionalReserve

variable {I Ω : Type*} [Fintype I] [Fintype Ω]
variable (c : I → Ω → ℝ) (p : FinDist Ω) (δ t : ℝ) (r : I → ℝ)

/-- A single region's robust service requirement. -/
def localFunds (i : I) : Set ℝ :=
  robust (fun b w => c i w ≤ b) (Set.Ici 0) p δ (r i)

/-- Nonnegative earmarks with simultaneous coverage at the national target. -/
def joint (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    (0 : ℝ) ∈ robust (fun _ w => ∀ i, c i w ≤ x i) Set.univ p δ t

/-- The national and regional constraints use the same vector. -/
def equitable : Set ℝ :=
  {b | ∃ x, joint c p δ t x ∧ (∀ i, x i ∈ localFunds c p δ r i) ∧ (∑ i, x i) ≤ b}

variable {δ t : ℝ} {x y : I → ℝ} {b : ℝ}

omit [Fintype I] in
theorem joint_mono (hx : joint c p δ t x) (h : ∀ i, x i ≤ y i) :
    joint c p δ t y := by
  refine ⟨fun i => (hx.1 i).trans (h i), Set.mem_univ _, fun q hq =>
    (hx.2.2 q hq).trans (q.expect_mono _ _ ?_)⟩
  intro w
  unfold score
  split
  · rename_i hw
    have he : ∀ i, c i w ≤ y i := fun i => (hw i).trans (h i)
    simp [he]
  · split <;> simp

omit [Fintype I] in
theorem local_mono {i : I} {a : ℝ} (ha : a ∈ localFunds c p δ r i) (h : a ≤ b) :
    b ∈ localFunds c p δ r i :=
  ⟨le_trans ha.1 h, fun q hq => (ha.2 q hq).trans
    (chance_mono (fun z w => c i w ≤ z) q (fun hz _ hw => hw.trans hz) h)⟩

theorem fixed_iff : b ∈ fixedFunds c p δ t ↔ ∃ x, joint c p δ t x ∧ (∑ i, x i) ≤ b := by
  constructor
  · rintro ⟨x, hx, hb, _, h⟩
    exact ⟨x, ⟨hx, Set.mem_univ _, h⟩, hb⟩
  · rintro ⟨x, hx, hb⟩
    exact ⟨x, hx.1, hb, (Finset.sum_nonneg fun i _ => hx.1 i).trans hb, hx.2.2⟩

/-- The finite grid includes zero and every realized bill. -/
def grid (i : I) : Finset ℝ := insert 0 (Finset.univ.image (c i))

omit [Fintype I] in
theorem round_down (i : I) {a : ℝ} (ha : 0 ≤ a) :
    ∃ z ∈ grid c i, 0 ≤ z ∧ z ≤ a ∧ ∀ w, c i w ≤ a → c i w ≤ z := by
  let S := (grid c i).filter (· ≤ a)
  have h : 0 ∈ S := Finset.mem_filter.mpr ⟨by simp [grid], ha⟩
  have hn : S.Nonempty := ⟨_, h⟩
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp (S.max'_mem hn)
  exact ⟨_, hm, Finset.le_max' S _ h, hl, fun w hw =>
    Finset.le_max' S _ (Finset.mem_filter.mpr ⟨by simp [grid], hw⟩)⟩

omit [Fintype I] in
theorem local_attained (hr : ∀ i, r i ≤ 1) (i : I) :
    ∃ f, IsLeast (localFunds c p δ r i) f := by
  let S := grid c i
  have h : 0 ∈ S := by simp [S, grid]
  have hn : S.Nonempty := ⟨_, h⟩
  have hm : S.max' hn ∈ localFunds c p δ r i := by
    refine ⟨Finset.le_max' S _ h, fun q _ => ?_⟩
    have he : score (fun z w => c i w ≤ z) (S.max' hn) = fun _ => 1 := by
      refine funext fun w => ite_eq_left (Finset.le_max' S _ ?_)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    rw [chance, he, FinDist.expect_const]
    exact hr i
  obtain ⟨f, hf⟩ := attained (S := (↑S : Set ℝ) ∩ localFunds c p δ r i)
    ⟨_, S.max'_mem hn, hm⟩ (S.finite_toSet.subset Set.inter_subset_left)
  refine ⟨f, hf.1.2, ?_⟩
  intro a ha
  obtain ⟨z, hz, h0, hl, he⟩ := round_down c i ha.1
  refine le_trans (hf.2 ⟨hz, h0, fun q hq =>
    (ha.2 q hq).trans (q.expect_mono _ _ ?_)⟩) hl
  intro w
  unfold score
  split
  · rename_i hw
    simp [he w hw]
  · split <;> simp

/-- Finite search space independent of the equity targets. -/
def plans (δ t : ℝ) : Set (I → ℝ) := {x | joint c p δ t x ∧ ∀ i, x i ∈ grid c i}

omit [Fintype I] in
theorem plans_finite [Finite I] : (plans c p δ t).Finite := by
  classical
  have h := Set.Finite.pi (κ := fun _ : I => ℝ)
    (t := fun i => (↑(grid c i) : Set ℝ)) (fun i => (grid c i).finite_toSet)
  exact h.subset fun _ hx i _ => hx.2 i

omit [Fintype I] in
theorem plans_nonempty (ht : t ≤ 1) : (plans c p δ t).Nonempty := by
  have hz (i : I) : 0 ∈ grid c i := by simp [grid]
  let x := fun i => (grid c i).max' ⟨_, hz i⟩
  refine ⟨x, ⟨fun i => Finset.le_max' _ _ (hz i), Set.mem_univ _, fun q _ => ?_⟩,
    fun i => Finset.max'_mem _ _⟩
  have he : score (fun _ w => ∀ i, c i w ≤ x i) 0 = fun _ => 1 := by
    refine funext fun w => ite_eq_left fun i => Finset.le_max' _ _ ?_
    simp [grid]
  rwa [chance, he, FinDist.expect_const]

omit [Fintype I] in
theorem reduce (hx : joint c p δ t x) :
    ∃ y ∈ plans c p δ t, ∀ i, y i ≤ x i := by
  choose y hy h0 hl he using fun i => round_down c i (hx.1 i)
  refine ⟨y, ⟨⟨h0, Set.mem_univ _, fun q hq =>
    (hx.2.2 q hq).trans (q.expect_mono _ _ ?_)⟩, hy⟩, hl⟩
  intro w
  unfold score
  split
  · rename_i hw
    have h : ∀ i, c i w ≤ y i := fun i => he i w (hw i)
    simp [h]
  · split <;> simp

/-- Project a joint plan onto the regional floors, keeping all joint successes. -/
theorem equitable_iff {f : I → ℝ} (hf : ∀ i, IsLeast (localFunds c p δ r i) (f i)) :
    b ∈ equitable c p δ t r ↔
      ∃ x ∈ plans c p δ t, (∑ i, max (x i) (f i)) ≤ b := by
  constructor
  · rintro ⟨x, hx, hr, hb⟩
    obtain ⟨y, hy, hl⟩ := reduce c p hx
    exact ⟨y, hy, (Finset.sum_le_sum fun i _ => max_le (hl i) ((hf i).2 (hr i))).trans hb⟩
  · rintro ⟨x, hx, hb⟩
    exact ⟨fun i => max (x i) (f i), joint_mono c p hx.1 (fun _ => le_max_left _ _),
      fun i => local_mono c p r (hf i).1 (le_max_right _ _), hb⟩

theorem baseline (ht : t ≤ 1) : ∃ a, IsLeast (fixedFunds c p δ t) a := by
  let pay := fun x : I → ℝ => ∑ i, x i
  obtain ⟨a, ⟨x, hx, rfl⟩, ha⟩ := attained
    ((plans_nonempty c p ht (δ := δ)).image pay) ((plans_finite c p).image pay)
  refine ⟨_, (fixed_iff c p).mpr ⟨x, hx.1, le_rfl⟩, ?_⟩
  intro b hb
  obtain ⟨y, hy, hl⟩ := (fixed_iff c p).mp hb
  obtain ⟨z, hz, h⟩ := reduce c p hy
  exact (ha ⟨z, hz, rfl⟩).trans ((Finset.sum_le_sum fun i _ => h i).trans hl)

/-- Extra capital equals the minimum over joint plans of the cost above
baseline plus the remaining regional shortfalls. Both minima are attained. -/
theorem premium (ht : t ≤ 1) (hr : ∀ i, r i ≤ 1) :
    ∃ (f : I → ℝ) (a e : ℝ), (∀ i, IsLeast (localFunds c p δ r i) (f i)) ∧
      IsLeast (fixedFunds c p δ t) a ∧ IsLeast (equitable c p δ t r) e ∧ a ≤ e ∧
      IsLeast ((fun x : I → ℝ => (∑ i, x i) - a + ∑ i, max 0 (f i - x i)) ''
        plans c p δ t) (e - a) := by
  choose f hf using local_attained c p r hr (δ := δ)
  obtain ⟨a, ha⟩ := baseline c p ht (δ := δ)
  let pay := fun x : I → ℝ => ∑ i, max (x i) (f i)
  obtain ⟨e, he, hl⟩ := attained
    ((plans_nonempty c p ht (δ := δ)).image pay) ((plans_finite c p).image pay)
  obtain ⟨x, hx, rfl⟩ := he
  have eqn (y : I → ℝ) :
      (∑ i, y i) - a + ∑ i, max 0 (f i - y i) = pay y - a := by
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_max, add_zero, add_sub_cancel]
  refine ⟨f, a, pay x, hf, ha, ⟨(equitable_iff c p r hf).mpr ⟨x, hx, le_rfl⟩, ?_⟩,
    ha.2 ((fixed_iff c p).mpr ⟨x, hx.1, Finset.sum_le_sum fun _ _ => le_max_left _ _⟩),
    ⟨x, hx, eqn x⟩, ?_⟩
  · intro b hb
    obtain ⟨y, hy, h⟩ := (equitable_iff c p r hf).mp hb
    exact (hl ⟨y, hy, rfl⟩).trans h
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [eqn y]
    exact sub_le_sub (hl ⟨y, hy, rfl⟩) le_rfl

namespace Example

/-- Exactly one region needs aid, costing one or two depending on the region. -/
def bill (i w : Bool) : ℝ := if i = w then (if i then 2 else 1) else 0

/-- Require certainty only for the high-cost region. -/
def target (i : Bool) : ℝ := if i then 1 else 0

open TwoStocks

theorem joint_iff (v : Bool → ℝ) :
    joint bill adverse (1 / 8) (3 / 8) v ↔
      (∀ i, 0 ≤ v i) ∧ (1 ≤ v false ∨ 2 ≤ v true) := by
  unfold joint
  rw [robust_eq_shift _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  refine and_congr_right fun h => ?_
  have hf := h false
  have ht := h true
  simp only [eligible, chance, FinDist.expect, adverse, law_mass, smul_eq_mul]
  by_cases h₁ : 1 ≤ v false <;> by_cases h₂ : 2 ≤ v true <;>
    norm_num [score, bill, Bool.forall_bool,
      hf, ht, h₁, h₂]

theorem floor_iff (v : Bool → ℝ) :
    (∀ i, v i ∈ localFunds bill adverse (1 / 8) target i) ↔
      0 ≤ v false ∧ 2 ≤ v true := by
  rw [Bool.forall_bool]
  unfold localFunds
  simp only [target, Bool.false_eq_true, ↓reduceIte]
  rw [robust_nonpos _ _ _ le_rfl,
    robust_above_one _ _ _ (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [Bool.forall_bool, bill]
  intros; linarith

/-- The optimum switches regions. Preserving the old unit and topping up
the expensive region costs three, while reallocation costs two. -/
theorem switch :
    IsLeast (fixedFunds bill adverse (1 / 8) (3 / 8)) 1 ∧
    IsLeast (equitable bill adverse (1 / 8) (3 / 8) target) 2 ∧
    (∀ v : Bool → ℝ, 1 ≤ v false →
      (∀ i, v i ∈ localFunds bill adverse (1 / 8) target i) → 3 ≤ ∑ i, v i) := by
  refine ⟨⟨(fixed_iff _ _).mpr ⟨fun i => if i then 0 else 1,
    (joint_iff _).mpr (by norm_num [Bool.forall_bool]), by norm_num⟩, ?_⟩,
    ⟨⟨fun i => if i then 2 else 0, (joint_iff _).mpr (by norm_num [Bool.forall_bool]),
      (floor_iff _).mpr (by norm_num), by norm_num⟩, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨v, hv, h⟩ := (fixed_iff _ _).mp hb
    rw [Fintype.sum_bool] at h
    obtain ⟨hn, h₁ | h₂⟩ := (joint_iff v).mp hv <;> linarith [hn true, hn false]
  · rintro b ⟨v, _, hv, h⟩
    rw [Fintype.sum_bool] at h
    obtain ⟨h₁, h₂⟩ := (floor_iff v).mp hv
    linarith
  · intro v h hv
    rw [Fintype.sum_bool]
    linarith [((floor_iff v).mp hv).2]

end Example

end MathEconLib.Examples.EquitableReserve
