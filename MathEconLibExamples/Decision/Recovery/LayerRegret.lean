/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Regret of feature selection with ordered layer weights

Zhuravlev and Mukhamedgaliev (1976), pp. 1557–58, average weighted within-layer
shares. We impose nonnegative, weakly decreasing weights with positive total
and normalize by that total. The scale changes, the argmax is unchanged.
The finite preorder formulation also covers partially specified priorities.
Compare the extreme-point approach of Miranda and Destercke (2015).
This proof uses all nonempty lower sets, without requiring irredundancy.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.LayerRegret

variable {L A : Type} [Fintype L] [Preorder L]

/-- A nonempty group containing each priority that precedes one of its members. -/
def Initial (s : Finset L) : Prop := s.Nonempty ∧ IsLowerSet (s : Set L)

/-- Subtract the least positive mass from the positive support and iterate. -/
theorem weighted_nonpos (f : L → ℝ) (hf : ∀ s, Initial s → ∑ i ∈ s, f i ≤ 0)
    (w : L → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : Antitone w) :
    ∑ i, w i * f i ≤ 0 := by
  classical
  suffices aux : ∀ s : Finset L, ∀ v : L → ℝ, (∀ i, 0 ≤ v i) → Antitone v →
      (∀ i, i ∈ s ↔ 0 < v i) → ∑ i, v i * f i ≤ 0 by
    exact aux (univ.filter fun i => 0 < w i) w hw ha (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro v hv hanti hs
    by_cases h : s.Nonempty
    · obtain ⟨a, has, hmin⟩ := exists_min_image s v h
      have hlow : IsLowerSet (s : Set L) := by
        intro i j hij hi
        exact (hs j).mpr (lt_of_lt_of_le ((hs i).mp hi) (hanti hij))
      let u := fun i => max (v i - v a) 0
      let t := univ.filter fun i => 0 < u i
      have ha : 0 < v a := (hs a).mp has
      have ht (i : L) : i ∈ t ↔ v a < v i := by simp [t, u, lt_max_iff, sub_pos]
      have hsub : t ⊂ s := by
        refine ⟨fun i hi => (hs i).mpr (ha.trans ((ht i).mp hi)), ?_⟩
        exact fun he => (lt_irrefl (v a)) ((ht a).mp (he has))
      have hu : Antitone u := fun _ _ hij => max_le_max (sub_le_sub_right (hanti hij) _) le_rfl
      have hr := ih t hsub u (fun _ => le_max_right _ _) hu (by simp [t])
      have heq : (∑ i, v i * f i) = (∑ i, u i * f i) + v a * ∑ i ∈ s, f i := by
        have he : s = univ.filter (fun i => i ∈ s) := by ext; simp
        conv_rhs => rhs; rhs; rw [he]
        rw [sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi, show u i = v i - v a from max_eq_left (sub_nonneg.mpr (hmin i hi)),
              sub_mul, sub_add_cancel]
        · have hz : v i = 0 := le_antisymm (le_of_not_gt (mt (hs i).mpr hi)) (hv i)
          simp [hi, u, hz, ha.le]
      rw [heq]
      exact add_nonpos hr (mul_nonpos_of_nonneg_of_nonpos ha.le (hf s ⟨h, hlow⟩))
    · have hz (i : L) : v i = 0 :=
        le_antisymm (le_of_not_gt fun hi => h ⟨i, (hs i).mpr hi⟩) (hv i)
      simp [hz]

/-- Equal mass on the selected initial group. -/
noncomputable def flat (s : Finset L) (hs : Initial s) : FinDist L := by
  classical
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs.1)
  refine ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0, ?_, ?_⟩
  · intro i
    change 0 ≤ if i ∈ s then (s.card : ℝ)⁻¹ else 0
    split
    · exact inv_nonneg.mpr hc.le
    · exact le_rfl
  · rw [← sum_filter, show univ.filter (fun i => i ∈ s) = s by ext; simp]
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

theorem flat_ordered (s : Finset L) (hs : Initial s) : Antitone (flat s hs).pmf := by
  classical
  intro i j hij
  change (if j ∈ s then (s.card : ℝ)⁻¹ else 0) ≤ if i ∈ s then (s.card : ℝ)⁻¹ else 0
  by_cases hj : j ∈ s
  · have hi : i ∈ s := hs.2 hij hj
    simp [hi, hj]
  · rw [ite_eq_right hj]
    exact (flat s hs).nonneg i

theorem flat_value (s : Finset L) (hs : Initial s) (f : L → ℝ) :
    (flat s hs).expect f = (∑ i ∈ s, f i) / s.card := by
  classical
  rw [FinDist.expect_eq_sum]
  change (∑ i, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) * f i) = _
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [show univ.filter (fun i => i ∈ s) = s by ext; simp, ← mul_sum, div_eq_inv_mul]

/-- A finite certificate for all order-compatible probability vectors. -/
theorem robust_iff (f : L → ℝ) (b : ℝ) :
    (∀ p : FinDist L, Antitone p.pmf → p.expect f ≤ b) ↔
      ∀ s, Initial s → (∑ i ∈ s, f i) / (s.card : ℝ) ≤ b := by
  constructor
  · intro h s hs
    rw [← flat_value s hs]
    exact h _ (flat_ordered s hs)
  · intro h p hp
    have hc : ∀ s, Initial s → ∑ i ∈ s, (f i - b) ≤ 0 := by
      intro s hs
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_nonpos, mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hs.1))).mp (h s hs)
    have hle := weighted_nonpos _ hc p.pmf p.nonneg hp
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.sum_one, one_mul, sub_nonpos] at hle
    simpa only [FinDist.expect_eq_sum, smul_eq_mul] using hle

/-- Worst regret is attained against one rival at one flat distribution. -/
theorem worst [Nonempty L] [Finite A] (v : A → L → ℝ) (a : A) :
    ∃ (c : A) (s : Finset L) (hs : Initial s),
      ∀ (d : A) (p : FinDist L), Antitone p.pmf →
        p.expect (v d) - p.expect (v a) ≤
          (flat s hs).expect (v c) - (flat s hs).expect (v a) := by
  classical
  let := Fintype.ofFinite A
  let t := (univ : Finset (A × Finset L)).filter fun x => Initial x.2
  have h : t.Nonempty := by
    refine ⟨(a, univ), mem_filter.mpr ⟨mem_univ _, univ_nonempty, ?_⟩⟩
    exact fun _ _ _ _ => mem_univ _
  let gap := fun x : A × Finset L => (∑ i ∈ x.2, (v x.1 - v a) i) / (x.2.card : ℝ)
  obtain ⟨⟨c, s⟩, hcs, hmax⟩ := exists_max_image t gap h
  have hs : Initial s := (mem_filter.mp hcs).2
  refine ⟨c, s, hs, ?_⟩
  intro d p hp
  rw [← FinDist.expect_sub, ← FinDist.expect_sub, flat_value]
  apply (robust_iff (v d - v a) (gap (c, s))).mpr _ p hp
  exact fun u hu => hmax (d, u) (mem_filter.mpr ⟨mem_univ _, hu⟩)

end Recovery.LayerRegret
