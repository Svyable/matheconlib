/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp bounds on a ratio of finite population moments

A moment restriction is a function with nonnegative expectation. Start with the pure
populations. For each restriction, keep the surviving populations and add every mixture
where a rejected population and a strictly feasible one meet the constraint at equality.
The resulting finite set may contain redundant points. It preserves every valid linear
bound, so it suffices to take the smallest and largest ratios on this set when the
denominator is positive. Zero-mass candidates are discarded when their numerator
vanishes. Interpolation uses the residual at the target ratio.

This is a finite mathematical construction over real numbers. The pair enumeration
can grow quickly and is intended for proofs, not as a numerical LP solver.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.MomentBounds

noncomputable section

variable {α : Type*} [Fintype α]

/-- All the listed functions have nonnegative means under the same law. -/
def Meets (gs : List (α → ℝ)) (p : FinDist α) : Prop :=
  ∀ g ∈ gs, 0 ≤ p.expect g

/-- Interpolate between laws on opposite sides of the moment boundary. -/
def crossing (g : α → ℝ) (p q : FinDist α) : FinDist α :=
  if h : p.expect g < 0 ∧ 0 < q.expect g then
    FinDist.mixture
      ⟨q.expect g / (q.expect g - p.expect g), by
        have hd : 0 < q.expect g - p.expect g := sub_pos.mpr (h.1.trans h.2)
        exact ⟨div_nonneg h.2.le hd.le, (div_le_one hd).mpr (by linarith [h.1])⟩⟩ p q
  else p

variable {g f : α → ℝ} {p q : FinDist α}

private theorem crossing_expect (hp : p.expect g < 0) (hq : 0 < q.expect g) (f : α → ℝ) :
    (crossing g p q).expect f =
      (q.expect g * p.expect f - p.expect g * q.expect f) / (q.expect g - p.expect g) := by
  have hd : 0 < q.expect g - p.expect g := sub_pos.mpr (hp.trans hq)
  rw [crossing, dite_eq_left ⟨hp, hq⟩, FinDist.expect_mixture]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem crossing_zero (hp : p.expect g < 0) (hq : 0 < q.expect g) :
    (crossing g p q).expect g = 0 := by
  rw [crossing_expect hp hq, mul_comm, sub_self, zero_div]

private theorem crossing_nonneg (hp : p.expect g < 0) (hq : 0 < q.expect g) :
    0 ≤ (crossing g p q).expect f ↔ p.expect g * q.expect f ≤ q.expect g * p.expect f := by
  rw [crossing_expect hp hq, le_div_iff₀ (sub_pos.mpr (hp.trans hq)), zero_mul, sub_nonneg]

/-- Intersect the convex hull with one half-space, retaining a finite generating set. -/
def cut (g : α → ℝ) (V : Finset (FinDist α)) : Finset (FinDist α) := by
  classical
  exact V.filter (fun p ↦ 0 ≤ p.expect g) ∪
    ((V ×ˢ V).filter (fun pq ↦ pq.1.expect g < 0 ∧ 0 < pq.2.expect g)).image
      (fun pq ↦ crossing g pq.1 pq.2)

variable {V : Finset (FinDist α)}

private theorem mem_cut_iff : p ∈ cut g V ↔
    (p ∈ V ∧ 0 ≤ p.expect g) ∨
    ∃ a ∈ V, ∃ b ∈ V, a.expect g < 0 ∧ 0 < b.expect g ∧ crossing g a b = p := by
  classical
  simp only [cut, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  grind

private theorem meets_cut {gs : List (α → ℝ)} (h : ∀ a ∈ V, Meets gs a)
    (hp : p ∈ cut g V) : Meets (g :: gs) p := by
  rcases mem_cut_iff.mp hp with ⟨ha, hg⟩ | ⟨a, ha, b, hb, hga, hgb, rfl⟩
  · exact List.forall_mem_cons.mpr ⟨hg, h p ha⟩
  refine List.forall_mem_cons.mpr ⟨(crossing_zero hga hgb).ge, ?_⟩
  intro f hf
  exact (crossing_nonneg hga hgb).mpr
    ((mul_nonpos_of_nonpos_of_nonneg hga.le (h b hb f hf)).trans
      (mul_nonneg hgb.le (h a ha f hf)))

private theorem expect_residual (p : FinDist α) (f g : α → ℝ) (r : ℝ) :
    p.expect (fun a ↦ f a - r * g a) = p.expect f - r * p.expect g := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp_rw [mul_left_comm r]

/-- Linear inequalities checked on the finite set hold for this population. -/
private def Covered (V : Finset (FinDist α)) (p : FinDist α) : Prop :=
  ∀ f : α → ℝ, (∀ a ∈ V, 0 ≤ a.expect f) → 0 ≤ p.expect f

-- Extend a valid bound on the cut by subtracting a nonnegative multiple of g.
-- Among generators violating f, take the largest necessary multiplier.
private theorem covered_cut (hc : Covered V p) (hp : 0 ≤ p.expect g) :
    Covered (cut g V) p := by
  classical
  intro f hf
  have keep : ∀ a ∈ V, 0 ≤ a.expect g → 0 ≤ a.expect f :=
    fun a ha hga ↦ hf a (mem_cut_iff.mpr (.inl ⟨ha, hga⟩))
  let bad := V.filter fun a ↦ a.expect f < 0
  by_cases hbad : bad.Nonempty
  · obtain ⟨a, ha, hmax⟩ := bad.exists_max_image (fun a ↦ a.expect f / a.expect g) hbad
    obtain ⟨haV, hfa⟩ := Finset.mem_filter.mp ha
    have hga : a.expect g < 0 := lt_of_not_ge fun h ↦ hfa.not_ge (keep a haV h)
    let r := a.expect f / a.expect g
    have hr : 0 ≤ r := div_nonneg_of_nonpos hfa.le hga.le
    have he := hc (fun i ↦ f i - r * g i) (by
      intro b hb
      rw [expect_residual, sub_nonneg]
      by_cases hfb : b.expect f < 0
      · have hgb : b.expect g < 0 := lt_of_not_ge fun h ↦ hfb.not_ge (keep b hb h)
        exact (div_le_iff_of_neg hgb).mp (hmax b (Finset.mem_filter.mpr ⟨hb, hfb⟩))
      by_cases hgb : 0 < b.expect g
      · have hx := hf _ (mem_cut_iff.mpr (.inr ⟨a, haV, b, hb, hga, hgb, rfl⟩))
        unfold r
        rw [div_mul_eq_mul_div, div_le_iff_of_neg hga, mul_comm (b.expect f),
          mul_comm (a.expect f)]
        exact (crossing_nonneg hga hgb).mp hx
      exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hgb)).trans (le_of_not_gt hfb))
    rw [expect_residual] at he
    exact (mul_nonneg hr hp).trans (sub_nonneg.mp he)
  · exact hc f fun a ha ↦ le_of_not_gt fun h ↦
      hbad ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩

/-- A finite set of explicit mixtures computed solely from the moment functions. -/
def candidates [DecidableEq α] : List (α → ℝ) → Finset (FinDist α)
  | [] => by classical exact Finset.univ.image FinDist.pure
  | g :: gs => cut g (candidates gs)

variable [DecidableEq α] {gs : List (α → ℝ)}

theorem meets_of_mem (hp : p ∈ candidates gs) : Meets gs p := by
  induction gs generalizing p with
  | nil => simp [Meets]
  | cons g gs ih => exact meets_cut (fun _ ha ↦ ih ha) hp

private theorem covered_candidates (hp : Meets gs p) : Covered (candidates gs) p := by
  classical
  induction gs with
  | nil =>
    intro f hf
    apply p.expect_nonneg
    intro i
    simpa only [FinDist.expect_pure] using
      hf (FinDist.pure i) (by
        simp only [candidates]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.forall_mem_cons.mp hp
    exact covered_cut (ih hgs) hg

/-- An empty candidate set certifies that the restrictions contradict one another. -/
theorem candidates_nonempty_iff :
    (candidates gs).Nonempty ↔ ∃ p, Meets gs p := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, meets_of_mem hp⟩
  rintro ⟨p, hp⟩
  by_contra he
  have h := covered_candidates hp (fun _ ↦ -1) (fun a ha ↦ (he ⟨a, ha⟩).elim)
  rw [FinDist.expect_const] at h
  linarith

/-- Ratios attained by compatible laws, with a positive conditioning mass. -/
def ratios (gs : List (α → ℝ)) (n d : α → ℝ) : Set ℝ :=
  {x | ∃ p, Meets gs p ∧ 0 < p.expect d ∧ p.expect n / p.expect d = x}

variable {n d : α → ℝ}

omit [DecidableEq α] in
/-- Every intermediate ratio is attained. Use the mixture where the numerator minus
the proposed ratio times the denominator vanishes. -/
theorem between (hp : Meets gs p) (hq : Meets gs q)
    (hdp : 0 < p.expect d) (hdq : 0 < q.expect d) :
    Set.Icc (p.expect n / p.expect d) (q.expect n / q.expect d) ⊆ ratios gs n d := by
  rintro x ⟨hx, hy⟩
  rcases hx.eq_or_lt with he | hx
  · exact ⟨p, hp, hdp, he⟩
  rcases hy.eq_or_lt with he | hy
  · exact ⟨q, hq, hdq, he.symm⟩
  let g := fun i ↦ n i - x * d i
  have ha : p.expect g < 0 := by
    unfold g
    rw [expect_residual, sub_neg]
    exact (div_lt_iff₀ hdp).mp hx
  have hb : 0 < q.expect g := by
    unfold g
    rw [expect_residual, sub_pos]
    exact (lt_div_iff₀ hdq).mp hy
  have hd : 0 < (crossing g p q).expect d := by
    rw [crossing_expect ha hb]
    exact div_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos ha hdq).trans (mul_pos hb hdp)))
      (sub_pos.mpr (ha.trans hb))
  refine ⟨crossing g p q, ?_, hd, (div_eq_iff hd.ne').mpr ?_⟩
  · intro f hf
    exact (crossing_nonneg ha hb).mpr
      ((mul_nonpos_of_nonpos_of_nonneg ha.le (hq f hf)).trans (mul_nonneg hb.le (hp f hf)))
  · have hz := crossing_zero ha hb
    unfold g at hz
    rw [expect_residual, sub_eq_zero] at hz
    exact hz

/-- Only laws with positive conditioning mass enter the ratio search. -/
def positive (gs : List (α → ℝ)) (d : α → ℝ) :=
  (candidates gs).filter fun p ↦ 0 < p.expect d

theorem positive_nonempty_iff :
    (positive gs d).Nonempty ↔ ∃ p, Meets gs p ∧ 0 < p.expect d := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
    exact ⟨p, meets_of_mem hm, hd⟩
  rintro ⟨p, hp, hd⟩
  by_contra he
  have neg (u : FinDist α) : u.expect (fun i ↦ -d i) = -u.expect d := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  have hu := covered_candidates hp (fun i ↦ -d i) (by
    intro u hm
    rw [neg, neg_nonneg]
    exact le_of_not_gt fun h ↦ he ⟨u, Finset.mem_filter.mpr ⟨hm, h⟩⟩)
  rw [neg, neg_nonneg] at hu
  exact hd.not_ge hu

/-- Sharp finite search. For bounded outcomes the conditioning mass dominates
the absolute numerator. Thus zero-mass generators contribute neither moment,
even when the denominator can vanish on some compatible populations. -/
theorem sharp (h : ∃ p, Meets gs p ∧ 0 < p.expect d)
    (hd : ∀ p, Meets gs p → |p.expect n| ≤ p.expect d) :
    ∃ p ∈ positive gs d, ∃ q ∈ positive gs d,
      ratios gs n d = Set.Icc (p.expect n / p.expect d) (q.expect n / q.expect d) := by
  have hne := positive_nonempty_iff.mpr h
  let r := fun a : FinDist α ↦ a.expect n / a.expect d
  obtain ⟨a, ha, hlo⟩ := (positive gs d).exists_min_image r hne
  obtain ⟨b, hb, hhi⟩ := (positive gs d).exists_max_image r hne
  obtain ⟨hca, hda⟩ := Finset.mem_filter.mp ha
  obtain ⟨hcb, hdb⟩ := Finset.mem_filter.mp hb
  have zero (u : FinDist α) (hu : u ∈ candidates gs) (hz : ¬ 0 < u.expect d) :
      u.expect n = 0 ∧ u.expect d = 0 := by
    have hbound := abs_le.mp (hd u (meets_of_mem hu))
    constructor <;> linarith
  refine ⟨a, ha, b, hb, Set.Subset.antisymm ?_
    (between (meets_of_mem hca) (meets_of_mem hcb) hda hdb)⟩
  rintro _ ⟨p, hp, hdp, rfl⟩
  constructor
  · have hl := covered_candidates hp (fun i ↦ n i - r a * d i) (by
      intro u hu
      rw [expect_residual, sub_nonneg]
      by_cases hz : 0 < u.expect d
      · exact (le_div_iff₀ hz).mp (hlo u (Finset.mem_filter.mpr ⟨hu, hz⟩))
      rw [(zero u hu hz).1, (zero u hu hz).2, mul_zero])
    rw [expect_residual, sub_nonneg] at hl
    exact (le_div_iff₀ hdp).mpr hl
  · have e : ∀ t : FinDist α,
        t.expect (fun i ↦ r b * d i - n i) = r b * t.expect d - t.expect n := by
      intro t
      simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      simp_rw [mul_left_comm (r b)]
    have hu := covered_candidates hp (fun i ↦ r b * d i - n i) (by
      intro u hu
      rw [e, sub_nonneg]
      by_cases hz : 0 < u.expect d
      · exact (div_le_iff₀ hz).mp (hhi u (Finset.mem_filter.mpr ⟨hu, hz⟩))
      rw [(zero u hu hz).1, (zero u hu hz).2, mul_zero])
    rw [e, sub_nonneg] at hu
    exact (div_le_iff₀ hdp).mpr hu

end

end MathEconLib.Examples.Econometrics.MomentBounds
