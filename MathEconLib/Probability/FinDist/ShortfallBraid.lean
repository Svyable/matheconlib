/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ShortfallUtility
public import MathEconLib.Probability.FinDist.Lorenz

/-!
# The shortfall-slack braid: bottom masses and utility gaps attain the same slack

Three characterizations of one number meet here.

* `shortfallSlack` (#1704) is the least uniform excess shortfall of the second
  lottery over the first, attained at a payoff knot of the first lottery.
* `shortfallSlack_isGreatest` (#2029) identifies it with the largest expected
  utility gap over normalized (monotone, concave, `1`-Lipschitz) utilities,
  attained by a hinge utility at that knot.
* The bottom-mass side (the carrier of #1929, Cowgill) is supplied here from
  the `Lorenz` API alone: the least slack is also the greatest difference of
  bottom masses `d.bottomMass x p - e.bottomMass y p` over `p ∈ [0, 1]`, and
  the attaining mass level is explicit: at the attaining knot `i` of the first
  lottery, `p = e.probEvent {b | y b ≤ x i}` works.

The private cutoff-existence lemma below parallels the one used in #1929 and the shared cutoff API proposed in #774; it is proved
here from the partial-weights definition of `bottomMass` so that this file is
self-contained and does not import #1929's branch. The braid theorem composes
#1704 and #2029; it reproves neither.
-/

@[expose] public section

open Finset

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Every hinge price is a lower bound for the bottom mass: for a partial
weight of mass `p`, charging each payoff at least `t - max (t - f a) 0` and
charging the hinge at the full mass `d.pmf` gives the bound. -/
private theorem braid_hinge_le_bottomMass (d : FinDist α) (f : α → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    p * t - d.expect (fun a ↦ max (t - f a) 0) ≤ d.bottomMass f p := by
  classical
  obtain ⟨w₀, hw₀⟩ := d.partialWeights_nonempty hp
  have hne : Nonempty (d.partialWeights p) := ⟨⟨w₀, hw₀⟩⟩
  unfold bottomMass
  refine le_ciInf fun w ↦ ?_
  obtain ⟨hw0, hwd, hws⟩ := mem_partialWeights.1 w.2
  have hpt : ∀ a, (w : α → ℝ) a * t - d.pmf a * max (t - f a) 0 ≤ (w : α → ℝ) a * f a := by
    intro a
    have h1 : (w : α → ℝ) a * (t - max (t - f a) 0) ≤ (w : α → ℝ) a * f a := by
      apply mul_le_mul_of_nonneg_left _ (hw0 a)
      have h := le_max_left (t - f a) 0
      linarith
    have h2 : (w : α → ℝ) a * max (t - f a) 0 ≤ d.pmf a * max (t - f a) 0 :=
      mul_le_mul_of_nonneg_right (hwd a) (le_max_right _ _)
    have h3 : (w : α → ℝ) a * (t - max (t - f a) 0)
        = (w : α → ℝ) a * t - (w : α → ℝ) a * max (t - f a) 0 := by ring
    linarith
  have hsum : ∑ a, ((w : α → ℝ) a * t - d.pmf a * max (t - f a) 0)
      = p * t - d.expect (fun a ↦ max (t - f a) 0) := by
    rw [Finset.sum_sub_distrib, expect_eq_sum]
    simp only [smul_eq_mul, ← Finset.sum_mul, hws]
  rw [← hsum]
  exact Finset.sum_le_sum fun a _ ↦ hpt a

/-- A fractional cutoff exists at every mass level: some threshold `t` whose
strict lower event has mass at most `p` and whose weak lower event has mass
at least `p`. Take the least payoff value whose weak lower event reaches `p`;
its strict lower event is the weak lower event of the previous payoff value. -/
private theorem braid_exists_bottomMass_cutoff (d : FinDist α) (f : α → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t, d.probEvent {a | f a < t} ≤ p ∧ p ≤ d.probEvent {a | f a ≤ t} := by
  classical
  obtain ⟨a₀, ha₀⟩ := d.exists_pmf_pos
  set S := Finset.univ.image f with hS
  have hSne : S.Nonempty := ⟨f a₀, Finset.mem_image_of_mem f (Finset.mem_univ a₀)⟩
  have htop : d.probEvent {a | f a ≤ S.max' hSne} = 1 := by
    have hset : {a | f a ≤ S.max' hSne} = Set.univ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ a))
    rw [probEvent_eq_sum_ite, ← d.sum_one]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : a ∈ {a | f a ≤ S.max' hSne} :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ a))
    split_ifs
    rfl
  set A := S.filter (fun v ↦ p ≤ d.probEvent {a | f a ≤ v}) with hA
  have hple : p ≤ d.probEvent {a | f a ≤ S.max' hSne} := by
    rw [htop]
    exact hp.2
  have hAne : A.Nonempty :=
    ⟨S.max' hSne, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, hple⟩⟩
  refine ⟨A.min' hAne, ?_, (Finset.mem_filter.1 (Finset.min'_mem A hAne)).2⟩
  by_contra hcon
  replace hcon : p < d.probEvent {a | f a < A.min' hAne} := not_le.1 hcon
  by_cases hempty : ∀ a, ¬ f a < A.min' hAne
  · have hzero : d.probEvent {a | f a < A.min' hAne} = 0 := by
      rw [probEvent_eq_sum_filter]
      have hfil : Finset.univ.filter (fun x ↦ x ∈ {a | f a < A.min' hAne}) = ∅ := by
        rw [Finset.filter_false_of_mem]
        intro a _ ha
        exact hempty a ha
      rw [hfil, Finset.sum_empty]
    linarith [hp.1]
  · obtain ⟨a₁, ha₁⟩ := not_forall.1 hempty
    replace ha₁ : f a₁ < A.min' hAne := not_not.1 ha₁
    set T := (Finset.univ.filter (fun a ↦ f a < A.min' hAne)).image f with hT
    have hTne : T.Nonempty :=
      ⟨f a₁, Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₁⟩)⟩
    set t' := T.max' hTne with ht'
    have ht'mem : t' ∈ T := Finset.max'_mem _ _
    obtain ⟨a₂, ha₂, ha₂t⟩ := Finset.mem_image.1 ht'mem
    have ht'lt : t' < A.min' hAne := by
      rw [← ha₂t]
      exact (Finset.mem_filter.1 ha₂).2
    have hprob : d.probEvent {a | f a < A.min' hAne} = d.probEvent {a | f a ≤ t'} := by
      rw [probEvent_eq_sum_filter, probEvent_eq_sum_filter]
      congr 1
      apply Finset.filter_congr
      intro a _
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ha ↦ Finset.le_max' _ _
          (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)),
        fun ha ↦ lt_of_le_of_lt ha ht'lt⟩
    have ht'A : t' ∈ A := by
      have ht'S : t' ∈ S := by
        obtain ⟨a₃, -, ha₃t⟩ := Finset.mem_image.1 ht'mem
        rw [← ha₃t]
        exact Finset.mem_image_of_mem f (Finset.mem_univ a₃)
      refine Finset.mem_filter.2 ⟨ht'S, ?_⟩
      rw [hprob] at hcon
      exact hcon.le
    have hle := Finset.min'_le _ _ ht'A
    linarith

variable (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)

/-- No bottom-mass difference exceeds the least shortfall slack. This is the
transport direction of the braid: at `d`'s own cutoff for `p`, the bottom-mass
difference is a hinge difference at one threshold, which the slack bounds. -/
theorem bottomMass_sub_le_shortfallSlack {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    d.bottomMass x p - e.bottomMass y p ≤ shortfallSlack d x e y := by
  obtain ⟨t, hlt, hle⟩ := braid_exists_bottomMass_cutoff d x hp
  have h1 := d.bottomMass_cutoff_eq x hlt hle
  have h2 := braid_hinge_le_bottomMass e y hp t
  have h3 := (shortfallSlack_le_iff d x e y (shortfallSlack d x e y)).mp le_rfl t
  linarith

/-- The least shortfall slack is attained as a bottom-mass difference, at an
explicit mass level: if `i` is the attaining knot of the first lottery from
`shortfallSlack_attained`, then `p = e.probEvent {b | y b ≤ x i}` attains it. -/
theorem shortfallSlack_bottomMass_attained :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ i,
      p = e.probEvent {b | y b ≤ x i} ∧
      shortfallSlack d x e y =
        e.expect (fun b ↦ max (x i - y b) 0) - d.expect (fun a ↦ max (x i - x a) 0) ∧
      shortfallSlack d x e y = d.bottomMass x p - e.bottomMass y p := by
  classical
  obtain ⟨i, hi⟩ := shortfallSlack_attained d x e y
  have hp : e.probEvent {b | y b ≤ x i} ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨e.probEvent_nonneg _, e.probEvent_le_one _⟩
  refine ⟨e.probEvent {b | y b ≤ x i}, hp, i, rfl, hi, ?_⟩
  refine le_antisymm ?_ (bottomMass_sub_le_shortfallSlack d x e y hp)
  have h1 := braid_hinge_le_bottomMass d x hp (x i)
  have hmono : e.probEvent {b | y b < x i} ≤ e.probEvent {b | y b ≤ x i} :=
    e.probEvent_mono (fun b hb ↦ (show y b < x i from hb).le)
  have h2 := e.bottomMass_cutoff_eq y (p := e.probEvent {b | y b ≤ x i}) (t := x i)
    hmono le_rfl
  rw [hi]
  linarith

/-- The least shortfall slack is the greatest bottom-mass difference. -/
theorem shortfallSlack_isGreatest_bottomMass :
    IsGreatest {v : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1,
      v = d.bottomMass x p - e.bottomMass y p} (shortfallSlack d x e y) := by
  constructor
  · obtain ⟨p, hp, -, -, -, h⟩ := shortfallSlack_bottomMass_attained d x e y
    exact ⟨p, hp, h⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact bottomMass_sub_le_shortfallSlack d x e y hp

/-- **The braid.** One mass level and one knot of the first lottery exhibit the
least shortfall slack simultaneously as a bottom-mass difference (the #1929
carrier) and as the attained utility gap of the hinge utility at that knot
(the #2029 identification), on top of #1704's least-slack certificate. -/
theorem shortfallSlack_braid :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ i,
      shortfallSlack d x e y = d.bottomMass x p - e.bottomMass y p ∧
      shortfallSlack d x e y =
        d.expect ((fun z ↦ -max (x i - z) 0) ∘ x) -
          e.expect ((fun z ↦ -max (x i - z) 0) ∘ y) := by
  obtain ⟨p, hp, i, -, hhinge, hbm⟩ := shortfallSlack_bottomMass_attained d x e y
  refine ⟨p, hp, i, hbm, ?_⟩
  have hu : d.expect ((fun z ↦ -max (x i - z) 0) ∘ x) -
        e.expect ((fun z ↦ -max (x i - z) 0) ∘ y)
      = e.expect (fun b ↦ max (x i - y b) 0) - d.expect (fun a ↦ max (x i - x a) 0) := by
    simp only [expect_eq_sum, Function.comp_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib]
    ring
  rw [hu]
  exact hhinge

end MathEconLib.Probability.FinDist
