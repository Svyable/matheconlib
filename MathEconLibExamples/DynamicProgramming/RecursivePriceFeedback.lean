/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Schauder
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Recursive endpoint-price feedback

A continuum of states is indexed by the unit interval. A normalized price
schedule is continuous and takes values in [0,1]. Two endpoint markets
update their prices using continuous joint feedback, and intermediate
markets use affine interpolation. Thus the update has two-dimensional
range even though the admissible schedule set is not compact in sup
distance. Schauder's theorem, in Ben Eltschig's native formalization,
is applied to the compact coefficient rectangle, not the full schedule
set. This is an existence model of recursive coordination, not a
competitive-equilibrium or discounted Bellman theorem.

Classical fixed-point argument: Schauder (1930), *Der Fixpunktsatz in
Funktionalräumen*, Studia Mathematica 2, 171–180.
-/

namespace MathEconLibExamples.RecursivePriceFeedback

open Set ContinuousMap
open scoped Topology

@[expose] public noncomputable section

/-- A unit-interval schedule, equipped with the native sup metric. -/
abbrev Schedule := C(unitInterval, ℝ)

/-- Admissible normalized prices in every state. -/
def admissible : Set Schedule := {u | ∀ s, 0 ≤ u s ∧ u s ≤ 1}

/-- The pair of admissible endpoint prices. -/
def rectangle : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Observe the endpoint prices. -/
def readEndpoints (u : Schedule) : ℝ × ℝ := (u 0, u 1)

/-- Affine clearing rule for the intermediate states. -/
def interpolate (c : ℝ × ℝ) : Schedule :=
  let state : Schedule := ⟨Subtype.val, continuous_subtype_val⟩
  c.1 • (1 - state) + c.2 • state

/-- One recursive update: observe, jointly revise and interpolate. -/
def update (g : ℝ × ℝ → ℝ × ℝ) (u : Schedule) : Schedule :=
  interpolate (g (readEndpoints u))

/-- Pointwise form of the affine interpolation. -/
private theorem interpolate_apply (c : ℝ × ℝ) (s : unitInterval) :
    interpolate c s = c.1 * (1 - (s : ℝ)) + c.2 * (s : ℝ) := by
  first | rfl | simp [interpolate, smul_eq_mul]

/-- Interpolation preserves the two endpoint observations. -/
theorem read_interpolate (c : ℝ × ℝ) : readEndpoints (interpolate c) = c := by
  apply Prod.ext
  · change interpolate c 0 = c.1
    rw [interpolate_apply]
    simp
  · change interpolate c 1 = c.2
    rw [interpolate_apply]
    simp

/-- Reading both endpoints is continuous in the native topology. -/
theorem continuous_read : Continuous readEndpoints :=
  (continuous_eval_const 0).prodMk (continuous_eval_const 1)

/-- Interpolation is continuous in the two coefficients. -/
theorem continuous_interpolate : Continuous interpolate :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Admissible endpoint prices give an admissible schedule. -/
theorem interpolate_mem {c : ℝ × ℝ} (hc : c ∈ rectangle) :
    interpolate c ∈ admissible := by
  intro s
  change (0 ≤ c.1 ∧ c.1 ≤ 1) ∧ (0 ≤ c.2 ∧ c.2 ≤ 1) at hc
  rw [interpolate_apply]
  constructor
  · exact add_nonneg (mul_nonneg hc.1.1 (sub_nonneg.mpr s.2.2))
      (mul_nonneg hc.2.1 s.2.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc.1.2) (sub_nonneg.mpr s.2.2),
      mul_nonneg (sub_nonneg.mpr hc.2.2) s.2.1]

/-- Every admissible schedule has admissible endpoint prices. -/
theorem read_mem {u : Schedule} (hu : u ∈ admissible) : readEndpoints u ∈ rectangle :=
  ⟨hu 0, hu 1⟩

/-- The coefficient rectangle is compact. -/
theorem rectangle_compact : IsCompact rectangle :=
  isCompact_Icc.prod isCompact_Icc

/-- The coefficient rectangle is convex. -/
theorem rectangle_convex : Convex ℝ rectangle :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1)

/-- The pointwise price bounds define a closed set of schedules. -/
theorem admissible_closed : IsClosed admissible := by
  have h : admissible = ⋂ s : unitInterval, (fun u : Schedule ↦ u s) ⁻¹' Set.Icc 0 1 := by
    ext u
    simp only [admissible, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Icc]
  rw [h]
  exact isClosed_iInter fun s ↦ isClosed_Icc.preimage (continuous_eval_const s)

/-- Pointwise price constraints are preserved by convex combinations. -/
theorem admissible_convex : Convex ℝ admissible := by
  intro u hu v hv a b ha hb hab s
  change 0 ≤ a * u s + b * v s ∧ a * u s + b * v s ≤ 1
  exact ⟨add_nonneg (mul_nonneg ha (hu s).1) (mul_nonneg hb (hv s).1),
    by nlinarith [mul_nonneg ha (sub_nonneg.mpr (hu s).2),
      mul_nonneg hb (sub_nonneg.mpr (hv s).2)]⟩

/-- The zero schedule is admissible. -/
theorem admissible_nonempty : admissible.Nonempty := ⟨0, fun _ ↦ by simp⟩

/-- The entire admissible coefficient rectangle is attained by endpoint readings. -/
theorem read_image : readEndpoints '' admissible = rectangle := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact read_mem hu
  · intro hc
    exact ⟨interpolate c, interpolate_mem hc, read_interpolate c⟩

/-- A continuous feedback law has compact image on the whole domain. -/
theorem update_compact_image {g : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g) :
    IsCompact (update g '' admissible) := by
  have h : update g '' admissible = interpolate '' (g '' rectangle) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨g (readEndpoints v), ⟨readEndpoints v, read_mem hv, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨interpolate c, interpolate_mem hc, ?_⟩
      simp only [update, read_interpolate]
  rw [h]
  exact (rectangle_compact.image hg).image continuous_interpolate

/-- Continuous endpoint feedback induces a continuous schedule update. -/
theorem update_continuous {g : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g) :
    Continuous (update g) :=
  continuous_interpolate.comp (hg.comp continuous_read)

/-- A rectangle-preserving feedback law preserves schedule admissibility. -/
theorem update_admissible {g : ℝ × ℝ → ℝ × ℝ} (hg : MapsTo g rectangle rectangle) :
    MapsTo (update g) admissible admissible :=
  fun _ hu ↦ interpolate_mem (hg (read_mem hu))

/-- Stationary normalized price schedules exist without a contraction
assumption. The finite coefficient system is compact and convex. -/
theorem exists_stationary_schedule {g : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g)
    (hm : MapsTo g rectangle rectangle) :
    ∃ u ∈ admissible, update g u = u := by
  obtain ⟨c, hc, he⟩ :=
    hg.continuousOn.exists_fixedPt_of_isConvex_isCompact rectangle_compact rectangle_convex
      (show rectangle.Nonempty from ⟨(0, 0), by norm_num [rectangle]⟩) hm
  refine ⟨interpolate c, interpolate_mem hc, ?_⟩
  rw [update, read_interpolate, he]

/-- A ramp family certifies that the original price domain is noncompact. -/
private def ramp (n : ℕ) : Schedule :=
  ⟨fun s ↦ min 1 ((2 : ℝ) ^ n * (s : ℝ)),
    continuous_const.min (continuous_const.mul continuous_subtype_val)⟩

/-- Every ramp respects the pointwise price bounds. -/
private theorem ramp_mem (n : ℕ) : ramp n ∈ admissible := by
  intro s
  change 0 ≤ min 1 ((2 : ℝ) ^ n * (s : ℝ)) ∧ min 1 ((2 : ℝ) ^ n * (s : ℝ)) ≤ 1
  exact ⟨le_min zero_le_one (mul_nonneg (by positivity) s.2.1), min_le_left _ _⟩

/-- Ramps with distinct exponents are at least one half apart in sup distance. -/
private theorem ramp_separated {n m : ℕ} (hnm : n < m) :
    (1 / 2 : ℝ) ≤ dist (ramp n) (ramp m) := by
  have hm : 0 < (2 : ℝ) ^ m := by positivity
  have hunit : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    exact one_le_pow₀ (by norm_num)
  let s : unitInterval := ⟨1 / (2 : ℝ) ^ m,
    div_nonneg zero_le_one hm.le, (div_le_iff₀ hm).2 (by simpa using hunit)⟩
  have hp : (2 : ℝ) ^ n * 2 ≤ (2 : ℝ) ^ m := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hnm)
  have hsmall : (2 : ℝ) ^ n * (s : ℝ) ≤ 1 / 2 := by
    change (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ m) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ hm).2
    linarith
  have hbig : (2 : ℝ) ^ m * (s : ℝ) = 1 := by
    change (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m) = 1
    rw [mul_one_div, div_self hm.ne']
  have hdist := ContinuousMap.dist_apply_le_dist (f := ramp n) (g := ramp m) s
  change dist (min 1 ((2 : ℝ) ^ n * (s : ℝ)))
    (min 1 ((2 : ℝ) ^ m * (s : ℝ))) ≤ dist (ramp n) (ramp m) at hdist
  rw [min_eq_right (hsmall.trans (by norm_num)), hbig, min_self,
    Real.dist_eq, abs_of_nonpos (by linarith)] at hdist
  linarith

/-- The compact-image hypothesis is substantive: the closed convex set of
continuous schedules is not compact in the sup metric. -/
theorem admissible_not_compact : ¬ IsCompact admissible := by
  classical
  intro h
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp h.totallyBounded (1 / 4) (by norm_num)
  have cover (n : ℕ) : ∃ c : t, dist (ramp n) c < 1 / 4 := by
    have hmem := hc (ramp_mem n)
    simp only [mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨v, hv, hdist⟩ := hmem
    exact ⟨⟨v, hv⟩, hdist⟩
  let c := fun n ↦ Classical.choose (cover n)
  have hi : Function.Injective c := by
    intro n m he
    have hn := Classical.choose_spec (cover n)
    have hm := Classical.choose_spec (cover m)
    change dist (ramp n) (c n : Schedule) < 1 / 4 at hn
    change dist (ramp m) (c m : Schedule) < 1 / 4 at hm
    have hd := dist_triangle (ramp n) (c n : Schedule) (ramp m)
    have hce : (c n : Schedule) = c m := congrArg Subtype.val he
    rw [hce] at hn hd
    rw [dist_comm (c m : Schedule) (ramp m)] at hd
    rcases lt_trichotomy n m with hlt | heq | hgt
    · linarith [ramp_separated hlt]
    · exact heq
    · have hsep := ramp_separated hgt
      rw [dist_comm] at hsep
      linarith
  have : Finite t := ht.to_subtype
  exact (Set.infinite_range_of_injective hi) (Set.toFinite _)

/-- Positive feedback from the other endpoint, with a physical price cap. -/
def crossedFeedback (c : ℝ × ℝ) : ℝ × ℝ :=
  (min 1 (max 0 (2 * c.2)), min 1 (max 0 (2 * c.1)))

/-- The clipped cross-market feedback is continuous. -/
theorem crossed_continuous : Continuous crossedFeedback :=
  (continuous_const.min (continuous_const.max (continuous_const.mul continuous_snd))).prodMk
    (continuous_const.min (continuous_const.max (continuous_const.mul continuous_fst)))

/-- Clipping keeps cross-market prices in the coefficient rectangle. -/
theorem crossed_maps : MapsTo crossedFeedback rectangle rectangle := by
  intro c _
  exact ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

/-- Two distinct stationary schedules exclude any strict contraction claim. -/
theorem crossed_two_stationary :
    (0 : Schedule) ∈ admissible ∧ (1 : Schedule) ∈ admissible ∧
      update crossedFeedback 0 = 0 ∧ update crossedFeedback 1 = 1 ∧
      (0 : Schedule) ≠ 1 := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, ?_, ?_, ?_⟩
  · ext s
    norm_num [update, readEndpoints, crossedFeedback, interpolate_apply]
  · ext s
    norm_num [update, readEndpoints, crossedFeedback, interpolate_apply]
  · intro h
    have h' := congrArg (fun u : Schedule ↦ u (0 : unitInterval)) h
    simp at h'

/-- The crossed update is not a strict contraction even on admissible schedules. -/
theorem crossed_not_strict_contraction :
    ¬ ∀ u ∈ admissible, ∀ v ∈ admissible, u ≠ v →
      dist (update crossedFeedback u) (update crossedFeedback v) < dist u v := by
  intro h
  obtain ⟨h0, h1, e0, e1, hne⟩ := crossed_two_stationary
  have ht := h 0 h0 1 h1 hne
  rw [e0, e1] at ht
  exact (lt_irrefl _) ht

/-- The small constant schedule with price 1/4 is revised to price 1/2. -/
theorem crossed_quarter_response :
    readEndpoints (update crossedFeedback (interpolate (1 / 4, 1 / 4))) =
      (1 / 2, 1 / 2) := by
  norm_num [update, read_interpolate, crossedFeedback]

/-- A fixed zero endpoint gives a closed-boundary subclass of schedules. -/
def anchored : Set Schedule := {u | u ∈ admissible ∧ u 0 = 0}

/-- Fixing the zero endpoint is an additional closed constraint. -/
theorem anchored_closed : IsClosed anchored := by
  have he : anchored = admissible ∩ (fun u : Schedule ↦ u 0) ⁻¹' ({0} : Set ℝ) := by
    ext u
    simp [anchored]
  rw [he]
  exact admissible_closed.inter (isClosed_singleton.preimage (continuous_eval_const 0))

/-- The anchored schedule constraint preserves convex combinations. -/
theorem anchored_convex : Convex ℝ anchored := by
  intro u hu v hv a b ha hb hab
  refine ⟨admissible_convex hu.1 hv.1 ha hb hab, ?_⟩
  change a * u 0 + b * v 0 = 0
  simp [hu.2, hv.2]

/-- The zero schedule also satisfies the anchor. -/
theorem anchored_nonempty : anchored.Nonempty := ⟨0, fun _ ↦ by simp, by simp⟩

/-- Increasing pressure towards price one at each positive state. -/
def distributedPressureUpdate (u : Schedule) : Schedule :=
  let state : Schedule := ⟨Subtype.val, continuous_subtype_val⟩
  (1 - state) * u + state

/-- Pointwise form of the distributed update. -/
private theorem distributedPressure_apply (u : Schedule) (s : unitInterval) :
    distributedPressureUpdate u s = (1 - (s : ℝ)) * u s + (s : ℝ) := by
  first | rfl | simp [distributedPressureUpdate, ContinuousMap.mul_apply]

/-- Pointwise pressure towards price one is a continuous schedule operator. -/
theorem distributedPressure_continuous : Continuous distributedPressureUpdate :=
  (continuous_const.mul continuous_id).add continuous_const

/-- The pressure operator preserves the anchor and price bounds. -/
theorem distributedPressure_maps : MapsTo distributedPressureUpdate anchored anchored := by
  intro u hu
  refine ⟨?_, ?_⟩
  · intro s
    change 0 ≤ (distributedPressureUpdate u) s ∧ (distributedPressureUpdate u) s ≤ 1
    rw [distributedPressure_apply]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (hu.1 s).1) s.2.1,
      by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr (hu.1 s).2)]⟩
  · change distributedPressureUpdate u 0 = 0
    rw [distributedPressure_apply]
    simp [hu.2]

/-- Dropping range compactness is not harmless: this continuous self-map
of anchored bounded price schedules has no continuous stationary schedule. -/
theorem distributedPressure_no_stationary :
    ¬ ∃ u ∈ anchored, distributedPressureUpdate u = u := by
  rintro ⟨u, hu, he⟩
  have h0 : u 0 = 0 := hu.2
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (u.continuous.continuousAt : ContinuousAt u (0 : unitInterval))
      (1 / 2) (by norm_num)
  let s : unitInterval := ⟨min 1 (δ / 2),
    le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hs : 0 < (s : ℝ) := lt_min zero_lt_one (by positivity)
  have hd : dist s (0 : unitInterval) < δ := by
    change dist (s : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact (min_le_right 1 (δ / 2)).trans_lt (by linarith)
  have hnear := hclose hd
  have hfix := congrArg (fun f : Schedule ↦ f s) he
  change distributedPressureUpdate u s = u s at hfix
  rw [distributedPressure_apply] at hfix
  have hz : (s : ℝ) * (1 - u s) = 0 := by nlinarith
  have h1 : u s = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact (hs.ne' h).elim
    · linarith
  rw [h0, h1, Real.dist_eq] at hnear
  norm_num at hnear

end

end MathEconLibExamples.RecursivePriceFeedback
