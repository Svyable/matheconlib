/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.PartialIdentification
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The identification radius

For a linear observation map `M` on finite laws and a scalar linear functional
`L`, the **identification radius** at an observation `y` is the distance from
`y` to the nearest observation at which point identification of `L` fails or
feasibility fails:

`identificationRadius M L y = Metric.infDist y (identificationBadSet M L)`.

This is a breakdown point in the sense of Masten & Poirier, "Inference on
Breakdown Frontiers," *Econometrica* 88(6), 2020 — the smallest deviation at
which a conclusion changes — specialized to the conclusion "`L` is point
identified", with the deviation axis given by perturbations of the observation
itself, in the population finite-law model of
`MathEconLib.Econometrics.Identification.LinearCompletion`. It is neither the
error-box calibration radius of `WeightedIntervalRelaxation.requiredRadius`
(a fixed candidate effect, a different axis) nor a probe count (a counting
distance): it is a metric distance to the breakdown of identification.

The radius is `0` at every bad observation, and — by the boundary phenomenon
already present in `isPointIdentified_finDist_iff` — possibly also at
boundary point-identified observations; positivity holds exactly at
point-identified observations in the interior of the feasible region
(`identificationRadius_pos_of_isPointIdentified_of_mem_interior`), and
identification status is constant on the open ball of radius
`identificationRadius M L y` around `y` (`isPointIdentified_stable`).

This file is the observation-axis companion of the interval theorem
`identifiedSet_finDist_linear_eq_Icc`: the interval says whether identification
holds at one observation; the radius says how much room that conclusion has.
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Identification

open Probability

variable {α : Type*} [Fintype α] {Y : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The set of observations at which the scalar functional `L` is **not** point
identified for the observation map `M` on finite laws. Infeasible observations
are included automatically: their identified set is empty, hence not a
singleton, so `IsPointIdentified` fails for them by definition. -/
def identificationBadSet (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    Set Y :=
  {y' | ¬ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y'}

/-- The **identification radius** of `L` under `M` at the observation `y`: the
distance from `y` to the nearest observation at which point identification of
`L` fails or feasibility fails. A breakdown point in the sense of
Masten–Poirier, on the observation axis. It is `0` at every bad observation,
and possibly also at boundary point-identified observations; positivity is
characterized by `identificationRadius_pos_of_isPointIdentified_of_mem_interior`
and `identificationRadius_eq_zero_iff`, not assumed. The value depends on the
ambient norm of `Y`; quote it with its norm. -/
noncomputable def identificationRadius (M : (α → ℝ) →ₗ[ℝ] Y)
    (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y) : ℝ :=
  Metric.infDist y (identificationBadSet M L)

/-- The feasible region: the observations some finite law actually produces.
The identified set at `y` is nonempty iff `y ∈ feasibleObservations M`
(by `identifiedSet_eq_empty_iff`). -/
def feasibleObservations (M : (α → ℝ) →ₗ[ℝ] Y) : Set Y :=
  Set.range (fun q : FinDist α => M q.pmf)

variable {M : (α → ℝ) →ₗ[ℝ] Y} {L : (α → ℝ) →ₗ[ℝ] ℝ} {y : Y}

@[simp]
theorem mem_identificationBadSet :
    y ∈ identificationBadSet M L ↔
      ¬ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y :=
  Iff.rfl

@[simp]
theorem mem_feasibleObservations :
    y ∈ feasibleObservations M ↔ ∃ p : FinDist α, M p.pmf = y :=
  Iff.rfl

/-- The identification radius is the metric distance to the bad set. -/
theorem identificationRadius_def :
    identificationRadius M L y = Metric.infDist y (identificationBadSet M L) :=
  rfl

/-- An infeasible observation is never point identified: its identified set is
empty, not a singleton. -/
theorem not_isPointIdentified_of_not_mem_feasibleObservations
    (h : y ∉ feasibleObservations M) :
    ¬ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y := by
  rw [mem_feasibleObservations] at h
  rintro ⟨t, ht⟩
  have hmem : t ∈ identifiedSet Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y := by
    rw [ht]
    exact Set.mem_singleton t
  obtain ⟨q, -, hq, -⟩ := mem_identifiedSet.mp hmem
  exact h ⟨q, hq⟩

/-- **G2.** The feasible region is compact: it is the continuous image of the
compact simplex `FinDist α`. -/
theorem isCompact_feasibleObservations :
    IsCompact (feasibleObservations M) := by
  have hcont : Continuous (fun q : FinDist α => M q.pmf) :=
    (LinearMap.continuous_of_finiteDimensional M).comp continuous_subtype_val
  have hrange : IsCompact (Set.range (fun q : FinDist α => M q.pmf)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image hcont
  exact hrange

/-- **G2.** The feasible region is closed. -/
theorem isClosed_feasibleObservations :
    IsClosed (feasibleObservations M) :=
  (isCompact_feasibleObservations).isClosed

/-- **T4a.** A bad observation has radius zero: it is its own nearest
breakdown. -/
theorem identificationRadius_eq_zero_of_not_isPointIdentified
    (h : ¬ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y) :
    identificationRadius M L y = 0 :=
  Metric.infDist_zero_of_mem h

/-- **T4b.** The radius vanishes exactly on the closure of the bad set: radius
zero is "arbitrarily close to breakdown", which at boundary points can
coincide with being point identified. -/
theorem identificationRadius_eq_zero_iff
    (hBad : (identificationBadSet M L).Nonempty) :
    identificationRadius M L y = 0 ↔ y ∈ closure (identificationBadSet M L) :=
  (Metric.mem_closure_iff_infDist_zero hBad).symm

/-- **T1 (stability).** Identification status is constant on the open ball of
radius `identificationRadius M L y` around `y`. At a bad `y` the radius is `0`
and the statement is vacuous; at a good `y` it says no perturbation smaller
than the radius can destroy — or create — point identification. -/
theorem isPointIdentified_stable {y' : Y}
    (h : dist y y' < identificationRadius M L y) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y ↔
      IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y' := by
  have hy : y ∉ identificationBadSet M L := by
    intro hy
    have h0 : identificationRadius M L y = 0 := Metric.infDist_zero_of_mem hy
    rw [h0] at h
    exact absurd h (not_lt_of_ge dist_nonneg)
  have hy' : y' ∉ identificationBadSet M L := by
    intro hy'
    have hle : identificationRadius M L y ≤ dist y y' :=
      Metric.infDist_le_dist_of_mem hy'
    exact absurd h (not_lt_of_ge hle)
  exact ⟨fun _ => of_not_not hy', fun _ => of_not_not hy⟩

/-- **G1 (the flip lemma: positive fiber over the interior).** At an interior
point of the feasible region, some strictly positive law maps to the point:
mixing a preimage of a nearby feasible point on the ray away from the
uniform law's image with the uniform law itself produces a preimage of `y`
with every cell strictly positive. This is the relative-interior preservation
fact for linear images of the simplex, proved directly. -/
theorem exists_pos_finDist_of_mem_interior
    (hy : y ∈ interior (feasibleObservations M)) :
    ∃ p : FinDist α, M p.pmf = y ∧ ∀ i, 0 < p.pmf i := by
  obtain ⟨p₀, -⟩ : ∃ p : FinDist α, M p.pmf = y := interior_subset hy
  obtain ⟨a, ha⟩ := p₀.exists_pmf_pos
  have : Nonempty α := ⟨a⟩
  -- The uniform law is strictly positive in every cell.
  have hu_pos : ∀ i, 0 < (FinDist.uniform : FinDist α).pmf i := by
    intro i
    rw [FinDist.uniform_pmf]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  set z : Y := M (FinDist.uniform : FinDist α).pmf with hz
  -- A small step from `y` away from `z` stays in the feasible region.
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball y ε ⊆ feasibleObservations M := by
    have hopen : IsOpen (interior (feasibleObservations M)) := isOpen_interior
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen y hy
    exact ⟨ε, hε, fun w hw => interior_subset (hball hw)⟩
  -- Choose `t > 0` with `t * ‖y - z‖ < ε`.
  have hX : (0:ℝ) < ‖y - z‖ + 1 := by
    have := norm_nonneg (y - z)
    linarith
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖y - z‖ < ε := by
    refine ⟨ε / (2 * (‖y - z‖ + 1)), by positivity, ?_⟩
    have hteq : ε / (2 * (‖y - z‖ + 1)) * (‖y - z‖ + 1) = ε / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hX.ne']
    calc ε / (2 * (‖y - z‖ + 1)) * ‖y - z‖
        ≤ ε / (2 * (‖y - z‖ + 1)) * (‖y - z‖ + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [norm_nonneg (y - z)]
      _ = ε / 2 := hteq
      _ < ε := by linarith
  -- The point `w = y + t • (y - z)` is feasible; let `r` be a preimage law.
  have hw : y + t • (y - z) ∈ feasibleObservations M := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (y + t • (y - z)) - y = t • (y - z) := add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htε
  obtain ⟨r, hr⟩ := hw
  -- The mixture `p = (r + t • u) / (1 + t)` is a strictly positive preimage
  -- of `y`, where `u` is the uniform law.
  have ht1 : (0:ℝ) < 1 + t := by linarith
  have hf_nonneg : ∀ i, 0 ≤ (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i)
      / (1 + t) :=
    fun i => div_nonneg (add_nonneg (r.nonneg i)
      (mul_nonneg ht.le (hu_pos i).le)) ht1.le
  have hf_sum : ∑ i, (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i)
      / (1 + t) = 1 := by
    have hterm : ∀ i, (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i)
        / (1 + t)
        = (1 + t)⁻¹ * (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i) :=
      fun i => div_eq_inv_mul _ _
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_one,
      (FinDist.uniform : FinDist α).sum_one, mul_one]
    exact inv_mul_cancel₀ ht1.ne'
  let p : FinDist α := ⟨fun i => (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i)
    / (1 + t), hf_nonneg, hf_sum⟩
  have hp_apply : ∀ i, p.pmf i
      = (r.pmf i + t * (FinDist.uniform : FinDist α).pmf i) / (1 + t) :=
    fun i => rfl
  refine ⟨p, ?_, fun i => ?_⟩
  · -- `M p.pmf = y`: as a function, `p.pmf = (1 + t)⁻¹ • (r.pmf + t • u.pmf)`.
    have hpmf : p.pmf = (1 + t)⁻¹ • (r.pmf + t • (FinDist.uniform : FinDist α).pmf) := by
      funext i
      rw [hp_apply, div_eq_inv_mul]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsum : (y + t • (y - z)) + t • z = (1 + t) • y := by
      rw [smul_sub, add_smul, one_smul]
      abel
    have hr' : M r.pmf = y + t • (y - z) := hr
    rw [hpmf, map_smul, map_add, map_smul, hr', ← hz, hsum, smul_smul,
      inv_mul_cancel₀ ht1.ne', one_smul]
  · rw [hp_apply]
    exact div_pos (add_pos_of_nonneg_of_pos (r.nonneg i)
      (mul_pos ht (hu_pos i))) ht1

/-- **T3 (positivity on the interior).** At a point-identified observation in
the interior of the feasible region, the radius is strictly positive:
identification there has a real margin. The proof goes through the flip lemma
`exists_pos_finDist_of_mem_interior`: at a strictly positive law the
identification criterion of `isPointIdentified_finDist_iff_of_pos` does not
mention the observation, so identification is constant on the whole interior,
and the interior is open.

**SPEC DEVIATION** (from `weak-instrument-radius-20261231/SPEC.md` §4, flagged
2026-12-31): as stated there, T3 carries no nonemptiness hypothesis on the bad
set. That form is false in the degenerate corner where `Y` is a subsingleton:
there the feasible region is all of `Y`, every observation is the same point,
a functional constant on laws (such as total mass) is point identified
everywhere, the bad set is empty, and `Metric.infDist` to the empty set is
`0` by convention — so the conclusion `0 < identificationRadius M L y` fails
while both stated hypotheses hold. The hypothesis
`(identificationBadSet M L).Nonempty` is therefore added here, in the same
form the spec itself uses for T2; it is automatic in every
positive-dimensional instance, since infeasible observations are bad and the
compact feasible region cannot exhaust a nontrivial normed space. -/
theorem identificationRadius_pos_of_isPointIdentified_of_mem_interior
    (hBad : (identificationBadSet M L).Nonempty)
    (hy : y ∈ interior (feasibleObservations M))
    (hid : IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y) :
    0 < identificationRadius M L y := by
  obtain ⟨p, hpM, hp_pos⟩ := exists_pos_finDist_of_mem_interior hy
  -- The kernel condition at the positive law `p` does not mention `y`.
  have hidp : IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) (M p.pmf) := by
    rw [hpM]
    exact hid
  have hK : ∀ d : α → ℝ, ∑ i, d i = 0 → M d = 0 → L d = 0 :=
    (isPointIdentified_finDist_iff_of_pos M L p hp_pos).mp hidp
  -- Identification is therefore constant on the whole interior.
  have hgood : ∀ y' ∈ interior (feasibleObservations M),
      IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y' := by
    intro y' hy'
    obtain ⟨p', hp'M, hp'_pos⟩ := exists_pos_finDist_of_mem_interior hy'
    have h' : IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) (M p'.pmf) :=
      (isPointIdentified_finDist_iff_of_pos M L p' hp'_pos).mpr hK
    rwa [hp'M] at h'
  -- A ball around `y` lies in the interior, hence in the good set.
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball y ε ⊆
      interior (feasibleObservations M) := by
    have hopen : IsOpen (interior (feasibleObservations M)) := isOpen_interior
    rw [Metric.isOpen_iff] at hopen
    exact hopen y hy
  have hεle : ε ≤ identificationRadius M L y := by
    rw [identificationRadius_def, Metric.le_infDist hBad]
    intro y' hy'
    by_contra hlt
    push Not at hlt
    exact hy' (hgood y' (hball (Metric.mem_ball.mpr (dist_comm y y' ▸ hlt))))
  exact hε.trans_le hεle

variable [FiniteDimensional ℝ Y] in
/-- **T2 (attainment in the closure).** Some boundary point of the bad set
realizes the radius. The attaining point is in `closure (bad set)`, not
necessarily in the bad set itself. This is the only result in the file that
needs finite dimensionality of the observation space (through the
proper-space instance). -/
theorem exists_mem_closure_dist_eq_identificationRadius
    (hBad : (identificationBadSet M L).Nonempty) :
    ∃ y' ∈ closure (identificationBadSet M L),
      dist y y' = identificationRadius M L y := by
  obtain ⟨y', hy', h⟩ := Metric.exists_mem_closure_infDist_eq_dist hBad y
  exact ⟨y', hy', h.symm⟩

end MathEconLib.Identification
