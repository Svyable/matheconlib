/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Identification radius controls

Acceptance controls for `MathEconLib.Identification.identificationRadius` on
the encouragement-design fixture of `PartialIdentification.lean` (response
types always-taker, complier, defier, never-taker; take-up rates
`P(D=1|Z=0) = 1/4`, `P(D=1|Z=1) = 1/2`), re-declared here since the originals
are private to that test file. All distances are in the Pi **sup norm** on
`Fin 2 → ℝ`.

* **P1.** The defier share has radius `0` at the observed `encY` (it is not
  point identified there).
* **P2.** The defier share has radius `0` at *every* observation: where it is
  point identified at all (the stratum `y 1 = 1`), it is a limit of bad
  points. Zero margin everywhere — the finite shadow of a weak instrument.
* **P3.** The always-taker share has radius `1/8` at `encY`: the distance to
  the boundary of the feasible region, attained in the closure at
  `(3/8, 3/8)`. The binding facet is the zero-first-stage facet `y 0 = y 1`;
  the radius is half the observed first-stage contrast `1/4`.
* **P4.** Closed form at every feasible `y`:
  `radius = min (y 0) (min ((y 1 - y 0) / 2) (1 - y 1))`.
* **F1.** The falsifier of the naive headline "positive radius iff point
  identified": with `M = proj 0`, `L = proj 1` on `Fin 3`, the point `1` is
  point identified with radius `0`.
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability
open scoped BigOperators

private noncomputable def encObs : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![(LinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ),
    (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) +
      (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)]

private noncomputable def encY : Fin 2 → ℝ := ![1 / 4, 1 / 2]

private noncomputable def defierShare : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (2 : Fin 4)

private noncomputable def takerShare : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (0 : Fin 4)

/-- Coordinates of a law in the fiber over `y`: the first take-up rate is
`q 0` and the second is `q 0 + q 1`. -/
private theorem enc_fiber_coords {q : FinDist (Fin 4)} {y : Fin 2 → ℝ}
    (hq : encObs q.pmf = y) : q.pmf 0 = y 0 ∧ q.pmf 0 + q.pmf 1 = y 1 := by
  have h0 := congrFun hq (0 : Fin 2)
  have h1 := congrFun hq (1 : Fin 2)
  simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.add_apply, LinearMap.proj_apply] at h0 h1
  exact ⟨h0, h1⟩

/-- The feasible region of the encouragement design is the triangle
`0 ≤ y 0`, `y 0 ≤ y 1`, `y 1 ≤ 1`. -/
private theorem enc_feasibleObservations :
    feasibleObservations encObs
      = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ 1} := by
  ext y
  simp only [mem_feasibleObservations, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨h0, h1⟩ := enc_fiber_coords hq
    have hsum := q.sum_one
    rw [Fin.sum_univ_four] at hsum
    refine ⟨by rw [← h0]; exact q.nonneg 0, by rw [← h0, ← h1]; linarith [q.nonneg 1],
      by rw [← h1]; linarith [q.nonneg 2, q.nonneg 3]⟩
  · rintro ⟨h0, h01, h1⟩
    let q : FinDist (Fin 4) := ⟨![y 0, y 1 - y 0, 0, 1 - y 1], fun i => by
      fin_cases i
      · show (0:ℝ) ≤ y 0
        exact h0
      · show (0:ℝ) ≤ y 1 - y 0
        linarith
      · show (0:ℝ) ≤ 0
        exact le_refl 0
      · show (0:ℝ) ≤ 1 - y 1
        linarith, by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring⟩
    have hq_apply : ∀ i, q.pmf i = ![y 0, y 1 - y 0, 0, 1 - y 1] i :=
      fun i => rfl
    refine ⟨q, ?_⟩
    funext j
    fin_cases j
    · show (encObs q.pmf) 0 = y 0
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        LinearMap.proj_apply, hq_apply]
    · show (encObs q.pmf) 1 = y 1
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply,
        LinearMap.proj_apply, hq_apply]
      ring

/-- The always-taker share equals `y 0` on the whole fiber, so it is point
identified at every feasible observation. -/
private theorem enc_taker_isPointIdentified {y : Fin 2 → ℝ}
    (hy : y ∈ feasibleObservations encObs) :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
      (fun q => takerShare q.pmf) y := by
  obtain ⟨q₀, hq₀⟩ := hy
  refine isPointIdentified_iff.mpr ⟨q₀, Set.mem_univ _, hq₀, fun q _ hq => ?_⟩
  have e1 : q.pmf 0 = y 0 := (enc_fiber_coords hq).1
  have e2 : q₀.pmf 0 = y 0 := (enc_fiber_coords hq₀).1
  simp only [takerShare, LinearMap.proj_apply]
  rw [e1, e2]

/-- For the always-taker share, the bad set is exactly the infeasible set. -/
private theorem enc_taker_badSet :
    identificationBadSet encObs takerShare = (feasibleObservations encObs)ᶜ := by
  ext y
  simp only [mem_identificationBadSet, Set.mem_compl_iff]
  constructor
  · intro h hy
    exact h (enc_taker_isPointIdentified hy)
  · intro h hid
    obtain ⟨t, ht⟩ := hid
    have hmem : t ∈ identifiedSet Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
        (fun q => takerShare q.pmf) y := by
      rw [ht]
      exact Set.mem_singleton t
    obtain ⟨q, -, hq, -⟩ := mem_identifiedSet.mp hmem
    exact h ⟨q, hq⟩

/-- The defier share at a feasible observation is point identified exactly on
the stratum `y 1 = 1`, where the defier cell is forced to be empty. -/
private theorem enc_defier_isPointIdentified_iff {y : Fin 2 → ℝ}
    (hy : y ∈ feasibleObservations encObs) :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
        (fun q => defierShare q.pmf) y ↔ y 1 = 1 := by
  have hy' := hy
  rw [enc_feasibleObservations] at hy'
  obtain ⟨h0, h01, h1le⟩ := hy'
  obtain ⟨q₀, hq₀⟩ := hy
  -- Every law in the fiber has defier mass at most `1 - y 1`, and both
  -- extremes `0` and `1 - y 1` are attained.
  have hmax : ∀ q : FinDist (Fin 4), encObs q.pmf = y → q.pmf 2 ≤ 1 - y 1 := by
    intro q hq
    obtain ⟨h0q, h1q⟩ := enc_fiber_coords hq
    have hsum := q.sum_one
    rw [Fin.sum_univ_four] at hsum
    have h3 := q.nonneg 3
    linarith
  classical
  let qA : FinDist (Fin 4) := ⟨![y 0, y 1 - y 0, 0, 1 - y 1], fun i => by
    fin_cases i
    · show (0:ℝ) ≤ y 0
      exact h0
    · show (0:ℝ) ≤ y 1 - y 0
      linarith
    · show (0:ℝ) ≤ 0
      exact le_refl 0
    · show (0:ℝ) ≤ 1 - y 1
      linarith, by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring⟩
  let qB : FinDist (Fin 4) := ⟨![y 0, y 1 - y 0, 1 - y 1, 0], fun i => by
    fin_cases i
    · show (0:ℝ) ≤ y 0
      exact h0
    · show (0:ℝ) ≤ y 1 - y 0
      linarith
    · show (0:ℝ) ≤ 1 - y 1
      linarith
    · show (0:ℝ) ≤ 0
      exact le_refl 0, by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring⟩
  have hqA_apply : ∀ i, qA.pmf i = ![y 0, y 1 - y 0, 0, 1 - y 1] i :=
    fun i => rfl
  have hqB_apply : ∀ i, qB.pmf i = ![y 0, y 1 - y 0, 1 - y 1, 0] i :=
    fun i => rfl
  have hqA : encObs qA.pmf = y := by
    funext j
    fin_cases j
    · show (encObs qA.pmf) 0 = y 0
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        LinearMap.proj_apply, hqA_apply]
    · show (encObs qA.pmf) 1 = y 1
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply,
        LinearMap.proj_apply, hqA_apply]
      ring
  have hqB : encObs qB.pmf = y := by
    funext j
    fin_cases j
    · show (encObs qB.pmf) 0 = y 0
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        LinearMap.proj_apply, hqB_apply]
    · show (encObs qB.pmf) 1 = y 1
      simp only [encObs, LinearMap.pi_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply,
        LinearMap.proj_apply, hqB_apply]
      ring
  have hqA2 : defierShare qA.pmf = 0 := by
    simp only [defierShare, LinearMap.proj_apply, hqA_apply,
      Matrix.cons_val]
  have hqB2 : defierShare qB.pmf = 1 - y 1 := by
    simp only [defierShare, LinearMap.proj_apply, hqB_apply,
      Matrix.cons_val]
  constructor
  · intro hid
    by_contra hne
    exact not_isPointIdentified_of_ne (Set.mem_univ qA) hqA (Set.mem_univ qB) hqB
      (by rw [hqA2, hqB2]; exact (sub_ne_zero.mpr (Ne.symm hne)).symm) hid
  · intro hy1
    refine isPointIdentified_iff.mpr ⟨q₀, Set.mem_univ _, hq₀, fun q _ hq => ?_⟩
    have h2 : q.pmf 2 = 0 := by
      have := hmax q hq
      rw [hy1] at this
      have hnn := q.nonneg 2
      linarith
    have h20 : q₀.pmf 2 = 0 := by
      have := hmax q₀ hq₀
      rw [hy1] at this
      have hnn := q₀.nonneg 2
      linarith
    simp only [defierShare, LinearMap.proj_apply]
    rw [h2, h20]

/-- The defier share is not point identified at `encY`. -/
private theorem enc_defier_not_isPointIdentified_encY :
    ¬ IsPointIdentified Set.univ (fun q : FinDist (Fin 4) => encObs q.pmf)
      (fun q => defierShare q.pmf) encY := by
  have hy : encY ∈ feasibleObservations encObs := by
    rw [enc_feasibleObservations]
    exact ⟨by norm_num [encY], by norm_num [encY], by norm_num [encY]⟩
  have := (enc_defier_isPointIdentified_iff hy).not
  apply this.mpr
  norm_num [encY]

/-- **P1.** The defier radius at `encY` is `0`. -/
theorem enc_radius_defier_encY :
    identificationRadius encObs defierShare encY = 0 :=
  identificationRadius_eq_zero_of_not_isPointIdentified
    enc_defier_not_isPointIdentified_encY

/-- **P2.** The defier radius is `0` at every observation. -/
theorem enc_radius_defier (y : Fin 2 → ℝ) :
    identificationRadius encObs defierShare y = 0 := by
  have hBad : (identificationBadSet encObs defierShare).Nonempty :=
    ⟨encY, enc_defier_not_isPointIdentified_encY⟩
  rw [identificationRadius_eq_zero_iff hBad, Metric.mem_closure_iff]
  intro ε hε
  by_cases hy : y ∈ identificationBadSet encObs defierShare
  · exact ⟨y, hy, by simp [dist_self, hε]⟩
  · -- `y` is good, hence feasible with `y 1 = 1`; step down by `ε / 2`.
    rw [mem_identificationBadSet] at hy
    have hfeas : y ∈ feasibleObservations encObs := by
      by_contra h
      exact hy (not_isPointIdentified_of_not_mem_feasibleObservations h)
    have hy1 : y 1 = 1 := (enc_defier_isPointIdentified_iff hfeas).mp (by
      by_contra h
      exact hy h)
    refine ⟨![y 0, y 1 - ε / 2], ?_, ?_⟩
    · -- The stepped-down point is bad: its second coordinate is not `1`.
      by_cases h' : ![y 0, y 1 - ε / 2] ∈ feasibleObservations encObs
      · rw [mem_identificationBadSet]
        have hne : (![y 0, y 1 - ε / 2] : Fin 2 → ℝ) 1 ≠ 1 := by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hy1]
          linarith
        exact fun hid => hne ((enc_defier_isPointIdentified_iff h').mp hid)
      · exact not_isPointIdentified_of_not_mem_feasibleObservations h'
    · -- Its sup-norm distance from `y` is `ε / 2 < ε`.
      have hle : dist y ![y 0, y 1 - ε / 2] ≤ ε / 2 := by
        rw [dist_pi_le_iff (by positivity : (0:ℝ) ≤ ε / 2), Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, dist_self]
          positivity
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
            Real.dist_eq]
          have hsub : y 1 - (y 1 - ε / 2) = ε / 2 := by ring
          rw [hsub, abs_of_pos (by positivity : (0:ℝ) < ε / 2)]
      exact lt_of_le_of_lt hle (by linarith)

/-- The bad set of the always-taker share is nonempty. -/
private theorem enc_taker_badSet_nonempty :
    (identificationBadSet encObs takerShare).Nonempty := by
  refine ⟨![2, 0], ?_⟩
  rw [enc_taker_badSet]
  simp only [Set.mem_compl_iff, enc_feasibleObservations, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push Not
  intro _ h
  norm_num at h

/-- Coordinate distances bound the sup-norm distance from below. -/
private theorem dist_encY_ge_of_bad {z : Fin 2 → ℝ}
    (hz : z ∈ identificationBadSet encObs takerShare) :
    1 / 8 ≤ dist encY z := by
  rw [enc_taker_badSet, Set.mem_compl_iff, enc_feasibleObservations,
    Set.mem_ofPred_eq] at hz
  push Not at hz
  -- One of the three feasibility clauses fails for `z`.
  have h0 := dist_le_pi_dist encY z (0 : Fin 2)
  have h1 := dist_le_pi_dist encY z (1 : Fin 2)
  simp only [encY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq] at h0 h1
  by_cases hc0 : z 0 < 0
  · have habs : |(1:ℝ) / 4 - z 0| = 1 / 4 - z 0 := abs_of_pos (by linarith)
    have hle : (1:ℝ) / 4 - z 0 ≤ dist encY z := habs ▸ h0
    linarith
  · push Not at hc0
    by_cases hc01 : z 1 < z 0
    · -- Both coordinate distances are `< 1/8` would force `z 0 < 3/8 < z 1`.
      by_contra hlt
      push Not at hlt
      have hz0 : z 0 < 3 / 8 := by
        have habs : |1 / 4 - z 0| < 1 / 8 := lt_of_le_of_lt h0 hlt
        rw [abs_lt] at habs
        linarith
      have hz1 : 3 / 8 < z 1 := by
        have habs : |1 / 2 - z 1| < 1 / 8 := lt_of_le_of_lt h1 hlt
        rw [abs_lt] at habs
        linarith
      linarith
    · push Not at hc01
      -- Then the failing clause is `z 1 ≤ 1`.
      have hz1 : (1:ℝ) < z 1 := hz hc0 hc01
      have habs : |(1:ℝ) / 2 - z 1| = z 1 - 1 / 2 := by
        rw [abs_sub_comm (1 / 2 : ℝ) (z 1)]
        exact abs_of_pos (by linarith)
      have hle : z 1 - 1 / 2 ≤ dist encY z := habs ▸ h1
      linarith

/-- **P3.** The always-taker radius at `encY` is `1/8`. -/
theorem enc_radius_taker_encY :
    identificationRadius encObs takerShare encY = 1 / 8 := by
  apply le_antisymm
  · -- Approach the diagonal facet from the infeasible side.
    apply le_of_forall_pos_le_add
    intro t ht
    have hz : (![3 / 8 + t, 3 / 8] : Fin 2 → ℝ)
        ∈ identificationBadSet encObs takerShare := by
      rw [enc_taker_badSet, Set.mem_compl_iff, enc_feasibleObservations]
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one
        ]
      push Not
      intro _ hle
      linarith
    calc identificationRadius encObs takerShare encY
        ≤ dist encY ![3 / 8 + t, 3 / 8] := Metric.infDist_le_dist_of_mem hz
      _ ≤ 1 / 8 + t := by
          rw [dist_pi_le_iff (by positivity : (0:ℝ) ≤ 1 / 8 + t), Fin.forall_fin_two]
          constructor
          · simp only [encY, Matrix.cons_val_zero, Real.dist_eq]
            rw [abs_of_neg (by linarith : (1:ℝ) / 4 - (3 / 8 + t) < 0)]
            linarith
          · simp only [encY, Matrix.cons_val_one, Matrix.cons_val_zero,
              Real.dist_eq]
            rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2 - 3 / 8)]
            linarith
  · show (1:ℝ) / 8 ≤ Metric.infDist encY (identificationBadSet encObs takerShare)
    rw [Metric.le_infDist enc_taker_badSet_nonempty]
    intro z hz
    exact dist_encY_ge_of_bad hz

/-- **P4.** The always-taker radius at a feasible `y` is the sup-norm distance
to the boundary of the feasible triangle:
`min (y 0) (min ((y 1 - y 0) / 2) (1 - y 1))`. -/
theorem enc_radius_taker {y : Fin 2 → ℝ} (hy : y ∈ feasibleObservations encObs) :
    identificationRadius encObs takerShare y
      = min (y 0) (min ((y 1 - y 0) / 2) (1 - y 1)) := by
  rw [enc_feasibleObservations] at hy
  obtain ⟨h0, h01, h1le⟩ := hy
  have hbad : ∀ z : Fin 2 → ℝ, z ∉ feasibleObservations encObs →
      z ∈ identificationBadSet encObs takerShare := by
    intro z hz
    rw [enc_taker_badSet]
    exact hz
  apply le_antisymm
  · -- The radius is at most each facet slack, by approaching each facet
    -- from the infeasible side.
    have hub : ∀ c : ℝ, (∀ t : ℝ, 0 < t → ∃ z ∈ identificationBadSet encObs
        takerShare, dist y z ≤ c + t) → identificationRadius encObs takerShare y ≤ c := by
      intro c hc
      apply le_of_forall_pos_le_add
      intro t ht
      obtain ⟨z, hz, hdist⟩ := hc t ht
      exact (Metric.infDist_le_dist_of_mem hz).trans hdist
    apply le_min
    · apply hub
      intro t ht
      refine ⟨![-t, y 1], hbad _ ?_, ?_⟩
      · rw [enc_feasibleObservations]
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one
          ]
        push Not
        intro hA _
        linarith
      · rw [dist_pi_le_iff (by linarith : (0:ℝ) ≤ y 0 + t), Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, Real.dist_eq]
          rw [abs_of_pos (by linarith : (0:ℝ) < y 0 - -t)]
          linarith
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, dist_self]
          linarith
    · apply le_min
      · apply hub
        intro t ht
        refine ⟨![y 0 + (y 1 - y 0) / 2 + t, y 1 - (y 1 - y 0) / 2 - t], hbad _ ?_, ?_⟩
        · rw [enc_feasibleObservations]
          simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one
            ]
          push Not
          intro _ hle
          linarith
        · rw [dist_pi_le_iff (by linarith : (0:ℝ) ≤ (y 1 - y 0) / 2 + t),
            Fin.forall_fin_two]
          constructor
          · simp only [Matrix.cons_val_zero, Real.dist_eq]
            rw [abs_of_neg (by linarith : y 0 - (y 0 + (y 1 - y 0) / 2 + t) < 0)]
            linarith
          · simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
              Real.dist_eq]
            rw [abs_of_pos (by linarith : (0:ℝ) < y 1 - (y 1 - (y 1 - y 0) / 2 - t))]
            linarith
      · apply hub
        intro t ht
        refine ⟨![y 0, 1 + t], hbad _ ?_, ?_⟩
        · rw [enc_feasibleObservations]
          simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one
            ]
          push Not
          intro _ _
          linarith
        · rw [dist_pi_le_iff (by linarith : (0:ℝ) ≤ 1 - y 1 + t),
            Fin.forall_fin_two]
          constructor
          · simp only [Matrix.cons_val_zero, dist_self]
            linarith
          · simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
              Real.dist_eq]
            rw [abs_of_neg (by linarith : y 1 - (1 + t) < 0)]
            linarith
  · -- Every bad point is at distance at least the minimum facet slack.
    show min (y 0) (min ((y 1 - y 0) / 2) (1 - y 1))
      ≤ Metric.infDist y (identificationBadSet encObs takerShare)
    rw [Metric.le_infDist enc_taker_badSet_nonempty]
    intro z hz
    rw [enc_taker_badSet, Set.mem_compl_iff, enc_feasibleObservations,
      Set.mem_ofPred_eq] at hz
    push Not at hz
    have h0d := dist_le_pi_dist y z (0 : Fin 2)
    have h1d := dist_le_pi_dist y z (1 : Fin 2)
    simp only [Real.dist_eq] at h0d h1d
    by_cases hc0 : z 0 < 0
    · refine le_trans (min_le_left _ _) ?_
      have : y 0 ≤ |y 0 - z 0| := by
        rw [abs_of_pos (by linarith : (0:ℝ) < y 0 - z 0)]
        linarith
      exact this.trans h0d
    · push Not at hc0
      by_cases hc01 : z 1 < z 0
      · refine le_trans ((min_le_right _ _).trans (min_le_left _ _)) ?_
        -- `dist ≥ (y 1 - y 0) / 2`: otherwise both coordinates are too close.
        by_contra hlt
        push Not at hlt
        have hz0 : z 0 ≤ y 0 + dist y z := by
          have h := le_trans (neg_le_abs (y 0 - z 0)) h0d
          linarith
        have hz1 : y 1 - dist y z ≤ z 1 := by
          have h := le_trans (le_abs_self (y 1 - z 1)) h1d
          linarith
        linarith
      · push Not at hc01
        have hz1 : (1:ℝ) < z 1 := hz hc0 hc01
        refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
        have : 1 - y 1 ≤ |y 1 - z 1| := by
          rw [abs_of_neg (by linarith : y 1 - z 1 < 0)]
          linarith
        exact this.trans h1d

/-- **F1 (falsifier control).** With `M = proj 0` and `L = proj 1` on
`Fin 3`, the observation `1` is point identified — the fiber is the single
law `![1, 0, 0]` — but its identification radius is `0`, since every
`y' < 1` is bad. So "positive radius iff point identified" is false; the
interior hypothesis in the positivity theorem is essential. -/
theorem falsifier_point_identified_radius_zero :
    IsPointIdentified Set.univ
        (fun q : FinDist (Fin 3) =>
          (LinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) q.pmf)
        (fun q => (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) q.pmf)
        (1 : ℝ) ∧
      identificationRadius (LinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (1 : ℝ) = 0 := by
  constructor
  · -- The fiber over `1` is the single law `pure 0`.
    refine isPointIdentified_iff.mpr ⟨FinDist.pure 0, Set.mem_univ _, ?_, ?_⟩
    · simp only [LinearMap.proj_apply, FinDist.pure_pmf_self]
    · intro q _ hq
      simp only [LinearMap.proj_apply] at hq ⊢
      have hq0 : q = FinDist.pure 0 := FinDist.eq_pure_of_pmf_eq_one hq
      rw [hq0]
  · -- Bad points accumulate at `1` from below.
    have hBad : (identificationBadSet
        (LinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)).Nonempty := by
      refine ⟨2, ?_⟩
      rw [mem_identificationBadSet]
      apply not_isPointIdentified_of_not_mem_feasibleObservations
      rw [mem_feasibleObservations]
      push Not
      intro q hq
      simp only [LinearMap.proj_apply] at hq
      have := q.nonneg 0
      have hle : q.pmf 0 ≤ 1 := q.pmf_le_one 0
      linarith
    rw [identificationRadius_eq_zero_iff hBad, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨1 - ε / 2, ?_, ?_⟩
    · by_cases hneg : (1:ℝ) - ε / 2 < 0
      · rw [mem_identificationBadSet]
        apply not_isPointIdentified_of_not_mem_feasibleObservations
        rw [mem_feasibleObservations]
        push Not
        intro q hq
        simp only [LinearMap.proj_apply] at hq
        have := q.nonneg 0
        linarith
      · push Not at hneg
        -- Two laws over `1 - ε / 2` with different `L`-values.
        have hlt : (1:ℝ) - ε / 2 < 1 := by linarith
        classical
        let qA : FinDist (Fin 3) := ⟨![1 - ε / 2, ε / 2, 0], fun i => by
          fin_cases i
          · show (0:ℝ) ≤ 1 - ε / 2
            linarith
          · show (0:ℝ) ≤ ε / 2
            linarith
          · show (0:ℝ) ≤ 0
            exact le_refl 0, by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring⟩
        let qB : FinDist (Fin 3) := ⟨![1 - ε / 2, 0, ε / 2], fun i => by
          fin_cases i
          · show (0:ℝ) ≤ 1 - ε / 2
            linarith
          · show (0:ℝ) ≤ 0
            exact le_refl 0
          · show (0:ℝ) ≤ ε / 2
            linarith, by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring⟩
        rw [mem_identificationBadSet]
        refine not_isPointIdentified_of_ne (Set.mem_univ qA) ?_ (Set.mem_univ qB) ?_ ?_
        · simp only [LinearMap.proj_apply]
          rfl
        · simp only [LinearMap.proj_apply]
          rfl
        · simp only [LinearMap.proj_apply]
          show (ε / 2 : ℝ) ≠ 0
          positivity
    · rw [Real.dist_eq]
      have hsub : (1:ℝ) - (1 - ε / 2) = ε / 2 := by ring
      rw [hsub, abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
      linarith

-- Both radius headlines are pinned through the MathEconLib umbrella.
section PublicPins

variable {α Y : Type*} [Fintype α] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

example (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y)
    (h : ¬ IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y) :
    identificationRadius M L y = 0 :=
  identificationRadius_eq_zero_of_not_isPointIdentified h

example (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y y' : Y)
    (h : dist y y' < identificationRadius M L y) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y ↔
      IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
        (fun q => L q.pmf) y' :=
  isPointIdentified_stable h

example (M : (α → ℝ) →ₗ[ℝ] Y) (L : (α → ℝ) →ₗ[ℝ] ℝ) (y : Y)
    (hBad : (identificationBadSet M L).Nonempty)
    (hy : y ∈ interior (feasibleObservations M))
    (hid : IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => L q.pmf) y) :
    0 < identificationRadius M L y :=
  identificationRadius_pos_of_isPointIdentified_of_mem_interior hBad hy hid

end PublicPins
