/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.RobustSlope.Recovery
public import MathEconLibExamples.RobustSlope.TrimmedDesign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact minimax slope error over all fixed designs

The experimenter chooses a price or driving force in the closed interval from zero to
`L` for each of `n` observations. With common error budget `ε > 0`, we solve the joint
optimization over the design and an arbitrary real-valued decision rule. Settings may repeat.
The design is chosen before the response vector is observed.
-/

@[expose] public section

namespace RobustSlope

variable {n k : ℕ} {ε R L : ℝ} {x : Fin n → ℝ}

/-- The heterogeneous certificate specializes to a minimum surviving distance. -/
theorem hasContrast_const_iff (he : 0 < ε) (hR : 0 < R) :
    HasContrast x (fun _ => ε) k R ↔ Survives x k (2 * ε / R) := by
  constructor
  · intro h U V hU hV
    obtain ⟨i, j, hi, hj, _, hgap⟩ := h U V hU hV
    exact ⟨i, j, hi, hj, (div_le_iff₀ hR).mpr (by linarith)⟩
  · intro h U V hU hV
    obtain ⟨i, j, hi, hj, hgap⟩ := h U V hU hV
    have hp := div_pos (mul_pos zero_lt_two he) hR
    exact ⟨i, j, hi, hj, sub_pos.mp (hp.trans_le hgap), by
      linarith [(div_le_iff₀ hR).mp hgap]⟩

/-- No design has a nonpositive uniform error radius when the noise bound is positive. -/
theorem CanEstimate.radius_pos (h : CanEstimate x (fun _ => ε) k Set.univ R)
    (he : 0 < ε) : 0 < R := by
  have h0 : 0 ≤ R := by
    have hfit : Fits x (fun _ => ε) k (fun _ => 0) 0 :=
      ⟨∅, by simp, 0, fun i _ => by simpa using he.le⟩
    linarith [canEstimate_iff_diameter.mp h _ _ _ (Set.mem_univ _) (Set.mem_univ _) hfit hfit]
  obtain ⟨i, j, _, _, hlt, hle⟩ :=
    (canEstimate_univ_iff (fun _ => he.le) h0).mp h ∅ ∅ (by simp) (by simp)
  exact lt_of_le_of_ne h0 fun hzero => by rw [← hzero, zero_mul] at hle; linarith

/-- With fewer than two shared readings no uniform error radius is finite.
The argument works even when the inliers are exact. -/
theorem sample_size_of_estimator {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i) (hR : 0 ≤ R)
    (h : CanEstimate x e k Set.univ R) : 2 * k + 2 ≤ n := by
  have hc := (canEstimate_univ_iff he hR).mp h
  have hs : Survives (fun i : Fin n => (i.val : ℝ)) k 1 := by
    intro U V hU hV
    obtain ⟨i, j, hi, hj, hij, _⟩ := hc U V hU hV
    have hne : i.val ≠ j.val := fun heq => hij.ne (congrArg x (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨i, j, hi, hj, ?_⟩
      rw [le_sub_iff_add_le, add_comm]
      change (i.val : ℝ) + 1 ≤ (j.val : ℝ)
      exact_mod_cast (show i.val + 1 ≤ j.val from hlt)
    · refine ⟨j, i, hj, hi, ?_⟩
      rw [le_sub_iff_add_le, add_comm]
      change (j.val : ℝ) + 1 ≤ (i.val : ℝ)
      exact_mod_cast (show j.val + 1 ≤ i.val from hgt)
  exact hs.sample_size zero_lt_one

/-- A radius belongs to the attainable set when some fixed design and some data-only
estimator guarantee it simultaneously for all slopes, intercepts and admissible errors. -/
def Attainable (n k : ℕ) (L ε : ℝ) : Set ℝ :=
  {R | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ L) ∧
    CanEstimate x (fun _ => ε) k Set.univ R}

/-- Full feasibility frontier, including the sample-size obstruction. -/
theorem mem_attainable_iff (hL : 0 < L) (he : 0 < ε) :
    R ∈ Attainable n k L ε ↔ 2 * k + 2 ≤ n ∧ 2 * ε * steps n k / L ≤ R := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hr := h.radius_pos he
    have hs := (hasContrast_const_iff he hr).mp ((canEstimate_univ_iff (fun _ => he.le) hr.le).mp h)
    have hp := div_pos (mul_pos zero_lt_two he) hr
    have hbound := hs.bound hp hx
    rw [← mul_div_assoc, div_le_iff₀ hr] at hbound
    exact ⟨hs.sample_size hp, (div_le_iff₀ hL).mpr (by linarith)⟩
  · rintro ⟨hn, h⟩
    have hq : 0 < (steps n k : ℝ) := Nat.cast_pos.mpr (steps_pos hn)
    have hr := (div_pos (mul_pos (mul_pos zero_lt_two he) hq) hL).trans_le h
    have hp := div_pos (mul_pos zero_lt_two he) hr
    have hb : (steps n k : ℝ) * (2 * ε / R) ≤ L := by
      rw [← mul_div_assoc, div_le_iff₀ hr]
      linarith [(div_le_iff₀ hL).mp h]
    obtain ⟨x, hx, hs⟩ := (exists_survives_iff hn hp).mpr hb
    exact ⟨x, hx, ((hasContrast_const_iff he hr).mpr hs).canEstimate⟩

/-- Exact infimum with attainment, optimizing over both the design and the estimator. -/
theorem minimax (hn : 2 * k + 2 ≤ n) (hL : 0 < L) (he : 0 < ε) :
    IsLeast (Attainable n k L ε) (2 * ε * steps n k / L) :=
  ⟨(mem_attainable_iff hL he).mpr ⟨hn, le_rfl⟩,
    fun _ h => ((mem_attainable_iff hL he).mp h).2⟩

/-- Attaining the clean-experiment radius requires exactly the budget for
`2*k+1` repetitions of each endpoint. -/
theorem clean_radius_iff (n k : ℕ) (hL : 0 < L) (he : 0 < ε) :
    2 * ε / L ∈ Attainable n k L ε ↔ 4 * k + 2 ≤ n := by
  have hr := div_pos (mul_pos zero_lt_two he) hL
  have hdiv : 2 * ε / (2 * ε / L) = L := by
    field_simp
  change (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ L) ∧
    CanEstimate x (fun _ => ε) k Set.univ (2 * ε / L)) ↔ 4 * k + 2 ≤ n
  simp only [canEstimate_univ_iff (fun _ => he.le) hr.le, hasContrast_const_iff he hr, hdiv]
  exact full_range_iff n k hL

end RobustSlope
