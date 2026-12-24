/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ShortestPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-based construction of a stochastic shortest-path drift certificate

A finite exit rank and a uniform lower bound on the mass moving to a
strictly lower rank suffice to construct a unit-drift potential explicitly.
The reset-to-maximum recurrence is exact, so the maximum rank and the lower
probability alone cannot justify a rank divided by probability estimate.
The stationary trap certificate is a logically separate obstruction.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped BigOperators
namespace MathEconLib.DynamicProgramming.StochasticBellman

/-- Unit-drift potential for rank r, with reset rank L and lower-row mass q. -/
def rankPotential (q : ℝ) (L r : ℕ) : ℝ :=
  (∑ j ∈ Finset.range r, q^j)/q^L

@[simp] theorem rankPotential_zero (q : ℝ) (L : ℕ) : rankPotential q L 0 = 0 := by
  simp [rankPotential]

theorem rankPotential_mono {q : ℝ} (hq : 0 < q) (L : ℕ) :
    Monotone (rankPotential q L) := by
  intro r s hrs
  unfold rankPotential
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr hrs)
      (fun _ _ _ => by positivity)) (by positivity)

theorem rankPotential_pos {q : ℝ} (hq : 0 < q) (L : ℕ) {r : ℕ} (hr : 0 < r) :
    0 < rankPotential q L r := by
  unfold rankPotential
  apply div_pos _ (by positivity)
  have h : q^0 ≤ ∑ j ∈ Finset.range r, q^j :=
    Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr hr)
  simpa using (zero_lt_one.trans_le (by simpa using h) : (0:ℝ) < ∑ j ∈ Finset.range r, q^j)

theorem rankPotential_succ (q : ℝ) (L r : ℕ) :
    rankPotential q L (r+1) = q*rankPotential q L r + 1/q^L := by
  unfold rankPotential
  rw [Finset.sum_range_succ']
  simp only [pow_zero,pow_succ',←Finset.mul_sum]
  ring

private theorem rank_geom (q : ℝ) (L : ℕ) :
    (1-q)*(∑ j ∈ Finset.range L, q^j)=1-q^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,pow_succ]
    calc
      _ = (1-q)*(∑ j ∈ Finset.range L, q^j)+(1-q)*q^L := by ring
      _ = _ := by rw [ih]; ring

/-- Exact reset-chain equation, including the boundary q=1. -/
theorem rankPotential_reset {q : ℝ} (hq : 0 < q) (L r : ℕ) :
    q*rankPotential q L r+(1-q)*rankPotential q L L =
      rankPotential q L (r+1)-1 := by
  have hpos : q^L ≠ 0 := pow_ne_zero _ hq.ne'
  have he : (1-q)*rankPotential q L L = 1/q^L-1 := by
    unfold rankPotential
    rw [mul_div_assoc,rank_geom]
    field_simp
  rw [rankPotential_succ,he]
  ring

variable {S A : Type*} [Fintype S] [DecidableEq S] (M : Model S A)

/-- A checkable rank witness. Lower-rank mass uses the existing finite
expectation of an indicator; no independent distribution API is added. -/
structure ExitRankCertificate where
  exit : Finset S
  rank : S → ℕ
  maxRank : ℕ
  q : ℝ
  q_pos : 0 < q
  q_le_one : q ≤ 1
  rank_le : ∀ s, rank s ≤ maxRank
  rank_zero : ∀ s, rank s = 0 ↔ s ∈ exit
  exit_absorbing : ∀ s ∈ exit, ∀ a ∈ M.menu s, M.row s a = FinDist.pure s
  exit_reward : ∀ s ∈ exit, ∀ a ∈ M.menu s, M.reward s a = 0
  progress : ∀ s ∉ exit, ∀ a ∈ M.menu s,
    q ≤ (M.row s a).expect (fun t => if rank t < rank s then (1:ℝ) else 0)

namespace ExitRankCertificate
variable (C : ExitRankCertificate M)

/-- The rank table constructs the existing drift certificate with unit decrement. -/
def toDriftCertificate : DriftCertificate M where
  exit := C.exit
  potential := fun s => rankPotential C.q C.maxRank (C.rank s)
  cost := fun _ => 1
  exit_absorbing := C.exit_absorbing
  exit_reward := C.exit_reward
  potential_exit := by
    intro s hs
    rw [(C.rank_zero s).2 hs,rankPotential_zero]
  potential_pos := by
    intro s hs
    exact rankPotential_pos C.q_pos C.maxRank (Nat.pos_of_ne_zero (fun h => hs ((C.rank_zero s).1 h)))
  cost_pos := fun _ _ => one_pos
  drift := by
    intro s hs a ha
    let d := M.row s a
    let I := fun t => if C.rank t < C.rank s then (1:ℝ) else 0
    let H := rankPotential C.q C.maxRank C.maxRank
    let B := rankPotential C.q C.maxRank (C.rank s-1)
    have hr : 0 < C.rank s := Nat.pos_of_ne_zero (fun h => hs ((C.rank_zero s).1 h))
    have hBH : B ≤ H := rankPotential_mono C.q_pos C.maxRank (by
      have := C.rank_le s
      omega)
    have hdom : d.expect (fun t => rankPotential C.q C.maxRank (C.rank t)) ≤
        d.expect (fun t => H-(H-B)*I t) := by
      apply d.expect_mono
      intro t
      by_cases ht : C.rank t < C.rank s
      · have h := rankPotential_mono C.q_pos C.maxRank (show C.rank t ≤ C.rank s-1 by omega)
        simp only [I,if_pos ht,mul_one]
        dsimp [B] at h
        linarith only [h]
      · have h := rankPotential_mono C.q_pos C.maxRank (C.rank_le t)
        simpa [I,ht,H] using h
    have he : d.expect (fun t => H-(H-B)*I t) = H-(H-B)*d.expect I := by
      change d.expect ((fun _ => H)-(fun t => (H-B)*I t)) = _
      rw [FinDist.expect_sub,FinDist.expect_const]
      have hf := d.expect_smul (H-B) I
      simp only [Pi.smul_apply,smul_eq_mul] at hf
      rw [hf]
    rw [he] at hdom
    have hprob : C.q ≤ d.expect I := C.progress s hs a ha
    have hmul := mul_le_mul_of_nonneg_left hprob (sub_nonneg.mpr hBH)
    have hreset := rankPotential_reset C.q_pos C.maxRank (C.rank s-1)
    rw [show C.rank s-1+1=C.rank s by omega] at hreset
    change C.q*B+(1-C.q)*H = _ at hreset
    change d.expect (fun t => rankPotential C.q C.maxRank (C.rank t)) ≤
      rankPotential C.q C.maxRank (C.rank s)-1
    nlinarith only [hdom,hmul,hreset]

end ExitRankCertificate

/-- A set with a feasible support-preserving action at every state cannot
be disjoint from exits of any positive drift certificate. -/
theorem no_drift_on_trap (C : DriftCertificate M) (T : Finset S) (hne : T.Nonempty)
    (hdis : ∀ s ∈ T, s ∉ C.exit)
    (htrap : ∀ s ∈ T, ∃ a ∈ M.menu s, (M.row s a).support ⊆ T) : False := by
  classical
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image T C.potential hne
  obtain ⟨a,ha,hsupp⟩ := htrap s hs
  have hlow : C.potential s ≤ (M.row s a).expect C.potential := by
    rw [←(M.row s a).expect_const (C.potential s)]
    exact (M.row s a).expect_mono_of_support _ _ (fun t ht => hmin t (hsupp ht))
  have hd := C.drift s (hdis s hs) a ha
  have hc := C.cost_pos s (hdis s hs)
  linarith

/-- At two ranks and success probability one half, resetting to the top
makes rank/probability too small even for this elementary recurrence. -/
theorem rankPotential_half_two :
    rankPotential (1/2) 2 1 = 4 ∧ rankPotential (1/2) 2 2 = 6 := by
  norm_num [rankPotential,Finset.sum_range_succ]

end MathEconLib.DynamicProgramming.StochasticBellman

end
