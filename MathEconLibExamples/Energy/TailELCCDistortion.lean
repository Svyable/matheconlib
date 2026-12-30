/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Distortion
public import MathEconLibExamples.Energy.TailELCC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp distributional sensitivity of capped-law upper-tail loss

Connect the finite distorted upper-level integral to the existing capped-law
CVaR from TailELCC #1578 (77de6cd211ad40d60adfffa886e07e5b1826e5b1).
This uses a one-pair mass transfer at a maximizing law; it needs neither an
ordering on outcomes nor a tie-breaking convention. It uses the same
fractional-tail convention as AgriLib/TailDuality at 22e9de333403f2b7b4528847167b5160e978e691,
but does not copy that proof or require AgriLib as a dependency.
-/

@[expose] public noncomputable section
open scoped BigOperators
open MathEconLib.Probability
namespace MathEconLibExamples.FirmCapacity

variable {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (τ : Set.Ioc (0 : ℝ) 1)

private theorem tail_no_profitable_transfer (X : Ω → ℝ) {Q : FinDist Ω}
    (hQ : Q ∈ tailLaws P τ)
    (hmax : ∀ R ∈ tailLaws P τ, R.expect X ≤ Q.expect X)
    {i j : Ω} (hij : X j < X i) (hslack : τ.val * Q.pmf i < P.pmf i)
    (hj : 0 < Q.pmf j) : False := by
  classical
  have hn : i ≠ j := fun e ↦ hij.ne (congrArg X e).symm
  let δ := min (Q.pmf j) (P.pmf i / τ.val - Q.pmf i)
  have hδ : 0 < δ := lt_min hj (sub_pos.mpr ((lt_div_iff₀ τ.property.1).mpr
    (by simpa only [mul_comm] using hslack)))
  have hδj : δ ≤ Q.pmf j := min_le_left _ _
  have hδi : δ ≤ P.pmf i / τ.val - Q.pmf i := min_le_right _ _
  let r := fun x ↦ Q.pmf x + (if x = i then δ else 0) - (if x = j then δ else 0)
  have hrn (x) : 0 ≤ r x := by
    by_cases hi : x = i
    · subst x
      simpa [r,hn] using add_nonneg (Q.nonneg i) hδ.le
    · by_cases he : x = j
      · subst x
        simpa [r,hi] using sub_nonneg.mpr hδj
      · simp [r,hi,he]
  have hrs : ∑ x, r x = 1 := by
    simp [r,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  let R : FinDist Ω := ⟨r,hrn,hrs⟩
  have hR : R ∈ tailLaws P τ := by
    intro x
    change τ.val * r x ≤ P.pmf x
    by_cases hi : x = i
    · subst x
      have he : Q.pmf i + δ ≤ P.pmf i / τ.val := by linarith
      simpa [r,hn,mul_comm] using (le_div_iff₀ τ.property.1).mp he
    · by_cases he : x = j
      · subst x
        have hh : r j ≤ Q.pmf j := by simp [r,hi,hδ.le]
        exact (mul_le_mul_of_nonneg_left hh τ.property.1.le).trans (hQ j)
      · simpa [r,hi,he] using hQ x
  have he : R.expect X = Q.expect X + δ*X i - δ*X j := by
    simp only [FinDist.expect_eq_sum,smul_eq_mul]
    calc
      _ = ∑ x, (Q.pmf x * X x + (if x = i then δ*X i else 0) -
          (if x = j then δ*X j else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        change r x * X x = _
        by_cases hi : x = i
        · subst x
          simp [r,hn]
          ring
        · by_cases he : x = j
          · subst x
            simp [r,hn.symm]
            ring
          · simp [r,hi,he]
      _ = _ := by simp [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hw := hmax R hR
  rw [he] at hw
  nlinarith only [hw,mul_pos hδ (sub_pos.mpr hij)]

/-- Every maximizing capped tail law simultaneously realizes the largest
possible mass on every inclusive upper-level set. -/
theorem maximizing_tail_event (X : Ω → ℝ) {Q : FinDist Ω}
    (hQ : Q ∈ tailLaws P τ)
    (hmax : ∀ R ∈ tailLaws P τ, R.expect X ≤ Q.expect X) (t : ℝ) :
    Q.probEvent {x | t ≤ X x} = min 1 (P.probEvent {x | t ≤ X x} / τ.val) := by
  classical
  have hcap : τ.val * Q.probEvent {x | t ≤ X x} ≤ P.probEvent {x | t ≤ X x} := by
    rw [FinDist.probEvent_eq_sum_ite,FinDist.probEvent_eq_sum_ite,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    by_cases hm : t ≤ X x
    · simpa [hm] using hQ x
    · simp [hm]
  have hle : Q.probEvent {x | t ≤ X x} ≤
      min 1 (P.probEvent {x | t ≤ X x} / τ.val) :=
    le_min (Q.probEvent_le_one _) ((le_div_iff₀ τ.property.1).mpr
      (by simpa only [mul_comm] using hcap))
  by_contra! hn
  have hlt := hle.lt_of_ne hn
  have hmass : Q.probEvent {x | t ≤ X x} < 1 := hlt.trans_le (min_le_left _ _)
  have hslack : τ.val * Q.probEvent {x | t ≤ X x} < P.probEvent {x | t ≤ X x} :=
    by simpa only [mul_comm] using
      (lt_div_iff₀ τ.property.1).mp (hlt.trans_le (min_le_right _ _))
  obtain ⟨j,hjt,hj⟩ : ∃ j, X j < t ∧ 0 < Q.pmf j := by
    by_contra! hnone
    have he : Q.probEvent {x | t ≤ X x} = 1 := by
      rw [FinDist.probEvent_eq_sum_ite,← Q.sum_one]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases ht : t ≤ X x
      · simp [ht]
      · have hzero : Q.pmf x = 0 := le_antisymm (hnone x (lt_of_not_ge ht)) (Q.nonneg x)
        simpa [ht] using hzero.symm
    exact hmass.ne he
  obtain ⟨i,hti,hi⟩ : ∃ i, t ≤ X i ∧ τ.val * Q.pmf i < P.pmf i := by
    by_contra! hnone
    have he : τ.val * Q.probEvent {x | t ≤ X x} = P.probEvent {x | t ≤ X x} := by
      rw [FinDist.probEvent_eq_sum_ite,FinDist.probEvent_eq_sum_ite,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases ht : t ≤ X x
      · simpa [ht] using le_antisymm (hQ x) (hnone x ht)
      · simp [ht]
    exact hslack.ne he
  exact tail_no_profitable_transfer P τ X hQ hmax (hjt.trans_le hti) hi hj

/-- The existing risk-envelope CVaR equals the distorted finite level integral. -/
theorem cvar_eq_distortionRisk (X : Ω → ℝ) (hX : ∀ x, X x ∈ Set.Icc (0 : ℝ) 1) :
    cvar P τ X = P.distortionRisk (fun s ↦ min 1 (s / τ.val)) X := by
  obtain ⟨Q,hQ,he,hmax⟩ := cvar_attained P τ X
  rw [he,← FinDist.distortionRisk_id Q X hX]
  exact FinDist.distortionRisk_congr_levels Q P id _ X
    (fun t ↦ maximizing_tail_event P τ X hQ hmax t)

/-- The maximal difference in capped-law CVaR across all unit-bounded losses is
the largest distorted event gap, attained by an indicator. -/
theorem exists_sharp_cvar_gap (Q : FinDist Ω) :
    ∃ A : Finset Ω,
      (∀ B : Finset Ω, FinDist.distortionEventGap P Q (fun s ↦ min 1 (s/τ.val)) B ≤
        FinDist.distortionEventGap P Q (fun s ↦ min 1 (s/τ.val)) A) ∧
      (∀ X : Ω → ℝ, (∀ x, X x ∈ Set.Icc (0 : ℝ) 1) →
        |cvar P τ X - cvar Q τ X| ≤
          FinDist.distortionEventGap P Q (fun s ↦ min 1 (s/τ.val)) A) ∧
      (∀ x, FinDist.unitLoss A x ∈ Set.Icc (0 : ℝ) 1) ∧
      |cvar P τ (FinDist.unitLoss A) - cvar Q τ (FinDist.unitLoss A)| =
        FinDist.distortionEventGap P Q (fun s ↦ min 1 (s/τ.val)) A := by
  obtain ⟨A,hA,hbound,hunit,he⟩ := FinDist.distortionRisk_gap_attained P Q
    (fun s ↦ min 1 (s/τ.val))
  refine ⟨A,hA,?_,hunit,?_⟩
  · intro X hX
    rw [cvar_eq_distortionRisk P τ X hX,cvar_eq_distortionRisk Q τ X hX]
    exact hbound X
  · rw [cvar_eq_distortionRisk P τ _ hunit,cvar_eq_distortionRisk Q τ _ hunit]
    exact he

namespace DistortionExamples

def bernoulli (p : unitInterval) : FinDist Bool :=
  FinDist.mixture p (FinDist.pure true) (FinDist.pure false)

private theorem bernoulli_true (p : unitInterval) : (bernoulli p).pmf true = p.val := by
  rw [bernoulli,FinDist.mixture_pmf,FinDist.pure_pmf,FinDist.pure_pmf]
  simp

private theorem bernoulli_false (p : unitInterval) : (bernoulli p).pmf false = 1-p.val := by
  rw [bernoulli,FinDist.mixture_pmf,FinDist.pure_pmf,FinDist.pure_pmf]
  simp

def quarterTail : Set.Ioc (0 : ℝ) 1 := ⟨1/4,by norm_num,by norm_num⟩
def p0 : FinDist Bool := bernoulli ⟨0,by norm_num,by norm_num⟩
def p25 : FinDist Bool := bernoulli ⟨1/4,by norm_num,by norm_num⟩
def p50 : FinDist Bool := bernoulli ⟨1/2,by norm_num,by norm_num⟩
def p75 : FinDist Bool := bernoulli ⟨3/4,by norm_num,by norm_num⟩

private theorem binary_event (p : unitInterval) (A : Finset Bool)
    [DecidablePred (· ∈ (A : Set Bool))] :
    (bernoulli p).probEvent (A : Set Bool) =
      (if true ∈ (A : Set Bool) then p.val else 0) +
        (if false ∈ (A : Set Bool) then 1-p.val else 0) := by
  have hu : (Finset.univ : Finset Bool) = {true,false} := by decide
  rw [FinDist.probEvent_eq_sum_ite, hu,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  change (if true ∈ (A : Set Bool) then (bernoulli p).pmf true else 0) +
    (if false ∈ (A : Set Bool) then (bernoulli p).pmf false else 0) = _
  rw [bernoulli_true,bernoulli_false]

/-- Both pairs have the same half-L1 probability discrepancy, exactly one half.
This is the convention of FinDist.tv (#804/#1376), without importing those drafts
into the older stacked TailELCC branch. -/
theorem same_half_l1 :
    (∑ x, |p75.pmf x - p25.pmf x|)/2 = 1/2 ∧
      (∑ x, |p0.pmf x - p50.pmf x|)/2 = 1/2 := by
  have hu : (Finset.univ : Finset Bool) = {true,false} := by decide
  simp only [hu,Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton,p75,p25,p50,p0,bernoulli_true,bernoulli_false]
  norm_num

/-- At tail mass one quarter, the first pair agrees on the CVaR of every
unit-bounded loss, despite nonzero total variation. -/
theorem quarter_tail_indistinguishable (X : Bool → ℝ) (hX : ∀ x, X x ∈ Set.Icc (0 : ℝ) 1) :
    cvar p75 quarterTail X = cvar p25 quarterTail X := by
  have hgap (A : Finset Bool) :
      FinDist.distortionEventGap p75 p25 (fun s ↦ min 1 (s/quarterTail.val)) A ≤ 0 := by
    classical
    by_cases ht : true ∈ (A : Set Bool) <;> by_cases hf : false ∈ (A : Set Bool) <;>
      norm_num [FinDist.distortionEventGap,p75,p25,binary_event,quarterTail,ht,hf]
  rw [cvar_eq_distortionRisk _ _ X hX,cvar_eq_distortionRisk _ _ X hX]
  have h := FinDist.distortionRisk_gap_le p75 p25 _ X hgap
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

private theorem binary_true_event (p : unitInterval)
    [DecidablePred (· ∈ ({true} : Set Bool))] :
    (bernoulli p).probEvent ({true} : Set Bool) = p.val := by
  have hu : (Finset.univ : Finset Bool) = {true,false} := by decide
  have ht : true ∈ ({true} : Set Bool) := by simp
  have hf : false ∉ ({true} : Set Bool) := by simp
  rw [FinDist.probEvent_eq_sum_ite, hu,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  simp only [ht,hf,if_true,if_false,add_zero]
  exact bernoulli_true p

/-- At the same tail mass, the second pair has a unit CVaR difference,
attained by the indicator of the true outcome. -/
theorem quarter_tail_unit_gap :
    |cvar p0 quarterTail (FinDist.unitLoss {true}) -
      cvar p50 quarterTail (FinDist.unitLoss {true})| = 1 := by
  have hX (x : Bool) : FinDist.unitLoss ({true} : Finset Bool) x ∈ Set.Icc (0 : ℝ) 1 := by
    cases x <;> simp [FinDist.unitLoss]
  rw [cvar_eq_distortionRisk _ _ _ hX,cvar_eq_distortionRisk _ _ _ hX,
    FinDist.distortionRisk_unitLoss,FinDist.distortionRisk_unitLoss]
  norm_num [p0,p50,binary_true_event,quarterTail]

end DistortionExamples
end MathEconLibExamples.FirmCapacity
