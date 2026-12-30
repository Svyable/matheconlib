/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The attainable risk interval under moment-only information

A finite family of exposures with prescribed means and standard deviations
can attain every weighted-sum standard deviation in the polygon interval.
Only the moments are prescribed; the full marginal distributions are free.
The four-state realization uses two symmetric signs, not an arbitrary
joint-mixability claim. Signed weights and zero weights are permitted.

Classical context: Demaine and O'Rourke, *Geometric Folding Algorithms*,
§5.1.1, DOI 10.1017/CBO9780511735172.007 (planar chain reachability);
Wang and Wang, *Joint Mixability* (2016), Theorem 2.1, Corollary 2.2
and Theorem 3.7, https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf.
The moment-only result here does not prescribe elliptical or other marginal
laws. Its analytic inequalities are classical; no priority claim.
-/

@[expose] public noncomputable section

open BigOperators Finset Set
open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

namespace MathEconLibExamples.PolygonMoments

/-- Two prescribed complex lengths sum to an arbitrary target satisfying
the three triangle inequalities. -/
theorem complex_split (z : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ‖z‖ ≤ a + b) (h₂ : a - b ≤ ‖z‖) (h₃ : b - a ≤ ‖z‖) :
    ∃ u v : ℂ, ‖u‖ = a ∧ ‖v‖ = b ∧ u + v = z := by
  by_cases hz : z = 0
  · subst z
    have hab : a = b := by simp at h₂ h₃; linarith
    refine ⟨(a : ℂ), -(a : ℂ), Complex.norm_of_nonneg ha, ?_, by simp⟩
    rw [norm_neg, Complex.norm_of_nonneg ha, hab]
  · let t := ‖z‖
    have ht : 0 < t := norm_pos_iff.mpr hz
    change t ≤ a+b at h₁
    change a-b ≤ t at h₂
    change b-a ≤ t at h₃
    let c := (t^2 + a^2 - b^2) / (2*t)
    have hc₁ : -a ≤ c := by
      unfold c
      apply (le_div_iff₀ (by positivity : 0 < 2*t)).2
      have h := mul_nonneg (show 0 ≤ t + a - b by linarith only [h₃])
        (show 0 ≤ t + a + b by positivity)
      nlinarith only [h]
    have hc₂ : c ≤ a := by
      unfold c
      apply (div_le_iff₀ (by positivity : 0 < 2*t)).2
      have h := mul_nonneg (show 0 ≤ b - (t-a) by linarith only [h₁])
        (show 0 ≤ b + (t-a) by linarith only [h₂])
      nlinarith only [h]
    have hd₀ : 0 ≤ a^2 - c^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc₂) (show 0 ≤ a + c by linarith)]
    let d := Real.sqrt (a^2 - c^2)
    have hd : d^2 = a^2-c^2 := Real.sq_sqrt hd₀
    have hce : c * (2*t) = t^2+a^2-b^2 :=
      div_mul_cancel₀ _ (by positivity : 2*t ≠ 0)
    let u₀ : ℂ := ⟨c,d⟩
    let v₀ : ℂ := (t : ℂ) - u₀
    have hu₀ : ‖u₀‖ = a := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change Real.sqrt (c^2+d^2) = a
      rw [show c^2+d^2 = a^2 by linarith only [hd], Real.sqrt_sq ha]
    have hv₀ : ‖v₀‖ = b := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change Real.sqrt ((t-c)^2+(0-d)^2) = b
      rw [show (t-c)^2+(0-d)^2 = b^2 by nlinarith only [hd,hce], Real.sqrt_sq hb]
    let k := z / (t : ℂ)
    have hk : ‖k‖ = 1 := by
      unfold k
      rw [norm_div, Complex.norm_of_nonneg ht.le]
      change t / t = 1
      exact div_self ht.ne'
    refine ⟨k*u₀,k*v₀,?_,?_,?_⟩
    · rw [norm_mul,hk,hu₀,one_mul]
    · rw [norm_mul,hk,hv₀,one_mul]
    · rw [← mul_add, show u₀ + v₀ = (t : ℂ) by unfold v₀; ring]
      unfold k
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')

/-- A prescribed target vector is reachable by an open planar chain whenever
all triangle lower constraints and the sum upper bound hold. No self-avoidance
or ordering restriction is imposed. -/
theorem complex_polygon_exists {ι : Type*} (s : Finset ι) (ℓ : ι → ℝ)
    (hn : ∀ i, 0 ≤ ℓ i) (z : ℂ) (hu : ‖z‖ ≤ ∑ i ∈ s, ℓ i)
    (hl : ∀ i ∈ s, 2*ℓ i - (∑ j ∈ s, ℓ j) ≤ ‖z‖) :
    ∃ v : ι → ℂ, (∀ i ∈ s, ‖v i‖ = ℓ i) ∧ (∑ i ∈ s, v i) = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.sum_empty] at hu
    have hz := norm_eq_zero.mp (le_antisymm hu (norm_nonneg z))
    exact ⟨fun _ ↦ 0, by simp, by simp [hz]⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha] at hu hl
    let S := ∑ i ∈ s, ℓ i
    change ‖z‖ ≤ ℓ a + S at hu
    change ∀ i ∈ insert a s, 2*ℓ i - (ℓ a+S) ≤ ‖z‖ at hl
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hn i
    let r := min S (‖z‖ + ℓ a)
    have hr : 0 ≤ r := le_min hS (add_nonneg (norm_nonneg z) (hn a))
    have hA : 2*ℓ a - (ℓ a+S) ≤ ‖z‖ := hl a (mem_insert_self a s)
    have hT : ‖z‖ - ℓ a ≤ r := le_min (by linarith only [hu])
      (by linarith only [hn a])
    have hA' : ℓ a - ‖z‖ ≤ r := le_min (by linarith only [hA])
      (by linarith only [norm_nonneg z])
    have hR : r - ℓ a ≤ ‖z‖ := by
      have h := min_le_right S (‖z‖+ℓ a)
      change r ≤ ‖z‖ + ℓ a at h
      linarith only [h]
    obtain ⟨u,v,hu',hv',hs⟩ := complex_split z (ℓ a) r (hn a) hr
      (by linarith only [hT]) (by linarith only [hA']) hR
    have hvupper : ‖v‖ ≤ S := by rw [hv']; exact min_le_left _ _
    have hvlower (i : ι) (hi : i ∈ s) : 2*ℓ i-S ≤ ‖v‖ := by
      rw [hv']
      apply le_min
      · have h := Finset.single_le_sum (fun j _ ↦ hn j) hi
        change ℓ i ≤ S at h
        linarith only [h]
      · have h := hl i (mem_insert_of_mem hi)
        linarith only [h]
    obtain ⟨f,hf,hfs⟩ := ih v hvupper hvlower
    refine ⟨Function.update f a u,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [Function.update_self,hu']
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [Function.update_of_ne hne,hf _ hi]
    · rw [Finset.sum_insert ha, Function.update_self]
      have he : (∑ i ∈ s, Function.update f a u i) = ∑ i ∈ s, f i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          exact Function.update_of_ne hne _ _
      rw [he,hfs,hs]

/-- The reverse triangle inequality against any individual constituent. -/
theorem norm_sum_lower {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) {i : ι} (hi : i ∈ s) :
    2*‖v i‖ - (∑ j ∈ s, ‖v j‖) ≤ ‖∑ j ∈ s, v j‖ := by
  classical
  have he : v i = (∑ j ∈ s, v j) - ∑ j ∈ s.erase i, v j := by
    rw [← Finset.add_sum_erase s v hi, add_sub_cancel_right]
  have h := norm_sub_le (∑ j ∈ s, v j) (∑ j ∈ s.erase i, v j)
  rw [← he] at h
  have hs := norm_sum_le (s.erase i) v
  have hpart := Finset.add_sum_erase s (fun j ↦ ‖v j‖) hi
  linarith only [h,hs,hpart]

end MathEconLibExamples.PolygonMoments
