/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.SharedGate

/-!
# Minimum loss from shared threshold conflicts

A finite welfare specialization motivated by Zhuravlev and Mukhamedgaliev (1976).
-/

@[expose] public section

open MathEconLib.Probability
namespace SharedGate
variable {I J : Type}

/-- A forbidden set consists of a desired negative and one desired
positive below it per coordinate. Repeated witnesses are allowed. -/
def Hits (x : I → J → ℝ) (p D : I → Prop) : Prop :=
  ∀ i, ¬ p i → ∀ w : J → I, (∀ j, p (w j) ∧ x (w j) j ≤ x i j) →
    D i ∨ ∃ j, D (w j)

variable [Nonempty I]

theorem repair [Finite I] (x : I → J → ℝ) (p D : I → Prop) :
    Hits x p D ↔ ∃ t, ∀ i, ¬ D i → (gate x t i ↔ p i) := by
  classical
  constructor
  · intro h
    let q := fun i => ∀ j, ∃ k, p k ∧ ¬ D k ∧ x k j ≤ x i j
    have hq : ∃ t, gate x t = q := by
      apply (attainable x q).mpr
      intro i hi
      unfold q at hi
      push Not at hi
      obtain ⟨j,hj⟩ := hi
      refine ⟨j, fun k hk => ?_⟩
      obtain ⟨r,hr,hd,hle⟩ := hk j
      exact lt_of_lt_of_le (hj r hr hd) hle
    obtain ⟨t,ht⟩ := hq
    refine ⟨t, fun i hi => ?_⟩
    rw [ht]
    refine ⟨fun hqi => ?_, fun hp j => ⟨i,hp,hi,le_rfl⟩⟩
    by_contra hn
    choose w hw using hqi
    obtain ⟨j,hj⟩ := (h i hn w fun j => ⟨(hw j).1,(hw j).2.2⟩).resolve_left hi
    exact (hw j).2.1 hj
  · rintro ⟨t,ht⟩ i hn w hw
    by_contra! hh
    exact hn ((ht i hh.1).mp fun j =>
      le_trans (((ht (w j) (hh.2 j)).mpr (hw j).1) j) (hw j).2)

variable [Fintype I]

noncomputable def charge (μ : FinDist I) (c : I → ℝ) (D : I → Prop) : ℝ := by
  classical
  exact μ.expect (fun i => if D i then c i else 0)

def errors (p q : I → Prop) (i : I) := ¬ (q i ↔ p i)

variable [Finite J]

/-- The optimum loss and minimum transversal price coincide and are attained
by the same error set. Zero masses and zero prices are allowed. -/
theorem exactPrice (μ : FinDist I) (x : I → J → ℝ) (p : I → Prop)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ a, let E := errors p (gate x (grid x a))
         Hits x p E ∧ (∀ D, Hits x p D → charge μ c E ≤ charge μ c D) ∧
          ∀ t, charge μ c E ≤ charge μ c (errors p (gate x t)) := by
  classical
  obtain ⟨a,_,ha⟩ := joint x (fun q (_ : Unit) => -charge μ c (errors p q))
  have opt (t : J → ℝ) := neg_le_neg_iff.mp (ha t ())
  refine ⟨a, (repair x p _).mpr ⟨grid x a, fun _ hi => not_not.mp hi⟩, ?_, opt⟩
  intro D hd
  obtain ⟨t,ht⟩ := (repair x p D).mp hd
  refine le_trans (opt t) (μ.expect_mono _ _ fun i => ?_)
  by_cases hi : D i
  · simp only [ite_eq_left hi]
    split <;> first | exact le_rfl | exact hc i
  · simp [errors, hi, ht i hi]

/-- Binary allocation. Give delivers gain g relative to withholding.
The benchmark gives iff gain is strictly positive. -/
noncomputable def relief (g : I → ℝ) (i : I) (b : Bool) := if b then g i else 0

omit [Nonempty I] in
theorem reliefGap (μ : FinDist I) (g : I → ℝ) (q : I → Prop) :
    μ.expect (fun i => max (g i) 0) - welfare μ (relief g) q id =
      charge μ (fun i => |g i|) (errors (fun i => 0 < g i) q) := by
  classical
  unfold welfare charge
  rw [← μ.expect_sub]
  congr 1
  funext i
  by_cases h : 0 < g i
  · by_cases hq : q i <;> simp [errors, relief, h, hq, max_eq_left h.le, abs_of_pos h]
  · have hn := le_of_not_gt h
    by_cases hq : q i <;> simp [errors, relief, h, hq, max_eq_right hn, abs_of_nonpos hn]

/-- The least price is both achievable and a lower bound for every relief policy
that uses the prescribed gate orientation. -/
theorem reliefPrice (μ : FinDist I) (x : I → J → ℝ) (g : I → ℝ) :
    ∃ a D, Hits x (fun i => 0 < g i) D ∧
      (μ.expect (fun i => max (g i) 0) - welfare μ (relief g) (gate x (grid x a)) id =
        charge μ (fun i => |g i|) D) ∧
      (∀ S, Hits x (fun i => 0 < g i) S →
        charge μ (fun i => |g i|) D ≤ charge μ (fun i => |g i|) S) ∧
      ∀ t, welfare μ (relief g) (gate x t) id ≤ welfare μ (relief g) (gate x (grid x a)) id := by
  obtain ⟨a,hd,hm,ho⟩ := exactPrice μ x (fun i => 0 < g i) (fun i => |g i|) (fun i => abs_nonneg _)
  refine ⟨a,_,hd,reliefGap μ g _,hm,fun t => ?_⟩
  have h := ho t
  rw [← reliefGap, ← reliefGap] at h
  exact (sub_le_sub_iff_left _).mp h

end SharedGate
