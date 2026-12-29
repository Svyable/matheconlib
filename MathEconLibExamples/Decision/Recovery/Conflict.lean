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

namespace SharedGate
open Finset
variable {I J : Type}

/-- A table on which no common cut realizes the requested labels. -/
def blocked (x : I → J → ℝ) (p : I → Prop) (S : Finset I) : Prop :=
  ¬ ∃ t, ∀ i ∈ S, gate x t i ↔ p i

/-- Every infeasible subtable contains an infeasible subtable of at most d+1 rows. -/
theorem smallBlock [Finite I] [Nonempty I] [Fintype J]
    (x : I → J → ℝ) (p : I → Prop) (S : Finset I) (h : blocked x p S) :
    ∃ T ⊆ S, T.card ≤ Fintype.card J + 1 ∧ blocked x p T := by
  classical
  have bad : ¬ Hits x p (fun i => i ∉ S) := by
    intro hits
    obtain ⟨t,ht⟩ := (repair x p _).mp hits
    exact h ⟨t,fun i hi => ht i (not_not.mpr hi)⟩
  unfold Hits at bad
  push Not at bad
  obtain ⟨i,hi,w,hw,si,sw⟩ := bad
  refine ⟨insert i (univ.image w), ?_, ?_, ?_⟩
  · intro k hk
    obtain rfl | hk := mem_insert.mp hk
    · exact si
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact sw j
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans_eq (card_univ : (univ : Finset J).card = _)) 1)
  · rintro ⟨t,ht⟩
    apply hi
    apply (ht i (mem_insert_self _ _)).mp
    intro j
    have hj := (ht (w j) (mem_insert_of_mem (mem_image_of_mem w (mem_univ j)))).mpr (hw j).1
    exact le_trans (hj j) (hw j).2

/-- One all-zero negative and one positive with a private zero per coordinate. -/
def privateZero [DecidableEq J] (i : Option J) (j : J) : ℝ :=
  if i = none ∨ i = some j then 0 else 1

/-- Sharp even for zero coordinates. Every proper subtable has an explicit cut. -/
theorem sharpBlock [Fintype J] [DecidableEq J] :
    (univ : Finset (Option J)).card = Fintype.card J + 1 ∧
    ∀ S : Finset (Option J), blocked privateZero (fun i => i ≠ none) S ↔ S = univ := by
  refine ⟨by simp, fun S => ⟨?_, ?_⟩⟩
  · intro h
    apply eq_univ_of_forall
    intro i
    by_contra hi
    cases i with
    | none =>
      apply h
      refine ⟨fun _ => 0, fun k hk => ⟨fun _ e => hi (e ▸ hk), fun _ j => ?_⟩⟩
      unfold privateZero
      split <;> simp
    | some j =>
      apply h
      refine ⟨fun l => if l = j then 1 else 0, fun k hk => ⟨?_, ?_⟩⟩
      · rintro hg rfl
        have hh := hg j
        simp [privateZero] at hh
        exact (not_le.mpr zero_lt_one) hh
      · intro hn l
        by_cases e : l = j
        · subst l
          have ne : k ≠ some j := fun he => hi (he ▸ hk)
          simp [privateZero, hn, ne]
        · simp only [ite_eq_right e]
          unfold privateZero
          split <;> simp
  · rintro rfl ⟨t,ht⟩
    have hn : gate privateZero t none := by
      intro j
      have hj := ((ht (some j) (mem_univ _)).mpr (by simp)) j
      simpa [privateZero] using hj
    exact (ht none (mem_univ _)).mp hn rfl

end SharedGate

namespace SharedGate
variable {I J A : Type} [Fintype I]

/-- The preferred orientation of a pair of actions, breaking ties toward false. -/
def prefers (u : I → A → ℝ) (d : Bool → A) (i : I) :=
  u i (d false) < u i (d true)

/-- Full pair value less the price of the deleted rows. -/
noncomputable def pairValue (μ : FinDist I) (u : I → A → ℝ) (d : Bool → A)
    (D : I → Prop) : ℝ :=
  μ.expect (fun i => max (u i (d true)) (u i (d false))) -
    charge μ (fun i => |u i (d true) - u i (d false)|) D

theorem pairAccounting (μ : FinDist I) (u : I → A → ℝ) (d : Bool → A) (q : I → Prop) :
    pairValue μ u d (errors (prefers u d) q) = welfare μ u q d := by
  classical
  unfold pairValue welfare charge
  rw [← μ.expect_sub]
  congr 1
  funext i
  by_cases h : u i (d false) < u i (d true)
  · by_cases hq : q i <;>
      simp [prefers, errors, h, hq, max_eq_left h.le, abs_of_pos (sub_pos.mpr h)]
  · have hn := le_of_not_gt h
    by_cases hq : q i <;>
      simp [prefers, errors, h, hq, max_eq_right hn, abs_of_nonpos (sub_nonpos.mpr hn), neg_sub]

variable [Nonempty I] [Finite J]

/-- A single grid cut and ordered action pair attain the maximum over all
pairs and all conflict covers. In particular take A to be Option B to allow
paid review on either signal, or on both. -/
theorem menuPrice [Finite A] [Nonempty A] (μ : FinDist I) (x : I → J → ℝ)
    (u : I → A → ℝ) :
    ∃ a d D, Hits x (prefers u d) D ∧
      pairValue μ u d D = welfare μ u (gate x (grid x a)) d ∧
      (∀ e S, Hits x (prefers u e) S →
        pairValue μ u e S ≤ welfare μ u (gate x (grid x a)) d) ∧
      ∀ t e, welfare μ u (gate x t) e ≤ welfare μ u (gate x (grid x a)) d := by
  obtain ⟨a,d,ha⟩ := screening μ x u
  refine ⟨a,d,errors (prefers u d) (gate x (grid x a)), ?_,pairAccounting μ u d _,?_,ha⟩
  · exact (repair x _ _).mpr ⟨grid x a, fun _ hi => not_not.mp hi⟩
  · intro e S hS
    obtain ⟨b,_,hb,_⟩ := exactPrice μ x (prefers u e)
      (fun i => |u i (e true) - u i (e false)|) (fun i => abs_nonneg _)
    refine le_trans ?_ (ha (grid x b) e)
    rw [← pairAccounting]
    exact sub_le_sub_left (hb S hS) _

omit [Nonempty I] in
/-- Paid review is optimal in a particular signal cell exactly when
no substantive action has positive unconditional incremental value there.
The other cell keeps its assigned decision. No conditioning on null events. -/
theorem reviewCell (μ : FinDist I) (u : I → Option A → ℝ) (q : I → Prop)
    (b : Bool) (other : Option A) [DecidablePred q] :
    (∀ a : A, welfare μ u q (fun z => if z = b then some a else other) ≤
      welfare μ u q (fun z => if z = b then none else other)) ↔
    ∀ a : A, μ.expect (fun i => if decide (q i) = b then
      u i (some a) - u i none else 0) ≤ 0 := by
  classical
  apply forall_congr'
  intro a
  rw [← sub_nonpos]
  unfold welfare
  rw [← μ.expect_sub]
  apply iff_of_eq
  apply congrArg (fun z : ℝ => z ≤ 0)
  congr 1
  funext i
  cases b <;> by_cases h : q i <;> simp [h]

end SharedGate
