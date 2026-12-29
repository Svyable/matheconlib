/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.Adaptation
public import MathEconLibExamples.Decision.Recovery.JointScreen

/-!
# Exact value of relearning a joint design

Every finite lottery over continuous thresholds has an explicit kind of
worst-case witness. One lower set and its best gate suffice to expose the
loss. To certify the common lower bound one can mix such lower sets.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.JointValue

open LayerRegret OrderedDesign Adaptation JointScreen

variable {P K L : Type} [Fintype P] [Nonempty P] [Fintype K] [Fintype L] [Preorder L]

open Classical in
/-- A single flat law witnesses at least the experiment value against any
given finite lottery, even when it is indexed outside the original menu. -/
theorem expose (C : P → L → ℝ) (r : FinDist (Test Unit L))
    (a : FinDist K) (d : K → L → ℝ) (hd : ∀ k, ∃ i, C i = d k) :
    ∃ z : Test Unit L, value C r ≤
      a.expect (fun k => (law z).expect (d k - C (pick C (law z)))) := by
  let f := fun k (z : Test Unit L) => (law z).expect (d k - C (pick C (law z)))
  have h (k : K) : value C r ≤ r.expect (f k) := by
    obtain ⟨i, hi⟩ := hd k
    have he : f k = gap C i := by
      funext z
      change (law z).expect (fun l => d k l - C (pick C (law z)) l) = _
      rw [← hi, FinDist.expect_sub]
      rfl
    rw [he, gap_eq, value]
    exact sub_le_sub (best_le _ _ _) le_rfl
  have hv := lower a _ _ h
  rw [swap a r f] at hv
  have ne : (univ : Finset (Test Unit L)).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have h1 := r.sum_one
    rw [he, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨z, _, hm⟩ := univ.exists_max_image (fun z => a.expect (fun k => f k z)) ne
  exact ⟨z, hv.trans (upper r _ _ fun y => hm y (mem_univ _))⟩

variable {F I J A : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
  [Fintype J] [Fintype A] [Nonempty A] [Nonempty L]

open Classical in
/-- The grid optimum meets the most valuable lower-set experiment exactly.
The lower statement covers every finite lottery over real thresholds. -/
theorem joint (x : F → I → J → ℝ) (k : F → (I → A) → L → ℝ) :
    let C := fun d : Strategy F J A => k d.1 (policy x d)
    let G := fun m : Menu F I J A => C (toReal x m)
    ∃ (q : FinDist (Menu F I J A)) (r : FinDist (Test Unit L)),
      (∀ t, value G t ≤ value G r) ∧
      (∀ d (p : FinDist L), Antitone p.pmf →
        q.expect (fun i => p.expect (G i - C d)) ≤ value G r) ∧
      (∀ (T : Type) [Fintype T] (a : FinDist T) (d : T → Strategy F J A),
        ∃ z : Test Unit L, value G r ≤
          a.expect (fun i => (law z).expect (C (d i) - G (pick G (law z))))) := by
  intro C G
  obtain ⟨q, r, hu, hm, _⟩ := Adaptation.identity G
  have rep (d : Strategy F J A) : ∃ m, G m = C d := by
    obtain ⟨m, hf, hp⟩ := JointScreen.replace x d
    exact ⟨m, by simp only [G, C, hf, hp]⟩
  refine ⟨q, r, hm, ?_, ?_⟩
  · intro d p hp
    obtain ⟨m, he⟩ := rep d
    rw [← he]
    exact hu m p hp
  · intro T _ a d
    exact expose G r a (fun i => C (d i)) (fun i => rep (d i))

end Recovery.JointValue
