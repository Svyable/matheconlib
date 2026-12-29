/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.OrderedDesign

/-!
# Minimax regret as the value of learning the relevant lower set

The dual compares the cost of a single action at a mixture prior to the
expected cost after learning which flat prior applies. The prior marginal
alone loses the second term.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.Adaptation

open OrderedDesign LayerRegret

variable {P L : Type} [Fintype P] [Nonempty P] [Fintype L]

noncomputable def pick (C : P → L → ℝ) (p : FinDist L) : P :=
  Classical.choose (univ.exists_min_image (fun i => p.expect (C i)) univ_nonempty)

noncomputable def best (C : P → L → ℝ) (p : FinDist L) :=
  p.expect (C (pick C p))

theorem best_le (C : P → L → ℝ) (p : FinDist L) (i : P) : best C p ≤ p.expect (C i) :=
  (Classical.choose_spec (univ.exists_min_image (fun j => p.expect (C j))
    univ_nonempty)).2 i (mem_univ _)

variable [Preorder L]

open Classical in
noncomputable def value (C : P → L → ℝ) (r : FinDist (Test Unit L)) :=
  best C (blend r) - r.expect (fun z => best C (law z))

noncomputable def gap (C : P → L → ℝ) (i : P) (z : Test Unit L) :=
  (law z).expect (C i) - best C (law z)

open Classical in
theorem gap_eq (C : P → L → ℝ) (r : FinDist (Test Unit L)) (i : P) :
    r.expect (gap C i) = (blend r).expect (C i) - r.expect (fun z => best C (law z)) := by
  unfold gap blend
  rw [FinDist.expect_sub, FinDist.expect_finMixture]

open Classical in
/-- A valid welfare comparison for every possible lottery and experiment. -/
theorem weak (C : P → L → ℝ) (q : FinDist P) (r : FinDist (Test Unit L)) (v : ℝ)
    (h : ∀ z, q.expect (fun i => gap C i z) ≤ v) : value C r ≤ v := by
  have hl (i : P) : value C r ≤ r.expect (gap C i) := by
    rw [gap_eq, value]
    exact sub_le_sub (best_le _ _ _) le_rfl
  refine (lower q _ _ hl).trans ?_
  rw [swap q r (gap C)]
  exact upper _ _ _ h

open Classical in
/-- Both extrema are attained. Any lottery with any uniform regret cap
must pay at least the value of learning the optimal experiment's outcome. -/
theorem identity [Nonempty L] (C : P → L → ℝ) :
    ∃ (q : FinDist P) (r : FinDist (Test Unit L)),
      (∀ j (p : FinDist L), Antitone p.pmf →
        q.expect (fun i => p.expect (C i - C j)) ≤ value C r) ∧
      (∀ t, value C t ≤ value C r) ∧
      (∀ (a : FinDist P) (v : ℝ), (∀ j (p : FinDist L), Antitone p.pmf →
        a.expect (fun i => p.expect (C i - C j)) ≤ v) → value C r ≤ v) := by
  have h : Initial (univ : Finset L) := ⟨univ_nonempty, fun _ _ _ _ => mem_univ _⟩
  let : Nonempty (Test Unit L) := ⟨((), ⟨univ, h⟩)⟩
  obtain ⟨q, r, v, hu, hl⟩ := matrix (gap C)
  have hv : v ≤ value C r := by
    have hi := hl (pick C (blend r))
    rw [gap_eq] at hi
    exact hi
  refine ⟨q, r, ?_, fun t => (weak C q t v hu).trans hv, ?_⟩
  · intro j p hp
    rw [swap q p (fun i => C i - C j)]
    apply (robust_iff _ _).mpr _ p hp
    intro s hs
    let z : Test Unit L := ((), ⟨s, hs⟩)
    rw [← flat_value s hs, ← swap q (flat s hs) (fun i => C i - C j)]
    refine le_trans (q.expect_mono _ _ ?_) ((hu z).trans hv)
    intro i
    rw [show C i - C j = (fun l => C i l - C j l) from rfl, FinDist.expect_sub]
    exact sub_le_sub le_rfl (best_le C (law z) j)
  · intro a b hb
    apply weak C a r b
    intro z
    have hg := hb (pick C (law z)) (law z) (flat_ordered _ z.2.property)
    simpa only [Pi.sub_def, FinDist.expect_sub, gap, best] using hg

end Recovery.Adaptation
