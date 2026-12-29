/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.OrderedDesign
public import MathEconLibExamples.Decision.Recovery.SharedGate
public import MathEconLibExamples.Decision.FeaturePruning

/-!
# Joint design when information prices and decision stakes matter

Each draw fixes a feature bundle, a vector of real weak thresholds and a
binary-report decoder. Prices depend on the bundle. Thresholds have no
separate cost. Stakes and informed actions are allowed to depend on the layer.
-/

@[expose] public section

open MathEconLib.Probability SharedGate
namespace Recovery.JointScreen

open OrderedDesign MathEconLib.Examples.Decision.FeaturePruning

abbrev Menu (F I J A : Type) := F × (J → Option I) × (Bool → A)
abbrev Strategy (F J A : Type) := F × (J → ℝ) × (Bool → A)

/-- A single known prior cannot certify strictly positive regret. -/
theorem zero_at_known_prior {P L : Type} [Finite P] [Nonempty P] [Fintype L]
    (C : P → L → ℝ) (p : FinDist L) :
    ∃ i, ∀ j, p.expect (C i - C j) ≤ 0 := by
  let := Fintype.ofFinite P
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => p.expect (C j)) Finset.univ_nonempty
  refine ⟨i, fun j => ?_⟩
  change p.expect (fun l => C i l - C j l) ≤ 0
  rw [FinDist.expect_sub, sub_nonpos]
  exact hi j (Finset.mem_univ _)

variable {F I J A L : Type} [Fintype I] [Nonempty I]

noncomputable def toReal (x : F → I → J → ℝ) (m : Menu F I J A) : Strategy F J A :=
  (m.1, grid (x m.1) m.2.1, m.2.2)

open Classical in
noncomputable def policy (x : F → I → J → ℝ) (d : Strategy F J A) (i : I) : A :=
  d.2.2 (decide (gate (x d.1) d.2.1 i))

/-- The same replacement works simultaneously for every layer and every utility table. -/
theorem replace (x : F → I → J → ℝ) (d : Strategy F J A) :
    ∃ m : Menu F I J A, (toReal x m).1 = d.1 ∧ policy x (toReal x m) = policy x d := by
  obtain ⟨a, ha⟩ := exactGrid (x d.1) d.2.1
  refine ⟨(d.1, a, d.2.2), rfl, ?_⟩
  funext i
  classical
  exact congrArg (fun z : I → Prop => d.2.2 (decide (z i))) ha

variable [Fintype F] [Fintype J] [Fintype A] [Nonempty F] [Nonempty A]
variable [Fintype L] [Preorder L] [Nonempty L]

open Classical in
/-- Given a net cost by bundle and implemented actions, compete with the
best feasible real-threshold design for the realized layer prior. -/
theorem regret (x : F → I → J → ℝ) (k : F → (I → A) → L → ℝ) :
    let C := fun d : Strategy F J A => k d.1 (policy x d)
    ∃ (q : FinDist (Menu F I J A)) (r : FinDist (Test (Menu F I J A) L)) (v : ℝ),
      (∀ d (p : FinDist L), Antitone p.pmf →
        q.expect (fun i => p.expect (C (toReal x i) - C d)) ≤ v) ∧
      (∀ d, v ≤ r.expect (fun z => (law z).expect (C d - C (toReal x z.1)))) := by
  intro C
  obtain ⟨q, r, v, hu, hl⟩ := game (fun i j : Menu F I J A => C (toReal x i) - C (toReal x j))
  have rep (d : Strategy F J A) : ∃ m, C (toReal x m) = C d := by
    obtain ⟨m, hf, hp⟩ := replace x d
    exact ⟨m, by simp only [C, hf, hp]⟩
  refine ⟨q, r, v, ?_, ?_⟩
  · intro d p hp
    obtain ⟨m, hm⟩ := rep d
    rw [← hm]
    exact hu m p hp
  · intro d
    obtain ⟨m, hm⟩ := rep d
    rw [← hm]
    exact hl m

/-- A table is admissible when the informed action is optimal and no
alternative loses more than the stated row stake. -/
def Admissible (f : L → I → A) (w : L → I → ℝ) (u : L → I → A → ℝ) : Prop :=
  ∀ l i a, u l i a ≤ u l i (f l i) ∧ u l i (f l i) - u l i a ≤ w l i

noncomputable def netLoss (x : F → I → J → ℝ) (μ : FinDist I) (c : F → ℝ)
    (f : L → I → A) (u : L → I → A → ℝ) (d : Strategy F J A) (l : L) : ℝ :=
  c d.1 + μ.expect (fun i => u l i (f l i) - u l i (policy x d i))

open Classical in
noncomputable def severe (f : L → I → A) (w : L → I → ℝ) (l : L) :=
  penalty (w l) (f l)

omit [Nonempty I] [Fintype F] [Fintype J] [Fintype A] [Nonempty F] [Nonempty A]
  [Fintype L] [Preorder L] [Nonempty L] in
open Classical in
/-- A single table saturates the losses of all policies, even if their
mistakes occur on different rows. -/
theorem dominates (x : F → I → J → ℝ) (μ : FinDist I) (c : F → ℝ)
    (f : L → I → A) (w : L → I → ℝ) (u : L → I → A → ℝ) (hu : Admissible f w u)
    (d : Strategy F J A) (l : L) :
    netLoss x μ c f u d l ≤ netLoss x μ c f (severe f w) d l := by
  apply add_le_add le_rfl
  apply FinDist.expect_mono
  intro i
  by_cases he : f l i = policy x d i
  · rw [he, sub_self, sub_self]
  · simpa [severe, penalty, he] using (hu l i (policy x d i)).2

open Classical in
/-- The planner attains a universal cap over all tables and priors. Conversely,
one admissible table and one ordered prior force at least that much loss on
every finite lottery over arbitrary real thresholds and decoders. -/
theorem sharp (x : F → I → J → ℝ) (μ : FinDist I) (c : F → ℝ)
    (f : L → I → A) (w : L → I → ℝ) (hw : ∀ l i, 0 ≤ w l i) :
    let N := netLoss x μ c f
    ∃ (q : FinDist (Menu F I J A)) (r : FinDist (Test Unit L)) (v : ℝ),
      Admissible f w (severe f w) ∧ Antitone (blend r).pmf ∧
      (∀ u, Admissible f w u → ∀ p : FinDist L, Antitone p.pmf →
        q.expect (fun m => p.expect (N u (toReal x m))) ≤ v) ∧
      (∀ (K : Type) [Fintype K] (a : FinDist K) (d : K → Strategy F J A),
        v ≤ a.expect (fun i => (blend r).expect (N (severe f w) (d i)))) ∧
      q.expect (fun m => (blend r).expect (N (severe f w) (toReal x m))) = v := by
  intro N
  obtain ⟨q, r, v, hr, hu, hl, he⟩ :=
    fixed (fun m => N (severe f w) (toReal x m))
  refine ⟨q, r, v, ?_, hr, ?_, ?_, he⟩
  · intro l i a
    have ha := penalty_exact μ (w l) (f l) (hw l)
    exact ⟨ha.1 i a, ha.2.1 i a⟩
  · intro u h p hp
    exact le_trans (q.expect_mono _ _ fun m =>
      p.expect_mono _ _ (dominates x μ c f w u h (toReal x m))) (hu p hp)
  · intro K _ a d
    apply lower
    intro i
    obtain ⟨m, hm, hpol⟩ := replace x (d i)
    have heq : N (severe f w) (toReal x m) = N (severe f w) (d i) := by
      funext l
      simp only [N, netLoss, hm, hpol]
    rw [← heq]
    exact hl m

end Recovery.JointScreen
