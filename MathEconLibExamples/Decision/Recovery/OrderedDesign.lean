/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.LayerRegret
import Mathlib.Topology.Sion

/-!
# Ordered uncertainty and finite menus

A distribution over designs is chosen before the layer weights. Nature knows
the lottery, not its draw. The column also names a rival when the objective is
regret. The matrix adapter uses Sion on the two standard simplices, following
Arthur Freitas Ramos's MEL finite minimax proof without a dependent profile.
-/

@[expose] public section

open Finset MathEconLib.Probability
namespace Recovery.OrderedDesign

open LayerRegret

variable {P B L : Type} [Fintype P] [Fintype B] [Fintype L]

theorem swap (q : FinDist P) (p : FinDist B) (f : P → B → ℝ) :
    q.expect (fun i => p.expect (f i)) = p.expect (fun j => q.expect (fun i => f i j)) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lower (q : FinDist P) (f : P → ℝ) (v : ℝ) (h : ∀ i, v ≤ f i) :
    v ≤ q.expect f :=
  (q.expect_const v).symm.le.trans (q.expect_mono _ _ h)

theorem upper (q : FinDist P) (f : P → ℝ) (v : ℝ) (h : ∀ i, f i ≤ v) :
    q.expect f ≤ v :=
  (q.expect_mono _ _ h).trans (q.expect_const v).le

private noncomputable def bil (m : P → B → ℝ) (x : P → ℝ) (y : B → ℝ) :=
  ∑ i, x i * ∑ j, y j * m i j

private noncomputable def row (m : P → B → ℝ) (y : B → ℝ) : (P → ℝ) →ₗ[ℝ] ℝ where
  toFun x := bil m x y
  map_add' x z := by simp only [bil, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by simp only [bil, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_assoc, mul_sum]

private noncomputable def col (m : P → B → ℝ) (x : P → ℝ) : (B → ℝ) →ₗ[ℝ] ℝ where
  toFun y := bil m x y
  map_add' y z := by simp only [bil, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' c y := by
    simp only [bil, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def weights (D : Type) [Fintype D] : Set (D → ℝ) :=
  Set.range (fun q : FinDist D => q.pmf)

private theorem mixes (D : Type) [Fintype D] : Convex ℝ (weights D) := by
  rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ a b ha hb h
  have he : 1 - a = b := by linarith
  refine ⟨FinDist.mixture ⟨a, ha, by linarith⟩ q r, ?_⟩
  funext i
  simpa [he] using FinDist.mixture_pmf ⟨a, ha, by linarith⟩ q r i

private theorem compact (D : Type) [Fintype D] : IsCompact (weights D) :=
  isCompact_range continuous_subtype_val

/-- The finite game in the coordinates used by the lower-set test. -/
theorem matrix [Nonempty P] [Nonempty B] (m : P → B → ℝ) :
    ∃ (q : FinDist P) (r : FinDist B) (v : ℝ),
      (∀ j, q.expect (fun i => m i j) ≤ v) ∧ (∀ i, v ≤ r.expect (m i)) := by
  classical
  have c₁ (y : B → ℝ) : Continuous fun x => bil m x y := by unfold bil; fun_prop
  have c₂ (x : P → ℝ) : Continuous (bil m x) := by unfold bil; fun_prop
  obtain ⟨_, ⟨q, rfl⟩, _, ⟨r, rfl⟩, h⟩ := Sion.exists_isSaddlePointOn
    (f := bil m) (show (weights P).Nonempty from ⟨_, FinDist.uniform, rfl⟩) (mixes P)
    (compact P)
    (fun y _ => (c₁ y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => ((row m y).convexOn (mixes P)).quasiconvexOn)
    (mixes B) (show (weights B).Nonempty from ⟨_, FinDist.uniform, rfl⟩) (compact B)
    (fun x _ => (c₂ x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => ((col m x).concaveOn (mixes B)).quasiconcaveOn)
  have hs (a : FinDist P) (b : FinDist B) :
      q.expect (fun i => b.expect (m i)) ≤ a.expect (fun i => r.expect (m i)) :=
    h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine ⟨q, r, q.expect (fun i => r.expect (m i)), ?_, ?_⟩
  · intro j
    simpa only [FinDist.expect_pure] using hs q (FinDist.pure j)
  · intro i
    simpa only [FinDist.expect_pure] using hs (FinDist.pure i) r


variable [Preorder L]

/-- A nature action names a rival and a nonempty lower set. -/
abbrev Test (B L : Type) [Preorder L] := B × {s : Finset L // Initial s}

noncomputable def law (z : Test B L) : FinDist L :=
  flat z.2.val z.2.property

open Classical in
noncomputable def blend (r : FinDist (Test B L)) : FinDist L :=
  FinDist.finMixture r law

open Classical in
theorem ordered (r : FinDist (Test B L)) : Antitone (blend r).pmf := by
  intro i j hij
  unfold blend
  rw [FinDist.finMixture_pmf, FinDist.finMixture_pmf]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (flat_ordered z.2.val z.2.property hij) (r.nonneg z)

variable [Nonempty P] [Nonempty L]

open Classical in
/-- An upper guarantee against all priors and a matching lower guarantee
against every design. The rival and lower set may be correlated. -/
theorem game [Nonempty B] (g : P → B → L → ℝ) :
    ∃ (q : FinDist P) (r : FinDist (Test B L)) (v : ℝ),
      (∀ b (p : FinDist L), Antitone p.pmf →
        q.expect (fun i => p.expect (g i b)) ≤ v) ∧
      (∀ i, v ≤ r.expect (fun z => (law z).expect (g i z.1))) := by
  have h : Initial (univ : Finset L) := ⟨univ_nonempty, fun _ _ _ _ => mem_univ _⟩
  let : Nonempty (Test B L) := ⟨(Classical.arbitrary B, ⟨univ, h⟩)⟩
  obtain ⟨q, r, v, hu, hl⟩ := matrix (fun i (z : Test B L) => (law z).expect (g i z.1))
  refine ⟨q, r, v, ?_, hl⟩
  intro b p hp
  rw [swap q p (fun i => g i b)]
  apply (robust_iff _ _).mpr _ p hp
  intro s hs
  rw [← flat_value s hs, ← swap q (flat s hs) (fun i => g i b)]
  exact hu (b, ⟨s, hs⟩)

open Classical in
/-- For a fixed benchmark a single antitone prior certifies every lower bound.
The lottery and this prior attain equality. -/
theorem fixed (f : P → L → ℝ) :
    ∃ (q : FinDist P) (r : FinDist (Test Unit L)) (v : ℝ),
      Antitone (blend r).pmf ∧
      (∀ p : FinDist L, Antitone p.pmf → q.expect (fun i => p.expect (f i)) ≤ v) ∧
      (∀ i, v ≤ (blend r).expect (f i)) ∧
      q.expect (fun i => (blend r).expect (f i)) = v := by
  obtain ⟨q, r, v, hu, hl⟩ := game (fun i (_ : Unit) => f i)
  have h (i : P) : v ≤ (blend r).expect (f i) := by
    rw [blend, FinDist.expect_finMixture]
    exact hl i
  exact ⟨q, r, v, ordered r, hu (), h,
    le_antisymm (hu () _ (ordered r)) (lower q _ v h)⟩

end Recovery.OrderedDesign
