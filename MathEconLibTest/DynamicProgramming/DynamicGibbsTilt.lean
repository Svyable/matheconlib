/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Dynamic exponential tilt through the public import

Compile-time pins for `MathEconLib.DynamicProgramming.DynamicGibbsTilt`, reached only through
the public root `MathEconLib`, and one premise-removal control: the exact trajectory gap fails
at `γ = 0`.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.DynamicProgramming

/-! ### Public-import pins -/

section Pins

variable {A : ℕ → Type} [∀ t, Fintype (A t)] (γ : ℝ) (p : ∀ t, PathHistory A t → FinDist (A t))
  (r : ∀ t, PathHistory A t → A t → ℝ) (g : ∀ t, PathHistory A t → ℝ)

example (n : ℕ) :
    FinDist.pathLaw (gibbsKernel γ p r g n) n =
      (FinDist.pathLaw p n).tilt fun x ↦ -γ * totalReward r g n x :=
  pathLaw_gibbsKernel γ p r g n

example (n : ℕ) :
    Real.exp (logPartition γ p r g n 0 PathHistory.nil) =
      (FinDist.pathLaw p n).expect fun x ↦ Real.exp (-γ * totalReward r g n x) :=
  exp_logPartition_root γ p r g n

example {n t : ℕ} (ht : t < n) (h : PathHistory A t) (a : A t) :
    (gibbsKernel γ p r g n t h).pmf a =
      (p t h).pmf a *
          Real.exp (-γ * r t h a + logPartition γ p r g (n - (t + 1)) (t + 1) (h.snoc a)) /
        Real.exp (logPartition γ p r g (n - t) t h) :=
  gibbsKernel_pmf_of_lt γ p r g ht h a

example (n t : ℕ) (h : PathHistory A t) :
    (gibbsKernel γ p r g n t h).support = (p t h).support :=
  support_gibbsKernel γ p r g n t h

example {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {Q : FinDist (PathHistory A n)}
    (hQ : Q.support ⊆ (FinDist.pathLaw p n).support) :
    Q.expect (totalReward r g n) + FinDist.klDivReal Q (FinDist.pathLaw p n) hQ / γ =
      entropicCE γ (FinDist.pathLaw p n) (totalReward r g n) +
        FinDist.klDivReal Q (FinDist.pathLaw (gibbsKernel γ p r g n) n)
          (hQ.trans_eq (support_pathLaw_gibbsKernel γ p r g n).symm) / γ :=
  expect_add_klDivReal_div_eq p r g hγ n hQ

example {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (q : ∀ t, PathHistory A t → FinDist (A t))
    (hq : (FinDist.pathLaw q n).support ⊆ (FinDist.pathLaw p n).support) :
    (FinDist.pathLaw q n).expect (totalReward r g n) +
        (∑ t ∈ Finset.range n,
          (FinDist.pathLaw q t).expect fun x ↦ (FinDist.klDiv (q t x) (p t x)).toReal) / γ =
      entropicCE γ (FinDist.pathLaw p n) (totalReward r g n) +
        (∑ t ∈ Finset.range n,
          (FinDist.pathLaw q t).expect fun x ↦
            (FinDist.klDiv (q t x) (gibbsKernel γ p r g n t x)).toReal) / γ :=
  trajectory_gap_stepwise p r g hγ n q hq

end Pins

section MarkovPins

variable {S : Type} [Fintype S] (γ : ℝ) (P : ℕ → S → FinDist S) (ρ : ℕ → S → S → ℝ) (G : S → ℝ)

example (s₀ : S) (n t : ℕ) (h : PathHistory (fun _ ↦ S) t) :
    gibbsKernel γ (markovKernel P s₀) (fun t h ↦ ρ t (lastState s₀ t h))
        (fun t h ↦ G (lastState s₀ t h)) n t h =
      markovGibbsKernel γ P ρ G n t (lastState s₀ t h) :=
  gibbsKernel_markov γ P ρ G s₀ n t h

example {n t : ℕ} (ht : t < n) (s j : S) :
    (markovGibbsKernel γ P ρ G n t s).pmf j =
      (P t s).pmf j * Real.exp (-γ * ρ t s j) *
          Real.exp (markovLogPartition γ P ρ G (n - (t + 1)) (t + 1) j) /
        Real.exp (markovLogPartition γ P ρ G (n - t) t s) :=
  markovGibbsKernel_pmf_of_lt γ P ρ G ht s j

end MarkovPins

/-! ### Premise-removal control -/

/-- **The trajectory gap needs `γ > 0`.** At `γ = 0`, horizon `0` and terminal reward `1`, the
left side is `1` while the right side is `0` (division by zero is zero in Lean). -/
example :
    ¬ ∀ (p : ∀ t, PathHistory (fun _ : ℕ ↦ Bool) t → FinDist Bool)
        (r : ∀ t, PathHistory (fun _ : ℕ ↦ Bool) t → Bool → ℝ)
        (g : ∀ t, PathHistory (fun _ : ℕ ↦ Bool) t → ℝ)
        (Q : FinDist (PathHistory (fun _ : ℕ ↦ Bool) 0))
        (hQ : Q.support ⊆ (FinDist.pathLaw p 0).support),
        Q.expect (totalReward r g 0) + FinDist.klDivReal Q (FinDist.pathLaw p 0) hQ / 0 =
          entropicCE 0 (FinDist.pathLaw p 0) (totalReward r g 0) +
            FinDist.klDivReal Q (FinDist.pathLaw (gibbsKernel 0 p r g 0) 0)
              (hQ.trans_eq (support_pathLaw_gibbsKernel 0 p r g 0).symm) / 0 := by
  intro h
  have key := h (fun _ _ ↦ FinDist.pure true) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)
    (FinDist.pathLaw (fun _ _ ↦ FinDist.pure true) 0) subset_rfl
  have hR : totalReward (A := fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1) 0 =
      fun _ ↦ 1 := by
    funext x
    simp [totalReward]
  simp only [div_zero, add_zero, entropicCE, hR, FinDist.expect_const] at key
  norm_num at key
