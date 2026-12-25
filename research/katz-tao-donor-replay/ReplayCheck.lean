import Solution

/-!
Independent replay check for Hoogendijk's four-slope Katz–Tao package
(TomaszHoogendijk/palomar-proofs @ ed6bd12a940099963b3dc7a924ae1a6b58b6a321,
folder `katz-tao-four-slopes-palomar`, Apache-2.0).

This file is not part of the donor. It (1) restates the three headline statements verbatim
from `Challenge.lean` and closes them with the proved constants, (2) pins the definitions by `rfl`,
(3) records which theorems carry the difference-injectivity hypothesis, (4) prints axioms.
-/

open Finset Real

namespace ReplayCheck

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-! ### Definitions are the ones on Tao's list -/

example (E : Finset (G × G)) : KT.graphDiff E = E.image (fun p => p.1 - p.2) := rfl
example (E : Finset (G × G)) : KT.graphSum E = E.image (fun p => p.1 + p.2) := rfl
example (E : Finset (G × G)) : KT.graphSum2 E = E.image (fun p => p.1 + 2 • p.2) := rfl
example : KT.C_3c = sInf {c : ℝ | ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)), E ⊆ A ×ˢ B →
    ((KT.graphDiff E).card : ℝ) ≤ (max (A.card : ℝ) (max (B.card : ℝ)
      (max ((KT.graphSum E).card : ℝ) ((KT.graphSum2 E).card : ℝ)))) ^ c} := rfl

/-! ### Headline statements, verbatim from `Challenge.lean`: no injectivity hypothesis -/

example (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((KT.graphDiff E).card : ℝ) ^ 224 ≤ (A.card : ℝ) ^ 108 * (B.card : ℝ) ^ 116
      * ((KT.graphSum E).card : ℝ) ^ 109 * ((KT.graphSum2 E).card : ℝ) ^ 58 :=
  KT.weighted_bound A B E hE

example (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((KT.graphDiff E).card : ℝ) ≤ (max (A.card : ℝ) (max (B.card : ℝ)
      (max ((KT.graphSum E).card : ℝ) ((KT.graphSum2 E).card : ℝ)))) ^ ((391 : ℝ) / 224) :=
  KT.max_bound A B E hE

example : 1 ≤ KT.C_3c ∧ KT.C_3c ≤ 391 / 224 ∧ KT.C_3c < 7 / 4 := KT.C_3c_bounds

/-! ### Where the difference-injectivity hypothesis sits -/

#check @KT.entropy_391
#check @KT.card_bound_391
#check @KT.DiffInj

/-! ### Axioms -/

#print axioms KT.weighted_bound
#print axioms KT.max_bound
#print axioms KT.C_3c_bounds
#print axioms KT.entropy_391

end ReplayCheck
