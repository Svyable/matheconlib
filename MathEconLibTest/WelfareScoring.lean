/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

set_option linter.privateModule false

/-! Pins of the welfare–scoring bridge statements through the umbrella import. -/

open MathEconLib.Probability MathEconLib.WelfareScoring

namespace MathEconLibTest.WelfareScoring

variable {I X α : Type*} [Fintype I] [Fintype α]

example {feasible : Set X} {w : I → ℝ} {u : I → X → ℝ} {x : X}
    (hw : ∀ i, 0 < w i) (hx : x ∈ feasible)
    (hmax : ∀ y ∈ feasible, weightedWelfare w u y ≤ weightedWelfare w u x) :
    IsParetoOptimal feasible u x :=
  isParetoOptimal_of_weightedWelfare_max hw hx hmax

example {s : Finset X} (hs : s.Nonempty) {u : I → X → ℝ} :
    ∃ x ∈ s, IsParetoOptimal (s : Set X) u x :=
  exists_isParetoOptimal_of_finset hs

example (p q : FinDist α) :
    expectedBrier p q = (∑ a, (p.pmf a) ^ 2) - ∑ a, (p.pmf a - q.pmf a) ^ 2 :=
  expectedBrier_eq p q

example (p q : FinDist α) :
    expectedBrier p q = expectedBrier p p ↔ q = p :=
  expectedBrier_eq_self_iff p q

example {w : I → ℝ} {p : I → FinDist α} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (q : FinDist α) :
    ∑ i, w i * expectedBrier (p i) q ≤
      ∑ i, w i * expectedBrier (p i) (pooledBelief w p hw0 hw1) :=
  weighted_expectedBrier_le_pooled hw0 hw1 q

example {w : I → ℝ} {p : I → FinDist α} (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) :
    IsParetoOptimal Set.univ (fun i q ↦ expectedBrier (p i) q)
      (pooledBelief w p (fun i ↦ (hw i).le) hw1) :=
  pooledBelief_isParetoOptimal hw hw1

#print axioms isParetoOptimal_of_weightedWelfare_max
#print axioms expectedBrier_eq_self_iff
#print axioms pooledBelief_isParetoOptimal

end MathEconLibTest.WelfareScoring
