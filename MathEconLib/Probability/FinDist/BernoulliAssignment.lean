/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Map

/-!
# Bernoulli assignment in a finite population

Draw a population type and then a binary arm with its type-dependent
propensity. The resulting joint law is a finite mixture of mapped binary
mixtures. Its expectation takes values in any real module; no order,
overlap, or causal assumptions are imposed.

This extracts the shared assignment construction in #2099 and #2100,
as scoped by Bo Cowgill in design issue #2110. The causal applications
remain separate. In particular deterministic assignments are allowed,
but identification by conditioning or inverse weighting may require
additional positivity assumptions.

## Main definitions

* `FinDist.bernoulliAssignment`: population law followed by binary assignment.

## Main statements

* `FinDist.expect_bernoulliAssignment`: iterated expectation for the joint law.

## Tags

probability, finite distribution, binary assignment, expectation
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {I : Type*} [Fintype I]

/-- Draw a population type from `d`, then assign its true arm with propensity `e i`. -/
noncomputable def bernoulliAssignment (d : FinDist I) (e : I → unitInterval) :
    FinDist (I × Bool) := by
  classical
  exact FinDist.finMixture d fun i ↦
    (FinDist.mixture (e i) (FinDist.pure true) (FinDist.pure false)).map (fun b ↦ (i, b))

/-- Expectation first averages the two arm responses, then averages over the population. -/
lemma expect_bernoulliAssignment {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (d : FinDist I) (e : I → unitInterval) (f : I × Bool → V) :
    (d.bernoulliAssignment e).expect f =
      d.expect (fun i ↦ (e i : ℝ) • f (i, true) + (1 - (e i : ℝ)) • f (i, false)) := by
  classical
  simp only [bernoulliAssignment, expect_finMixture, expect_map, expect_mixture, expect_pure,
    Function.comp_apply]

end MathEconLib.Probability.FinDist
