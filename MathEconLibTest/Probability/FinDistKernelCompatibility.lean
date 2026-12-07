/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Finite rows as measurable kernels: public API checks

The target space has no measurable-singleton requirement. Composition uses the
measurable-singleton property of the intermediate space, but not the destination.
-/

open MathEconLib.Probability MeasureTheory ProbabilityTheory

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

namespace MathEconLibTest.FinDistKernelCompatibility

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass α]

example (P : α → FinDist β) (a : α) :
    FinDist.toKernel P a = (P a).toMeasure :=
  FinDist.toKernel_apply P a

example (P : α → FinDist β) : IsMarkovKernel (FinDist.toKernel P) :=
  inferInstance

example (d : FinDist α) (P : α → FinDist β) :
    (FinDist.finMixture d P).toMeasure = FinDist.toKernel P ∘ₘ d.toMeasure :=
  FinDist.toMeasure_finMixture d P

example [MeasurableSingletonClass β] (P : α → FinDist β) (Q : β → FinDist γ) :
    FinDist.toKernel (fun a ↦ FinDist.finMixture (P a) Q) =
      FinDist.toKernel Q ∘ₖ FinDist.toKernel P :=
  FinDist.toKernel_finMixture P Q

-- A heterogeneous two-step law agrees with both successive measurable kernel applications.
example [MeasurableSingletonClass β] (d : FinDist α) (P : α → FinDist β)
    (Q : β → FinDist γ) :
    (FinDist.finMixture (FinDist.finMixture d P) Q).toMeasure =
      (FinDist.toKernel Q ∘ₖ FinDist.toKernel P) ∘ₘ d.toMeasure := by
  rw [FinDist.toMeasure_finMixture, FinDist.toMeasure_finMixture, Measure.comp_assoc]

end MathEconLibTest.FinDistKernelCompatibility
