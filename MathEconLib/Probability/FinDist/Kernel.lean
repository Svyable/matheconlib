/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Finite transitions as measurable Markov kernels

A family of finite probability rows on a finite source with measurable singletons defines
a Mathlib Markov kernel. Applying the kernel to an initial finite law agrees with finite
mixture, and composing such kernels agrees with composing the finite rows.

The destination measurable space need not have measurable singletons. The source of each
kernel must have them so that every row family is measurable. No stationarity, full support,
or convergence assumptions enter these agreements.

## Main statements

* `FinDist.toKernel`, `FinDist.toKernel_apply`: conversion and its row formula.
* `FinDist.toMeasure_finMixture`: mixture agrees with kernel application.
* `FinDist.toKernel_finMixture`: finite row composition agrees with kernel composition.

## Tags

finite probability, Markov kernels, composition
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]

/-- The Mathlib kernel whose row at each source point is the measure of the corresponding
finite distribution. -/
def toKernel (P : α → FinDist β) : Kernel α β :=
  Kernel.ofFunOfCountable (fun a ↦ (P a).toMeasure)

/-- The row of the converted kernel is the induced probability measure. -/
theorem toKernel_apply (P : α → FinDist β) (a : α) :
    toKernel P a = (P a).toMeasure := rfl

instance (P : α → FinDist β) : IsMarkovKernel (toKernel P) :=
  ⟨fun a => by rw [toKernel_apply]; infer_instance⟩

/-- Applying the converted kernel to the initial law gives precisely the induced measure
of the finite mixture. -/
theorem toMeasure_finMixture (d : FinDist α) (P : α → FinDist β) :
    (finMixture d P).toMeasure = toKernel P ∘ₘ d.toMeasure := by
  ext s hs
  change (finMixture d P).toPMF.toMeasure s = (toKernel P ∘ₘ d.toMeasure) s
  rw [toPMF_finMixture, PMF.toMeasure_bind_apply _ _ s hs,
    Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs]
  apply tsum_congr
  intro a
  change d.toPMF a * (P a).toMeasure s =
    (d.toPMF.toMeasure {a} • (P a).toMeasure) s
  rw [Measure.smul_apply, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
  <;> rfl

/-- Composing two finite row families and converting gives the composition of their
Mathlib kernels. The order of the two kernels is the order of Mathlib composition. -/
theorem toKernel_finMixture {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass β] (P : α → FinDist β) (Q : β → FinDist γ) :
    toKernel (fun a ↦ finMixture (P a) Q) = toKernel Q ∘ₖ toKernel P := by
  ext a s hs
  rw [toKernel_apply, toMeasure_finMixture, Kernel.comp_apply, toKernel_apply] <;> rfl

end MathEconLib.Probability.FinDist
