/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public finite divergence loss signatures

The shared KL and joint-law interface exposes both data processing and its exact finite equality
condition, without a new carrier.
-/

set_option linter.privateModule false

open MathEconLib.Probability
open scoped ENNReal

variable {α β : Type*} [Fintype α] [Fintype β]

example (p q : FinDist α) (K : α → FinDist β) :
    FinDist.klDiv p q =
      FinDist.klDiv (FinDist.finMixture p K) (FinDist.finMixture q K) +
        ∑ b, ENNReal.ofReal ((FinDist.finMixture p K).pmf b) *
          FinDist.klDiv (FinDist.garblingPosterior p K b)
            (FinDist.garblingPosterior q K b) :=
  FinDist.klDiv_garbling_decomposition p q K

example (p q : FinDist α) (K : α → FinDist β) (h : p.support ⊆ q.support) :
    FinDist.klDiv (FinDist.finMixture p K) (FinDist.finMixture q K) = FinDist.klDiv p q ↔
      ∀ b ∈ (FinDist.finMixture p K).support,
        FinDist.garblingPosterior p K b = FinDist.garblingPosterior q K b :=
  FinDist.klDiv_finMixture_eq_iff p q K h
