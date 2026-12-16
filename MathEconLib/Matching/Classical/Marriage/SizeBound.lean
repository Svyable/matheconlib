/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.ToContracts
public import MathEconLib.Matching.Contracts.StableSizeBound
public import Mathlib.Basic.Finite.Prod

/-!
# Stable marriages are at least half as large as individually rational ones

The contracts size bound of `Contracts.StableSizeBound` specializes to the
marriage market through `toContractsMarket`, whose induced choice functions are
substitutable and satisfy the law of aggregate demand. A stable matching `μ` and
an individually rational matching `ν` satisfy

  `|ν| + |μ ∩ ν| ≤ 2 * |μ|`,

counting matched couples. This is the one-to-one inequality of Gutin, Neary and
Yeo; in particular a stable matching has at least half as many couples as any
individually rational matching.

## References

* Gregory Z. Gutin, Philip R. Neary and Anders Yeo (2026 revision),
  *Note on the size of a stable matching*,
  [arXiv:2505.24637v2, §4, Theorem 3](https://arxiv.org/html/2505.24637v2#S4).
-/

@[expose] public section

namespace MathEconLib.Matching

universe u v

namespace MarriageMarket

variable {M : Type u} {W : Type v}
variable (mkt : MarriageMarket M W)
variable [Finite M] [Finite W]

/-- **Size and overlap of stable marriages.** A stable matching `μ` and an
individually rational matching `ν` satisfy `|ν| + |μ ∩ ν| ≤ 2 * |μ|`, counting
couples. -/
theorem ncard_graphOf_add_ncard_inter_le_two_mul_of_stable {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hν : mkt.IndividuallyRational ν) :
    (mkt.graphOf ν).ncard + (mkt.graphOf μ ∩ mkt.graphOf ν).ncard ≤
      2 * (mkt.graphOf μ).ncard :=
  mkt.toContractsMarket.ncard_add_ncard_inter_le_two_mul_ncard_of_stable
    mkt.substitutable_toContractsMarket mkt.sizeMonotone_toContractsMarket
    (Set.toFinite _) (Set.toFinite _)
    ((mkt.isStableMatching_iff_stable_graphOf μ).mp hμ)
    (mkt.individuallyRational_graphOf hν)

/-- A stable matching has at least half as many couples as any individually
rational matching. -/
theorem ncard_graphOf_le_two_mul_of_stable {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hν : mkt.IndividuallyRational ν) :
    (mkt.graphOf ν).ncard ≤ 2 * (mkt.graphOf μ).ncard :=
  (Nat.le_add_right _ _).trans
    (mkt.ncard_graphOf_add_ncard_inter_le_two_mul_of_stable hμ hν)

end MarriageMarket

end MathEconLib.Matching
