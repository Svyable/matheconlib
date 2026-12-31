/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.GarblingNoisyLocal
public import MathEconLibExamples.Probability.GarblingNoisySharp
public import MathEconLibExamples.AssetPricing.PortfolioGarbling
import Mathlib.Tactic.Linarith

/-!
# The garbling braid: rank-local certificates license the removal gain

This leaf identifies the two quantities carried by the rank-local garbling
certificate (`MathEconLib.Probability.FinDist.GarblingNoisyLocal`, with its
exact companion `GarblingRankLocal`) and by the portfolio garbling-removal
gain (`MathEconLibExamples.PortfolioGarbling.score_lift_gap`).

The certificate side assigns to a pair of experiments `P`, `Q` the least
common total-variation cap at which one common garbling kernel exists; the
rank-local theorem says that cap is already determined by tests on at most
`rank * (card Z - 1) + 1` states, at exactly the same tolerance. The gain
side assigns to a common garbling `M` the exact score gain
`γ / 2 * conditionalRisk` of removing it, but its hypothesis is an *exact*
common garbling on the prior support.

The braid is the identification at cap zero: feasibility of the certificate
at tolerance `0` is, state by state, exact equality of the garbled and target
rows, so a rank-local certificate at cap `0` produces precisely the common
garbling whose removal gain is `γ / 2 * conditionalRisk`. Both the exact
rank-local test (cutoff `rank + 1`) and the noisy rank-local test at cap `0`
(cutoff `rank * (card Z - 1) + 1`) are carried across.

The gap is equally explicit, and it is a theorem below, not a caveat: at a
strictly positive cap the certificate does *not* license the gain formula.
In the specialist family at `r = k = 2` a common kernel attains cap `2 / 3`,
yet no exact common garbling exists at all, so the gain identity has no
kernel to attach to there. The exact hypothesis of the gain theorem is
therefore load-bearing, and the noisy certificate at `δ > 0` and the removal
gain are different objects separated by exactly the positivity of the least
common cap.

Consumers (stated here only, not built): portfolio and robust-choice
examples that need a *certified* common garbling before applying the removal
gain, and any downstream lane that currently assumes a common garbling
without a finite certificate for it.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibExamples.GarblingBraid

/-- Total variation of a distribution against itself is zero. -/
theorem tv_self {α : Type*} [Fintype α] (p : FinDist α) : p.tv p = 0 := by
  unfold FinDist.tv
  simp

/-- A total-variation cap of zero forces the two distributions to agree. -/
theorem eq_of_tv_le_zero {α : Type*} [Fintype α] (p q : FinDist α)
    (h : p.tv q ≤ 0) : p = q := by
  have hnn : 0 ≤ p.tv q := by
    unfold FinDist.tv
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ abs_nonneg _) (by norm_num)
  have h0 : p.tv q = 0 := le_antisymm h hnn
  unfold FinDist.tv at h0
  have hs : (∑ x, |p.pmf x - q.pmf x|) = 0 := by linarith
  apply FinDist.ext
  intro x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ ↦ abs_nonneg (p.pmf x - q.pmf x))).mp hs x (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- **The exact braid.** If every set of at most `rank + 1` states admits a
kernel matching `Q` exactly on that set, then one common kernel matches `Q`
on every state, and for that kernel the garbling-removal gain of
`PortfolioGarbling.score_lift_gap` is exactly `γ / 2 * conditionalRisk`,
for every prior, payoff table, allocation rule and signed risk parameter. -/
theorem garbling_gain_of_rank_local {Θ Y Z I : Type*} [Fintype Θ] [Nonempty Θ]
    [Fintype Y] [Fintype Z] [Fintype I]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, FinDist.finMixture (P θ) M = Q θ) :
    ∃ M : Y → FinDist Z, (∀ θ, FinDist.finMixture (P θ) M = Q θ) ∧
      ∀ (π : FinDist Θ) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ : ℝ),
        PortfolioGarbling.reportScore π P r (PortfolioGarbling.lift M w) γ -
          PortfolioGarbling.reportScore π Q r w γ =
            γ / 2 * PortfolioGarbling.conditionalRisk π P M r w := by
  obtain ⟨M, hM⟩ := FinDist.common_garbling_of_rank_local P Q h
  exact ⟨M, hM, fun π r w γ ↦
    PortfolioGarbling.score_lift_gap π P Q M r w γ (fun θ _ ↦ (hM θ).symm)⟩

/-- **The noisy braid at cap zero.** The same conclusion from the noisy
rank-local certificate at tolerance `0`: if every set of at most
`rank * (card Z - 1) + 1` states admits a kernel whose garbled rows are
within total variation `0` of the targets, the certified kernel is an exact
common garbling and its removal gain is `γ / 2 * conditionalRisk`. -/
theorem garbling_gain_of_noisy_rank_local {Θ Y Z I : Type*} [Fintype Θ]
    [Nonempty Θ] [Nonempty Z] [Fintype Y] [Fintype Z] [Fintype I]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) *
        (Fintype.card Z - 1) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, ((P θ).finMixture M).tv (Q θ) ≤ 0) :
    ∃ M : Y → FinDist Z, (∀ θ, FinDist.finMixture (P θ) M = Q θ) ∧
      ∀ (π : FinDist Θ) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ : ℝ),
        PortfolioGarbling.reportScore π P r (PortfolioGarbling.lift M w) γ -
          PortfolioGarbling.reportScore π Q r w γ =
            γ / 2 * PortfolioGarbling.conditionalRisk π P M r w := by
  obtain ⟨M, hM⟩ := (FinDist.common_noisy_garbling_rank_local_iff P Q 0).mpr h
  have hex : ∀ θ, FinDist.finMixture (P θ) M = Q θ :=
    fun θ ↦ eq_of_tv_le_zero _ _ (hM θ)
  exact ⟨M, hex, fun π r w γ ↦
    PortfolioGarbling.score_lift_gap π P Q M r w γ (fun θ _ ↦ (hex θ).symm)⟩

/-- **The transported zero-gain characterization.** Under the exact
rank-local certificate and strictly positive risk aversion, the certified
kernel's removal gain vanishes exactly when every reachable garbling branch
leaves terminal wealth unchanged, by
`PortfolioGarbling.score_lift_eq_iff`. -/
theorem garbling_gain_eq_zero_iff_of_rank_local {Θ Y Z I : Type*} [Fintype Θ]
    [Nonempty Θ] [Fintype Y] [Fintype Z] [Fintype I]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, FinDist.finMixture (P θ) M = Q θ) :
    ∃ M : Y → FinDist Z, (∀ θ, FinDist.finMixture (P θ) M = Q θ) ∧
      ∀ (π : FinDist Θ) (r : I → Θ → ℝ) (w : Z → FinDist I) {γ : ℝ},
        0 < γ →
        (PortfolioGarbling.reportScore π P r (PortfolioGarbling.lift M w) γ =
          PortfolioGarbling.reportScore π Q r w γ ↔
            ∀ θ, 0 < π.pmf θ → ∀ y, 0 < (P θ).pmf y →
              ∀ z, 0 < (M y).pmf z →
                PortfolioGarbling.wealth r w θ z =
                  PortfolioGarbling.wealth r (PortfolioGarbling.lift M w) θ y) := by
  obtain ⟨M, hM⟩ := FinDist.common_garbling_of_rank_local P Q h
  exact ⟨M, hM, fun π r w γ hγ ↦
    PortfolioGarbling.score_lift_eq_iff π P Q M r w γ hγ (fun θ _ ↦ (hM θ).symm)⟩

/-- **The gap, as a theorem.** In the specialist family at `r = k = 2` the
noisy common-garbling certificate holds at cap `2 / 3` — the uniform kernel
attains it — but no exact common garbling exists, so the removal-gain
identity of the braid has no kernel to attach to. A strictly positive least
common cap is therefore exactly the obstruction between the noisy
certificate and the gain formula. -/
theorem specialist_noisy_certificate_without_exact_garbling :
    (∃ M : Fin 2 → FinDist (Option (Fin 2)), ∀ s,
      (FinDist.finMixture (FinDist.specialistSource 2 2 s) M).tv
        (FinDist.specialistTarget 2 2 s) ≤ 2 / 3) ∧
    ¬ ∃ M : Fin 2 → FinDist (Option (Fin 2)), ∀ s,
      FinDist.finMixture (FinDist.specialistSource 2 2 s) M =
        FinDist.specialistTarget 2 2 s := by
  constructor
  · obtain ⟨M, hM⟩ := FinDist.specialist_full_attains 2 2
    exact ⟨M, fun s ↦ by
      have hs := hM s
      norm_num at hs ⊢
      linarith⟩
  · rintro ⟨M, hM⟩
    have h0 : ∀ s, (FinDist.finMixture (FinDist.specialistSource 2 2 s) M).tv
        (FinDist.specialistTarget 2 2 s) ≤ 0 := by
      intro s
      exact le_of_eq (by rw [hM s]; exact tv_self _)
    have hge := FinDist.specialist_full_lower 2 2 M 0 h0
    norm_num at hge

end MathEconLibExamples.GarblingBraid
