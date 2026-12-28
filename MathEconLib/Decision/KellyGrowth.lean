/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeibler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic growth and the exact information loss of an allocation

In a finite mutually exclusive outcome model, the entire capital is allocated
according to a probability vector. With reference odds `q`, wealth on outcome
`i` is multiplied by allocation mass divided by reference mass. Under the true
law `p`, maximizing expected log growth selects allocation `p`. Its exact
advantage over allocation `a` is the finite KL divergence from `p` to `a`,
independent of the reference odds. The gain relative to allocation `q` is
KL divergence from `p` to `q`.

The real growth formula requires positive reference and allocation masses on
the true support, not necessarily elsewhere. A zero allocation at any
positive-probability outcome causes zero terminal wealth. The extended loss
records this boundary as infinity, rather than invoking the totalized real
logarithm at zero.

This is the classical all-capital, exclusive-outcome log-growth model of
J. L. Kelly Jr., "A New Interpretation of Information Rate", Bell System
Technical Journal 35 (1956), 917–926. It is not a claim for arbitrary
portfolio returns, constraints, partial investment or unobservable outcomes.
The mathematical KL API is reused from the library's finite-support design.
-/

@[expose] public section

noncomputable section

open BigOperators MathEconLib.Probability
open scoped ENNReal

namespace MathEconLib.Decision.Kelly

variable {α : Type*} [Fintype α]

/-- Expected logarithmic wealth growth under the true law `p`, reference odds
`q`, and allocation `a`. The guards guarantee finite logarithms on support. -/
def growth (p q a : FinDist α) (_hq : p.support ⊆ q.support)
    (_ha : p.support ⊆ a.support) : ℝ :=
  p.expect fun i ↦ Real.log (a.pmf i / q.pmf i)

/-- Investing according to the true law yields the divergence from reference odds. -/
theorem optimal_growth_eq (p q : FinDist α) (hq : p.support ⊆ q.support) :
    growth p q p hq (Finset.Subset.refl _) = FinDist.klDivReal p q hq := by
  rw [growth, FinDist.expect_eq_sum, FinDist.klDivReal_eq_sum]
  simp only [smul_eq_mul]

/-- Reference allocation gives zero log growth, including null outcomes. -/
theorem reference_growth_zero (p q : FinDist α) (hq : p.support ⊆ q.support) :
    growth p q q hq hq = 0 := by
  rw [growth, FinDist.expect_eq_sum]
  simp [Real.log_div_self]

/-- The exact log growth lost by choosing allocation `a` instead of the true law. -/
theorem growth_loss_eq (p q a : FinDist α) (hq : p.support ⊆ q.support)
    (ha : p.support ⊆ a.support) :
    growth p q p hq (Finset.Subset.refl _) - growth p q a hq ha =
      FinDist.klDivReal p a ha := by
  rw [growth, growth, FinDist.expect_eq_sum, FinDist.expect_eq_sum,
    FinDist.klDivReal_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (p.nonneg i) with hp | hp
  · have hp0 : p i = 0 := hp.symm
    simp [hp0]
  · have hi := (FinDist.mem_support p).2 hp
    have hqi := (FinDist.mem_support q).1 (hq hi)
    have hai := (FinDist.mem_support a).1 (ha hi)
    simp only [smul_eq_mul]
    rw [Real.log_div hp.ne' hqi.ne', Real.log_div hai.ne' hqi.ne',
      Real.log_div hp.ne' hai.ne']
    ring

/-- No feasible allocation yields higher expected growth than the true law. -/
theorem growth_le_optimal (p q a : FinDist α) (hq : p.support ⊆ q.support)
    (ha : p.support ⊆ a.support) :
    growth p q a hq ha ≤ growth p q p hq (Finset.Subset.refl _) := by
  rw [← sub_nonneg, growth_loss_eq p q a hq ha]
  exact FinDist.klDivReal_nonneg p a ha

/-- Equality in the growth maximum characterizes the entire allocation, even
when the true law has null outcomes. -/
theorem growth_eq_optimal_iff (p q a : FinDist α) (hq : p.support ⊆ q.support)
    (ha : p.support ⊆ a.support) :
    growth p q a hq ha = growth p q p hq (Finset.Subset.refl _) ↔ a = p := by
  have h := FinDist.klDivReal_eq_zero_iff p a ha
  rw [← growth_loss_eq p q a hq ha, sub_eq_zero] at h
  exact ⟨fun he ↦ (h.mp he.symm).symm, fun he ↦ (h.mpr he.symm).symm⟩

/-- The extended opportunity loss assigns infinity to a zero allocation on
a true positive-probability outcome; the reference odds remain valid. -/
def growthLoss (p q a : FinDist α) (hq : p.support ⊆ q.support) : ℝ≥0∞ :=
  open scoped Classical in
  if ha : p.support ⊆ a.support then
    ENNReal.ofReal (growth p q p hq (Finset.Subset.refl _) - growth p q a hq ha)
  else ⊤

/-- Extended log-growth loss is exactly native KL divergence at every allocation. -/
theorem growthLoss_eq_klDiv (p q a : FinDist α) (hq : p.support ⊆ q.support) :
    growthLoss p q a hq = FinDist.klDiv p a := by
  classical
  by_cases ha : p.support ⊆ a.support
  · rw [growthLoss, dite_eq_left ha, growth_loss_eq p q a hq ha, FinDist.klDiv_eq_ofReal ha]
  · rw [growthLoss, dite_eq_right ha, FinDist.klDiv_of_not_support_subset ha]

/-- Infinite loss is equivalent to an actual positive-probability zero-wealth
outcome, not simply to a zero coordinate anywhere. -/
theorem growthLoss_top_iff (p q a : FinDist α) (hq : p.support ⊆ q.support) :
    growthLoss p q a hq = ⊤ ↔ ∃ i, 0 < p.pmf i ∧ a.pmf i = 0 := by
  rw [growthLoss_eq_klDiv p q a hq]
  constructor
  · intro h
    have hsub : ¬ p.support ⊆ a.support := fun hs ↦
      ((FinDist.klDiv_ne_top_iff p a).2 hs) h
    rw [FinDist.support_subset_iff] at hsub
    push Not at hsub
    obtain ⟨i, ha, hp⟩ := hsub
    exact ⟨i, lt_of_le_of_ne (p.nonneg i) (Ne.symm hp), ha⟩
  · rintro ⟨i, hp, ha⟩
    apply FinDist.klDiv_of_not_support_subset
    intro hs
    exact hp.ne' ((FinDist.support_subset_iff p a).1 hs i ha)

end MathEconLib.Decision.Kelly
