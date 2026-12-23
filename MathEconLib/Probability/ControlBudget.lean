/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.ScoreRegretTotalVariation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# What a controlled share of voters can do to an outcome distribution

An honest share `t` of a population reports according to a distribution `p`. A manipulator
controls the remaining share `1 - t` (bought votes, bots, a captured committee) and may have them
report according to any distribution `r`. The aggregate report distribution is the mixture
`t p + (1 - t) r`.

* **Exactly the one-sided tilts are reachable.** With `t < 1`, a target `q` is reachable if and
  only if `t p a ≤ q a` for every outcome `a` (`exists_mixture_eq_iff`). The manipulator can make
  a rare outcome many times likelier, but cannot push any outcome below a fraction `t` of its
  honest probability. The smallest controlled share that reaches `q` is therefore
  `1 - min_a q a / p a` over the support of `p`.
* **Total variation is a lower bound on the budget, not the budget.** A reachable `q` satisfies
  `tvDist p q ≤ 1 - t` (`tvDist_le_of_mixture_eq`), but the converse fails badly: from a fair coin
  to a sure head is total variation `1/2`, yet no controlled share short of everyone reaches it
  (`tvDist_understates_control_budget`).

The reachability statement formalises the observation behind the "tilt" in Anthropic's
crypto-notes, note 000200 (adaptive coin flipping, `tex/idea.tex`, Section 2, and
`lean/AdaptiveCoinFlipping/Tilt.lean`; dual MIT/CC0, https://github.com/anthropics/crypto-notes):
a speaker corrupted with probability `δ` can produce exactly the message distributions that keep a
fraction `1 - δ` of every honest probability, and such a tilt cannot make a message rare. The proofs
here are written for MathEconLib's `FinDist`; no code is copied.

## Main statements

* `exists_mixture_eq_iff`: reachable distributions are exactly the one-sided tilts.
* `tvDist_mixture_le`, `tvDist_le_of_mixture_eq`: a controlled share `1 - t` moves the
  distribution by at most `1 - t` in total variation.
* `tvDist_understates_control_budget`: total variation `1/2`, yet only full control reaches the
  target.

## Tags

manipulation, vote buying, contamination, mixture, total variation, tilt
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability

variable {α : Type*} [Fintype α]

/-- A target distribution is reachable by a manipulator controlling share `1 - t < 1`, with the
honest share reporting `p`, exactly when it keeps at least a fraction `t` of every honest
probability. -/
theorem exists_mixture_eq_iff (t : unitInterval) (ht : (t : ℝ) < 1) (p q : FinDist α) :
    (∃ r : FinDist α, FinDist.mixture t p r = q) ↔ ∀ a, (t : ℝ) * p.pmf a ≤ q.pmf a := by
  have hpos : 0 < 1 - (t : ℝ) := by linarith
  constructor
  · rintro ⟨r, rfl⟩ a
    rw [FinDist.mixture_pmf]
    have := mul_nonneg hpos.le (r.nonneg a)
    linarith
  · intro h
    refine ⟨⟨fun a => (q.pmf a - (t : ℝ) * p.pmf a) / (1 - (t : ℝ)),
      fun a => div_nonneg (by linarith [h a]) hpos.le, ?_⟩, ?_⟩
    · change ∑ a, (q.pmf a - (t : ℝ) * p.pmf a) / (1 - (t : ℝ)) = 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_one, p.sum_one,
        mul_one, div_self hpos.ne']
    · apply FinDist.ext
      intro a
      rw [FinDist.mixture_pmf]
      change (t : ℝ) * p.pmf a + (1 - (t : ℝ)) * ((q.pmf a - (t : ℝ) * p.pmf a) / (1 - (t : ℝ))) =
        q.pmf a
      rw [mul_div_cancel₀ _ hpos.ne']
      ring

/-- A manipulator controlling share `1 - t` moves the report distribution by at most `1 - t` in
total variation. -/
theorem tvDist_mixture_le (t : unitInterval) (p r : FinDist α) :
    tvDist p (FinDist.mixture t p r) ≤ 1 - (t : ℝ) := by
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have hterm : ∀ a, |p.pmf a - (FinDist.mixture t p r).pmf a| ≤
      (1 - (t : ℝ)) * (p.pmf a + r.pmf a) := by
    intro a
    have hp := p.nonneg a
    have hr := r.nonneg a
    rw [FinDist.mixture_pmf, show p.pmf a - ((t : ℝ) * p.pmf a + (1 - (t : ℝ)) * r.pmf a) =
      (1 - (t : ℝ)) * (p.pmf a - r.pmf a) by ring, abs_mul, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) h1
  unfold tvDist
  calc (1 / 2) * ∑ a, |p.pmf a - (FinDist.mixture t p r).pmf a|
      ≤ (1 / 2) * ∑ a, (1 - (t : ℝ)) * (p.pmf a + r.pmf a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by norm_num)
    _ = 1 - (t : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_one, r.sum_one]
        ring

/-- Any distribution reachable with controlled share `1 - t` is within `1 - t` of the honest one
in total variation, so total variation is a lower bound on the control budget. -/
theorem tvDist_le_of_mixture_eq {t : unitInterval} {p q r : FinDist α}
    (h : FinDist.mixture t p r = q) : tvDist p q ≤ 1 - (t : ℝ) :=
  h ▸ tvDist_mixture_le t p r

/-- Total variation understates the control budget. From a fair coin to a sure head is total
variation `1/2`, yet a manipulator who leaves any positive share honest cannot reach it: the
honest share keeps putting mass on tails. -/
theorem tvDist_understates_control_budget :
    tvDist (FinDist.uniform : FinDist (Fin 2)) (FinDist.pure 0) = 1 / 2 ∧
      ∀ t : unitInterval, 0 < (t : ℝ) →
        ¬ ∃ r : FinDist (Fin 2), FinDist.mixture t FinDist.uniform r = FinDist.pure 0 := by
  have hu : ∀ a : Fin 2, (FinDist.uniform : FinDist (Fin 2)).pmf a = 1 / 2 := by
    intro a
    rw [FinDist.uniform_pmf]
    norm_num
  have h10 : (FinDist.pure (0 : Fin 2)).pmf 1 = 0 := FinDist.pure_pmf_of_ne (by decide)
  refine ⟨?_, ?_⟩
  · have h0 : (FinDist.uniform : FinDist (Fin 2)).pmf 0 - (FinDist.pure (0 : Fin 2)).pmf 0 =
        -(1 / 2) := by
      rw [hu, FinDist.pure_pmf_self]
      norm_num
    have h1 : (FinDist.uniform : FinDist (Fin 2)).pmf 1 - (FinDist.pure (0 : Fin 2)).pmf 1 =
        1 / 2 := by
      rw [hu, h10]
      norm_num
    unfold tvDist
    rw [Fin.sum_univ_two, h0, h1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  · rintro t ht ⟨r, hr⟩
    have h := congrArg (fun d : FinDist (Fin 2) => d.pmf 1) hr
    simp only [FinDist.mixture_pmf, hu, h10] at h
    have hm := mul_nonneg (sub_nonneg.mpr t.2.2) (r.nonneg 1)
    linarith

end MathEconLib.Probability
