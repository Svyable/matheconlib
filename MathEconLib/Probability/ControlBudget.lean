/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.ScoreRegretTotalVariation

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
* `maxHonestShare`, `exists_mixture_eq_iff_le_maxHonestShare`: the minimal control budget is
  `1 - min_a q a / p a` over the support of `p`.
* `tvDist_le_one_sub_maxHonestShare`, `maxHonestShare_eq_one_iff`: the budget is at least the
  total variation, and it is zero exactly when the target is the honest distribution.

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
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_one, p.sum_one,
        mul_one, mul_inv_cancel₀ hpos.ne']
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

/-! ## The minimal control budget -/

/-- Membership in the support of a finite distribution. -/
lemma mem_support_iff_pmf_pos {p : FinDist α} {a : α} : a ∈ p.support ↔ 0 < p.pmf a := by
  rw [FinDist.support, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The support of a finite distribution is nonempty. -/
lemma support_nonempty_of_finDist (p : FinDist α) : p.support.Nonempty := by
  obtain ⟨a, ha⟩ := p.exists_pmf_pos
  exact ⟨a, mem_support_iff_pmf_pos.mpr ha⟩

/-- The largest honest share that still lets a manipulator reach `q` from `p`: the smallest
likelihood ratio `q a / p a` over the support of `p`. The minimal control budget is
`1 - maxHonestShare p q`. -/
def maxHonestShare (p q : FinDist α) : ℝ :=
  p.support.inf' (support_nonempty_of_finDist p) fun a => q.pmf a / p.pmf a

/-- The one-sided tilt condition holds for a nonnegative share exactly up to `maxHonestShare`. -/
theorem forall_mul_le_iff_le_maxHonestShare {t : ℝ} (ht : 0 ≤ t) (p q : FinDist α) :
    (∀ a, t * p.pmf a ≤ q.pmf a) ↔ t ≤ maxHonestShare p q := by
  constructor
  · intro h
    refine Finset.le_inf' _ _ fun a ha => ?_
    exact (le_div_iff₀ (mem_support_iff_pmf_pos.mp ha)).mpr (h a)
  · intro h a
    rcases (p.nonneg a).lt_or_eq with hp | hp
    · exact (le_div_iff₀ hp).mp
        (h.trans (Finset.inf'_le _ (mem_support_iff_pmf_pos.mpr hp)))
    · rw [← hp, mul_zero]
      exact q.nonneg a

/-- The largest honest share is nonnegative. -/
theorem maxHonestShare_nonneg (p q : FinDist α) : 0 ≤ maxHonestShare p q :=
  Finset.le_inf' _ _ fun a _ => div_nonneg (q.nonneg a) (p.nonneg a)

/-- The largest honest share is at most one: no target keeps more than all of the honest mass. -/
theorem maxHonestShare_le_one (p q : FinDist α) : maxHonestShare p q ≤ 1 := by
  have h := (forall_mul_le_iff_le_maxHonestShare (maxHonestShare_nonneg p q) p q).mpr le_rfl
  have hsum : maxHonestShare p q * ∑ a, p.pmf a ≤ ∑ a, q.pmf a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h a
  rwa [p.sum_one, q.sum_one, mul_one] at hsum

/-- **Minimal control budget.** With honest share `t < 1`, the manipulator reaches `q` exactly
when `t ≤ maxHonestShare p q`; equivalently, the controlled share must be at least
`1 - maxHonestShare p q`. -/
theorem exists_mixture_eq_iff_le_maxHonestShare (t : unitInterval) (ht : (t : ℝ) < 1)
    (p q : FinDist α) :
    (∃ r : FinDist α, FinDist.mixture t p r = q) ↔ (t : ℝ) ≤ maxHonestShare p q := by
  rw [exists_mixture_eq_iff t ht p q]
  exact forall_mul_le_iff_le_maxHonestShare t.2.1 p q

/-- Keeping a share `τ ≤ 1` of every honest probability moves the distribution by at most
`1 - τ` in total variation. -/
theorem tvDist_le_one_sub_of_forall_mul_le {τ : ℝ} (hτ : τ ≤ 1) {p q : FinDist α}
    (h : ∀ a, τ * p.pmf a ≤ q.pmf a) : tvDist p q ≤ 1 - τ := by
  have hterm : ∀ a, |p.pmf a - q.pmf a| ≤ (1 - τ) * p.pmf a + (q.pmf a - τ * p.pmf a) := by
    intro a
    have hp := p.nonneg a
    have hq := h a
    have h1 : 0 ≤ (1 - τ) * p.pmf a := mul_nonneg (by linarith) hp
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold tvDist
  calc (1 / 2) * ∑ a, |p.pmf a - q.pmf a|
      ≤ (1 / 2) * ∑ a, ((1 - τ) * p.pmf a + (q.pmf a - τ * p.pmf a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by norm_num)
    _ = 1 - τ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          p.sum_one, q.sum_one]
        ring

/-- **Total variation bounds the minimal budget from below.** The smallest controlled share that
reaches `q`, namely `1 - maxHonestShare p q`, is at least `tvDist p q`. -/
theorem tvDist_le_one_sub_maxHonestShare (p q : FinDist α) :
    tvDist p q ≤ 1 - maxHonestShare p q :=
  tvDist_le_one_sub_of_forall_mul_le (maxHonestShare_le_one p q)
    ((forall_mul_le_iff_le_maxHonestShare (maxHonestShare_nonneg p q) p q).mpr le_rfl)

/-- No budget is needed exactly when the target is the honest distribution. -/
theorem maxHonestShare_eq_one_iff (p q : FinDist α) : maxHonestShare p q = 1 ↔ p = q := by
  constructor
  · intro h1
    have h := (forall_mul_le_iff_le_maxHonestShare (maxHonestShare_nonneg p q) p q).mpr le_rfl
    rw [h1] at h
    have hle : ∀ a ∈ Finset.univ, p.pmf a ≤ q.pmf a := fun a _ => by
      have ha := h a
      rwa [one_mul] at ha
    have hsum : ∑ a, p.pmf a = ∑ a, q.pmf a := by rw [p.sum_one, q.sum_one]
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    exact FinDist.ext p q fun a => heq a (Finset.mem_univ a)
  · rintro rfl
    refine le_antisymm (maxHonestShare_le_one p p) (Finset.le_inf' _ _ fun a ha => ?_)
    rw [div_self (mem_support_iff_pmf_pos.mp ha).ne']

/-- In the fair-coin example the largest honest share is zero: reaching a sure head takes full
control, while the total variation is only `1/2`. -/
theorem maxHonestShare_uniform_pure :
    maxHonestShare (FinDist.uniform : FinDist (Fin 2)) (FinDist.pure 0) = 0 := by
  have hu : (FinDist.uniform : FinDist (Fin 2)).pmf 1 = 1 / 2 := by
    rw [FinDist.uniform_pmf]
    norm_num
  have h10 : (FinDist.pure (0 : Fin 2)).pmf 1 = 0 := FinDist.pure_pmf_of_ne (by decide)
  refine le_antisymm ?_ (maxHonestShare_nonneg _ _)
  have hmem : (1 : Fin 2) ∈ (FinDist.uniform : FinDist (Fin 2)).support :=
    mem_support_iff_pmf_pos.mpr (by rw [hu]; norm_num)
  calc maxHonestShare (FinDist.uniform : FinDist (Fin 2)) (FinDist.pure 0)
      ≤ (FinDist.pure (0 : Fin 2)).pmf 1 / (FinDist.uniform : FinDist (Fin 2)).pmf 1 :=
        Finset.inf'_le _ hmem
    _ = 0 := by rw [h10, zero_div]

end MathEconLib.Probability
