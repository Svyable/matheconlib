/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.PaymentBounds
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# Revenue at fixed and minimum regret

A single pair of feasible payments brackets every other payment pointwise. Hence
the endpoints work simultaneously for every prior. Interpolation fills the revenue
interval, and its midpoint minimizes worst-case absolute revenue error.
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

open MathEconLib.Probability

variable {T O : Type*}

/-- Payment rules respecting hard floors, caps and a uniform regret budget. -/
def boundedPayments (v : T → O → ℝ) (f : T → O) (L U : T → ℝ) (ε : ℝ) : Set (T → ℝ) :=
  {p | (∀ t, L t ≤ p t ∧ p t ≤ U t) ∧ RegretAtMost v f p ε}

variable {v : T → O → ℝ} {f : T → O} {L U : T → ℝ} {ε : ℝ} {lo hi : T → ℝ}

/-- Both pointwise envelopes are feasible, even on infinite type spaces. -/
theorem exists_payment_extrema (h : (boundedPayments v f L U ε).Nonempty) :
    ∃ l u, IsLeast (boundedPayments v f L U ε) l ∧ IsGreatest (boundedPayments v f L U ε) u := by
  let S := boundedPayments v f L U ε
  obtain ⟨p, hp⟩ := h
  let w : S := ⟨p, hp⟩
  let _ : Nonempty S := ⟨w⟩
  let l := fun t => ⨅ q : S, q.val t
  let u := fun t => ⨆ q : S, q.val t
  have hl (q : S) (t : T) : l t ≤ q.val t := by
    refine ciInf_le (f := fun r : S => r.val t) ⟨L t, ?_⟩ q
    rintro _ ⟨r, rfl⟩
    exact (r.property.1 t).1
  have hu (q : S) (t : T) : q.val t ≤ u t := by
    refine le_ciSup (f := fun r : S => r.val t) ⟨U t, ?_⟩ q
    rintro _ ⟨r, rfl⟩
    exact (r.property.1 t).2
  refine ⟨l, u, ⟨⟨?_, ?_⟩, fun q hq => hl ⟨q, hq⟩⟩,
    ⟨⟨?_, ?_⟩, fun q hq => hu ⟨q, hq⟩⟩⟩
  · exact fun t => ⟨le_ciInf fun q => (q.property.1 t).1, (hl w t).trans (hp.1 t).2⟩
  · intro t s
    have hs : v t (f s) - v t (f t) + l t - ε ≤ l s := by
      refine le_ciInf fun q => ?_
      linarith [q.property.2 t s, hl q t]
    linarith
  · exact fun t => ⟨(hp.1 t).1.trans (hu w t), ciSup_le fun q => (q.property.1 t).2⟩
  · intro t s
    have ht : u t ≤ v t (f t) - v t (f s) + u s + ε := by
      refine ciSup_le fun q => ?_
      linarith [q.property.2 t s, hu q s]
    linarith

/-- Interpolating payments preserves both the box and the regret budget. -/
theorem boundedPayments_mix (hl : lo ∈ boundedPayments v f L U ε)
    (hu : hi ∈ boundedPayments v f L U ε) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (1 - θ) • lo + θ • hi ∈ boundedPayments v f L U ε := by
  have h := sub_nonneg.mpr h₁
  constructor
  · intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hl.1 t).1 h, mul_le_mul_of_nonneg_left (hu.1 t).1 h₀]
    · linarith [mul_le_mul_of_nonneg_left (hl.1 t).2 h, mul_le_mul_of_nonneg_left (hu.1 t).2 h₀]
  · intro t s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hl.2 t s) h, mul_le_mul_of_nonneg_left (hu.2 t s) h₀]

variable [Fintype T]

/-- Every intermediate revenue is attained, including when the interval collapses. -/
theorem revenue_range (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (d : FinDist T) :
    d.expect '' boundedPayments v f L U ε = Set.Icc (d.expect lo) (d.expect hi) := by
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨d.expect_mono lo p (hl.2 hp), d.expect_mono p hi (hu.2 hp)⟩
  · rintro ⟨ha, hb⟩
    rcases (ha.trans hb).eq_or_lt with he | hlt
    · exact ⟨lo, hl.1, ha.antisymm (hb.trans he.ge)⟩
    have hd := sub_pos.mpr hlt
    let θ := (r - d.expect lo) / (d.expect hi - d.expect lo)
    have h₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ha) hd.le
    have h₁ : θ ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    refine ⟨_, boundedPayments_mix hl.1 hu.1 h₀ h₁, ?_⟩
    rw [FinDist.expect_add, FinDist.expect_smul, FinDist.expect_smul, smul_eq_mul, smul_eq_mul]
    have hz : θ * (d.expect hi - d.expect lo) = r - d.expect lo := div_mul_cancel₀ _ hd.ne'
    linarith

/-- Revenue is unique precisely when payments are pinned down on positive-mass types. -/
theorem revenue_equivalence_iff (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) (d : FinDist T) :
    (∀ p ∈ boundedPayments v f L U ε, d.expect p = d.expect lo) ↔
      ∀ t, 0 < d.pmf t → lo t = hi t := by
  have hle : lo ≤ hi := hl.2 hu.1
  have hn : ∀ t ∈ Finset.univ, 0 ≤ d.pmf t • (hi t - lo t) :=
    fun t _ => smul_nonneg (d.nonneg t) (sub_nonneg.mpr (hle t))
  have key : d.expect hi = d.expect lo ↔ ∀ t, 0 < d.pmf t → lo t = hi t := by
    rw [← sub_eq_zero, ← FinDist.expect_sub, FinDist.expect_eq_sum,
      Finset.sum_eq_zero_iff_of_nonneg hn]
    constructor
    · intro h t ht
      exact (sub_eq_zero.mp ((smul_eq_zero.mp (h t (Finset.mem_univ t))).resolve_left ht.ne')).symm
    · intro h t _
      rcases (d.nonneg t).eq_or_lt with ht | ht
      · rw [← ht, zero_smul]
      · rw [h t ht, sub_self, smul_zero]
  exact ⟨fun h => key.mp (h hi hu.1), fun h p hp =>
    ((d.expect_mono p hi (hu.2 hp)).trans (key.mpr h).le).antisymm (d.expect_mono lo p (hl.2 hp))⟩

/-- One feasible midpoint minimizes worst-case absolute revenue error for every
prior. Both extreme rules witness the sharp lower bound. -/
theorem revenue_minimax (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) :
    ∃ m ∈ boundedPayments v f L U ε, ∀ d : FinDist T,
      (∀ p ∈ boundedPayments v f L U ε,
        |d.expect p - d.expect m| ≤ (d.expect hi - d.expect lo) / 2) ∧
      ∀ c δ : ℝ, (∀ p ∈ boundedPayments v f L U ε, |d.expect p - c| ≤ δ) →
        (d.expect hi - d.expect lo) / 2 ≤ δ := by
  refine ⟨_, boundedPayments_mix hl.1 hu.1 (θ := 1 / 2) (by linarith) (by linarith), ?_⟩
  intro d
  constructor
  · intro p hp
    rw [FinDist.expect_add, FinDist.expect_smul, FinDist.expect_smul, smul_eq_mul, smul_eq_mul]
    have ha := d.expect_mono lo p (hl.2 hp)
    have hb := d.expect_mono p hi (hu.2 hp)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro c δ h
    linarith [(abs_le.mp (h lo hl.1)).1, (abs_le.mp (h hi hu.1)).2]

/-- Demanding the sharp guarantee simultaneously for all priors singles out
one payment rule. Point masses identify it even at types ignored by other priors. -/
theorem existsUnique_minimax_payment (hl : IsLeast (boundedPayments v f L U ε) lo)
    (hu : IsGreatest (boundedPayments v f L U ε) hi) :
    ∃! m, m ∈ boundedPayments v f L U ε ∧ ∀ d : FinDist T,
      ∀ p ∈ boundedPayments v f L U ε,
        |d.expect p - d.expect m| ≤ (d.expect hi - d.expect lo) / 2 := by
  obtain ⟨m, hm, h⟩ := revenue_minimax hl hu
  refine ⟨m, ⟨hm, fun d => (h d).1⟩, ?_⟩
  rintro q ⟨_, hq⟩
  classical
  funext t
  have hml := (h (FinDist.pure t)).1 lo hl.1
  have hmu := (h (FinDist.pure t)).1 hi hu.1
  have hql := hq (FinDist.pure t) lo hl.1
  have hqu := hq (FinDist.pure t) hi hu.1
  simp only [FinDist.expect_pure, abs_le] at hml hmu hql hqu
  linarith [hml.1, hmu.2, hql.1, hqu.2]

/-- At the least feasible regret, a prior-independent pair of payment rules
realizes the entire family of sharp revenue bounds. -/
theorem minimumRegret_revenueBounds (v : T → O → ℝ) (f : T → O) (L U : T → ℝ)
    (hLU : ∀ t, L t ≤ U t) (anchor : T) :
    ∃ r l u, IsLeast {δ | (boundedPayments v f L U δ).Nonempty} r ∧
      IsLeast (boundedPayments v f L U r) l ∧ IsGreatest (boundedPayments v f L U r) u ∧
      ∀ d : FinDist T,
        d.expect '' boundedPayments v f L U r = Set.Icc (d.expect l) (d.expect u) := by
  obtain ⟨a, k, _, hr, _⟩ := minimumRegret_bounded v f L U hLU anchor
  obtain ⟨l, u, hl, hu⟩ := exists_payment_extrema (v := v) (f := f) (L := L) (U := U)
    (ε := cycleRegret (boundedValuation v f L U) id a k) hr.1
  exact ⟨_, l, u, hr, hl, hu, revenue_range hl hu⟩

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
