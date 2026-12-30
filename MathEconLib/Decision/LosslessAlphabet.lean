/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.CommonAction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-!
# Minimum lossless report alphabet for a fixed decision problem

An optional client of MathEconLib #999 (head 7e0b09cc) and #676. Take the
finite prior, experiment and payoff table from `Decision.Information`.
For each positive-mass fine report, consider its set of joint-payoff
maximizing actions. A lossless coarse alphabet must select a family of
actions meeting every such set. Conversely a meeting family gives a
deterministic encoder, choosing one of its optimal actions at each fine report.

The lower bound counts only the *positive-mass* coarse reports, even for
arbitrary stochastic channels. Null fine reports impose no constraints and
may be assigned an arbitrary selected action. Nonemptiness of the prior and
each probability law forces a positive-mass fine report, so zero labels
cannot implement the problem. The result concerns this one payoff table,
not Blackwell equivalence for every decision problem. It is the finite
hitting-set formulation of the common-action condition, with no new claim of
mathematical priority.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Decision.LosslessAlphabet

open MathEconLib.Probability

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y]

/-- A set of selected actions meets every argmax set on the support of the
fine report law. The joint payoff comparison avoids dividing by a null mass. -/
def HitsOptimalActions (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (H : Finset A) : Prop :=
  ∀ y, 0 < (FinDist.finMixture π P).pmf y →
    ∃ a ∈ H, ∀ b, signalPayoff π P u y b ≤ signalPayoff π P u y a

variable [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
/-- Any hitting family is nonempty, even if the experiment omits some fine labels. -/
theorem hits_nonempty (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    {H : Finset A} (hH : HitsOptimalActions π P u H) : H.Nonempty := by
  obtain ⟨y, hy⟩ := (FinDist.finMixture π P).exists_pmf_pos
  obtain ⟨a, ha, _⟩ := hH y hy
  exact ⟨a, ha⟩

/-- Exact lower bound for any stochastic garbling: a family of at most as many
actions as *used* coarse reports meets every nonnull fine argmax set. -/
theorem hitting_set_of_lossless_garble {Z : Type*} [Fintype Z]
    (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (M : Y → FinDist Z)
    (heq : decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
      decisionValue π P u) :
    ∃ H : Finset A, HitsOptimalActions π P u H ∧
      H.card ≤ (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)).support.card := by
  classical
  choose act hact using (decisionValue_garble_eq_iff π P u M).mp heq
  let d := FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)
  refine ⟨d.support.image act, ?_, Finset.card_image_le⟩
  intro y hy
  obtain ⟨z, hz⟩ := (M y).exists_pmf_pos
  have hpos : 0 < d.pmf z := by
    change 0 < (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)).pmf z
    rw [← FinDist.finMixture_assoc, FinDist.finMixture_pmf]
    exact (mul_pos hy hz).trans_le
      (Finset.single_le_sum (fun i _ ↦
        mul_nonneg ((FinDist.finMixture π P).nonneg i) ((M i).nonneg z))
        (Finset.mem_univ y))
  have hs : z ∈ d.support := by
    rw [FinDist.support, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hpos⟩
  exact ⟨act z, Finset.mem_image.mpr ⟨z, hs, rfl⟩, hact z y hz⟩

/-- A selected action family of size at most `k` yields a deterministic
lossless encoder into `Fin k`. Empty coarse labels impose no obligation. -/
theorem deterministic_encoding_of_hitting_set (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) {H : Finset A} (hH : HitsOptimalActions π P u H)
    {k : ℕ} (hcard : H.card ≤ k) :
    ∃ e : Y → Fin k,
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ)
        (fun y ↦ FinDist.pure (e y))) u = decisionValue π P u := by
  classical
  obtain ⟨a₀, ha₀⟩ := hits_nonempty π P u hH
  have hall (y : Y) : ∃ a ∈ H, ∀ b,
      signalPayoff π P u y b ≤ signalPayoff π P u y a := by
    by_cases hy : 0 < (FinDist.finMixture π P).pmf y
    · exact hH y hy
    · have hz : (∑ θ, π.pmf θ * (P θ).pmf y) = 0 := by
        change (FinDist.finMixture π P).pmf y = 0
        exact le_antisymm (le_of_not_gt hy) ((FinDist.finMixture π P).nonneg y)
      exact ⟨a₀, ha₀, fun b ↦ by
        rw [signalPayoff_eq_zero_of_sum_eq_zero π P u y b hz,
          signalPayoff_eq_zero_of_sum_eq_zero π P u y a₀ hz]⟩
  choose sel hmem hopt using hall
  let e (y : Y) : Fin k := Fin.castLE hcard (H.equivFin ⟨sel y, hmem y⟩)
  have same (y y' : Y) (he : e y = e y') : sel y = sel y' := by
    have hf : H.equivFin ⟨sel y, hmem y⟩ = H.equivFin ⟨sel y', hmem y'⟩ :=
      Fin.ext (congrArg (fun z : Fin k ↦ z.val) he)
    exact congrArg Subtype.val (H.equivFin.injective hf)
  refine ⟨e, (decisionValue_garble_eq_iff π P u (fun y ↦ FinDist.pure (e y))).mpr ?_⟩
  intro z
  by_cases hz : ∃ y, e y = z
  · obtain ⟨y, hyez⟩ := hz
    refine ⟨sel y, ?_⟩
    intro y' hy' b
    have he' : e y' = z := by
      by_contra hne
      rw [FinDist.pure_pmf_of_ne hne] at hy'
      exact (lt_irrefl 0) hy'
    exact (hopt y' b).trans_eq
      (congrArg (signalPayoff π P u y') (same y' y (he'.trans hyez.symm)))
  · refine ⟨a₀, ?_⟩
    intro y hy _
    have he : e y = z := by
      by_contra hne
      rw [FinDist.pure_pmf_of_ne hne] at hy
      exact (lt_irrefl 0) hy
    exact (hz ⟨y, he⟩).elim

/-- A lossless stochastic channel with at most `k` available report
labels exists exactly when there is a hitting family of size at most `k`.
The reverse direction uses a deterministic channel. -/
theorem lossless_alphabet_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (k : ℕ) :
    (∃ M : Y → FinDist (Fin k),
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
        decisionValue π P u) ↔
      ∃ H : Finset A, HitsOptimalActions π P u H ∧ H.card ≤ k := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨H, hH, hle⟩ := hitting_set_of_lossless_garble π P u M hM
    refine ⟨H, hH, hle.trans ?_⟩
    simpa only [Fintype.card_fin] using
      (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)).support.card_le_univ
  · rintro ⟨H, hH, hcard⟩
    obtain ⟨e, he⟩ := deterministic_encoding_of_hitting_set π P u hH hcard
    exact ⟨fun y ↦ FinDist.pure (e y), he⟩

/-- Allow an arbitrarily large report alphabet while counting only labels
that actually occur. This does not buy any further lossless compression. -/
theorem lossless_used_alphabet_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (k : ℕ) :
    (∃ (n : ℕ) (M : Y → FinDist (Fin n)),
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u ∧
        (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)).support.card ≤ k) ↔
      ∃ H : Finset A, HitsOptimalActions π P u H ∧ H.card ≤ k := by
  constructor
  · rintro ⟨n, M, hM, hn⟩
    obtain ⟨H, hH, hle⟩ := hitting_set_of_lossless_garble π P u M hM
    exact ⟨H, hH, hle.trans hn⟩
  · rintro ⟨H, hH, hcard⟩
    obtain ⟨e, he⟩ := deterministic_encoding_of_hitting_set π P u hH hcard
    refine ⟨k, fun y ↦ FinDist.pure (e y), he, ?_⟩
    simpa only [Fintype.card_fin] using
      (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ)
        (fun y ↦ FinDist.pure (e y)))).support.card_le_univ

/-- No nonempty experiment can be losslessly encoded using zero used reports. -/
theorem zero_used_labels_impossible (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) :
    ¬ ∃ (n : ℕ) (M : Y → FinDist (Fin n)),
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u ∧
        (FinDist.finMixture π (fun θ ↦ FinDist.finMixture (P θ) M)).support.card ≤ 0 := by
  intro h
  obtain ⟨H, hH, hcard⟩ := (lossless_used_alphabet_iff π P u 0).mp h
  have hpos := Finset.card_pos.mpr (hits_nonempty π P u hH)
  exact (not_lt_of_ge hcard) hpos

/-! ### Exact alphabet size in the three-project fixture from #999 -/

/-- Each report names the failed project; either other project earns one. -/
def projectPayoff (a y : Fin 3) : ℝ := if a = y then 0 else 1

private theorem project_joint (y a : Fin 3) :
    signalPayoff FinDist.uniform FinDist.pure projectPayoff y a =
      if a = y then 0 else 1 / 3 := by
  rw [signalPayoff, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [FinDist.pure_pmf_self, FinDist.uniform_pmf, projectPayoff]
    split <;> norm_num
  · intro x _ h
    rw [FinDist.pure_pmf_of_ne h, mul_zero, zero_mul]

private theorem project_report_pos (y : Fin 3) :
    0 < (FinDist.finMixture FinDist.uniform FinDist.pure).pmf y := by
  rw [FinDist.finMixture_pure_right, FinDist.uniform_pmf]
  norm_num

/-- Two labels are both necessary and sufficient. The pairwise-intersection
example of #999 therefore has an exact minimum alphabet, not just failed
pooling into one label. -/
theorem project_lossless_alphabet_iff (k : ℕ) :
    (∃ M : Fin 3 → FinDist (Fin k),
      decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) M)
        projectPayoff = decisionValue FinDist.uniform FinDist.pure projectPayoff) ↔
      2 ≤ k := by
  rw [lossless_alphabet_iff]
  constructor
  · rintro ⟨H, hH, hcard⟩
    obtain ⟨a, ha, _⟩ := hH 0 (project_report_pos 0)
    obtain ⟨b, hb, hbopt⟩ := hH a (project_report_pos a)
    have hab : a ≠ b := by
      intro he
      subst b
      obtain ⟨c, hc⟩ := exists_ne a
      have hbad := hbopt c
      rw [project_joint, project_joint, ite_eq_right hc, ite_eq_left rfl] at hbad
      norm_num at hbad
    have hsub : ({a, b} : Finset (Fin 3)) ⊆ H := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hc
    exact hc.trans hcard
  · intro hk
    refine ⟨{0, 1}, ?_, ?_⟩
    · intro y _
      by_cases hy : y = 0
      · refine ⟨1, by simp, fun b ↦ ?_⟩
        subst y
        rw [project_joint, project_joint, ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)]
        split <;> norm_num
      · refine ⟨0, by simp, fun b ↦ ?_⟩
        rw [project_joint, project_joint, ite_eq_right (Ne.symm hy)]
        split <;> norm_num
    · simpa using hk

end MathEconLib.Decision.LosslessAlphabet
