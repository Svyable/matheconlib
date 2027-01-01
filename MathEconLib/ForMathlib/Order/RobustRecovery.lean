/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Common reports under bounded errors and arbitrary row failures

Two signal vectors share a report exactly when the number of disjoint
pairs of error intervals fits in their combined failure budgets. The failure
sets need not be the same under the two explanations of the report.

For scalar targets we construct one estimator across all budgets. For affine
readings with known loadings and offsets, the criterion reduces to counting
resolving rows for every pair of budgets. The application in
`MathEconLibExamples.Econometrics.AdaptiveSurvey` proves the sharp loss from
withholding the budget, including the case of strictly positive error bounds.

## Related work

Keith Marzullo (1990), *Tolerating Failures of Continuous-Valued Sensors*,
Theorem 1, [technical report](https://ntrs.nasa.gov/citations/19900018719).
The known-budget sufficiency bound is related to the width of the fusion interval.
Here the converse is for arbitrary scalar estimators and the pair tests allow
different budgets. This file makes no continuity or computability claim.

Svyable's earlier `ContaminatedSlopeRecovery` example, at
[f14f3d03](https://github.com/Svyable/matheconlib/commit/f14f3d03df46),
also uses compatible lower endpoints for one tolerance and an unknown common intercept.
-/

@[expose] public noncomputable section

namespace MathEconLib.ForMathlib.RobustRecovery

variable {I : Type*} [Fintype I]

/-- Rows where a reported value lies outside the closed error interval. -/
def violations (r x y : I → ℝ) : Finset I :=
  Finset.univ.filter fun i => r i < |x i - y i|

/-- At most `k` reported rows may depart arbitrarily from their prescribed intervals. -/
def Admissible (r : I → ℝ) (k : ℕ) (x y : I → ℝ) : Prop :=
  (violations r x y).card ≤ k

/-- A shared report exists exactly when the two failure budgets together cover all rows
with disjoint intervals. The two candidate signals may have different radii and budgets. -/
theorem exists_common_report_iff_add (r s : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, 0 ≤ s i) (k l : ℕ) (x z : I → ℝ) :
    (∃ y, Admissible r k x y ∧ Admissible s l z y) ↔
      (violations (fun i => r i + s i) x z).card ≤ k + l := by
  classical
  let D := violations (fun i => r i + s i) x z
  constructor
  · rintro ⟨y, hx, hz⟩
    have hsub : D ⊆ violations r x y ∪ violations s z y := by
      intro i hi
      by_contra h
      simp only [Finset.mem_union, violations, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_lt] at h
      have h₁ := abs_le.mp h.1
      have h₂ := abs_le.mp h.2
      have hbound : |x i - z i| ≤ r i + s i := abs_le.mpr ⟨by linarith, by linarith⟩
      exact not_lt.mpr hbound (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hx hz))
  · intro h
    change D.card ≤ k + l at h
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (min_le_right k D.card)
    have hrest : (D \ A).card ≤ l := by
      rw [Finset.card_sdiff_of_subset hA, hcard]
      omega
    -- On compatible rows choose the larger lower endpoint of the two intervals.
    let c := fun i => max (x i - r i) (z i - s i)
    have hc (i : I) (hi : i ∉ D) : |x i - c i| ≤ r i ∧ |z i - c i| ≤ s i := by
      have hgap : |x i - z i| ≤ r i + s i := by
        exact not_lt.mp fun ht => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
      have hpair := abs_le.mp hgap
      have hxl : x i - r i ≤ c i := le_max_left _ _
      have hzl : z i - s i ≤ c i := le_max_right _ _
      have hxu : c i ≤ x i + r i := max_le (by linarith [hr i]) (by linarith)
      have hzu : c i ≤ z i + s i := max_le (by linarith) (by linarith [hs i])
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    -- On incompatible rows respect one of the two signals, charging the other.
    let y := fun i => if i ∈ A then z i else if i ∈ D then x i else c i
    refine ⟨y, ?_, ?_⟩
    · have hx : violations r x y ⊆ A := by
        intro i hi
        by_contra ha
        refine (not_lt.mpr ?_ : ¬ r i < |x i - y i|) (Finset.mem_filter.mp hi).2
        by_cases hd : i ∈ D
        · simpa [y, ha, hd] using hr i
        · simpa [y, ha, hd] using (hc i hd).1
      exact (Finset.card_le_card hx).trans (hcard.le.trans (min_le_left _ _))
    · have hz : violations s z y ⊆ D \ A := by
        intro i hi
        have ha : i ∉ A := by
          intro hai
          refine (not_lt.mpr ?_ : ¬ s i < |z i - y i|) (Finset.mem_filter.mp hi).2
          simpa [y, hai] using hs i
        refine Finset.mem_sdiff.mpr ⟨?_, ha⟩
        by_contra hd
        refine (not_lt.mpr ?_ : ¬ s i < |z i - y i|) (Finset.mem_filter.mp hi).2
        simpa [y, ha, hd] using (hc i hd).2
      exact (Finset.card_le_card hz).trans hrest

/-- With the same tolerances and failure budget under both signals, the exact threshold
is twice the budget. Touching intervals share an endpoint. -/
theorem exists_common_report_iff (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (k : ℕ) (x z : I → ℝ) :
    (∃ y, Admissible r k x y ∧ Admissible r k z y) ↔
      (violations (fun i => 2 * r i) x z).card ≤ 2 * k := by
  simpa only [two_mul] using exists_common_report_iff_add r r hr hr k k x z

variable {Θ Y B : Type*}

/-- A scalar estimator can meet state-dependent tolerances exactly when the target
intervals of every two states admitting the same observation intersect. On reachable
observations use the supremum of the compatible lower endpoints. No compactness,
prior distribution or regularity of the estimator is required. -/
theorem exists_estimator_iff (A : Θ → Y → Prop) (T e : Θ → ℝ) :
    (∃ g : Y → ℝ, ∀ θ y, A θ y → |g y - T θ| ≤ e θ) ↔
      ∀ θ φ, (∃ y, A θ y ∧ A φ y) → |T θ - T φ| ≤ e θ + e φ := by
  constructor
  · rintro ⟨g, hg⟩ θ φ ⟨y, hy, hz⟩
    have h := abs_le.mp (hg θ y hy)
    have h' := abs_le.mp (hg φ y hz)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let L (y : Y) : Set ℝ := {u | ∃ θ, A θ y ∧ u = T θ - e θ}
    refine ⟨fun y ↦ sSup (L y), ?_⟩
    intro θ y hy
    have hmem : T θ - e θ ∈ L y := ⟨θ, hy, rfl⟩
    have hub : ∀ u ∈ L y, u ≤ T θ + e θ := by
      rintro _ ⟨φ, hz, rfl⟩
      linarith [(abs_le.mp (h φ θ ⟨y, hz, hy⟩)).2]
    have hlo := le_csSup (show BddAbove (L y) from ⟨_, hub⟩) hmem
    have hhi := csSup_le (show (L y).Nonempty from ⟨_, hmem⟩) hub
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- With nested feasible reports, one estimator works without a budget input.
The new tolerances must cover the diameter from either of two possible budgets. -/
theorem exists_adaptive_of_nested (A : B → Θ → Y → Prop) (T : Θ → ℝ) (e f : B → ℝ)
    (nested : ∀ b c, (∀ θ y, A b θ y → A c θ y) ∨ (∀ θ y, A c θ y → A b θ y))
    (oracle : ∀ b, ∃ g : Y → ℝ, ∀ θ y, A b θ y → |g y - T θ| ≤ e b)
    (cover : ∀ b c, e b + e b ≤ f b + f c) :
    ∃ g : Y → ℝ, ∀ b θ y, A b θ y → |g y - T θ| ≤ f b := by
  have h := (exists_estimator_iff (fun p : B × Θ ↦ A p.1 p.2)
    (fun p ↦ T p.2) (fun p ↦ f p.1)).mpr
  suffices hp : ∀ p q : B × Θ, (∃ y, A p.1 p.2 y ∧ A q.1 q.2 y) →
      |T p.2 - T q.2| ≤ f p.1 + f q.1 by
    obtain ⟨g, hg⟩ := h hp
    exact ⟨g, fun b θ ↦ hg (b, θ)⟩
  rintro ⟨b, θ⟩ ⟨c, φ⟩ ⟨y, hy, hz⟩
  change |T θ - T φ| ≤ f b + f c
  have gap (d : B) (hθ : A d θ y) (hφ : A d φ y) : |T θ - T φ| ≤ e d + e d :=
    (exists_estimator_iff (A d) T (fun _ ↦ e d)).mp (oracle d) θ φ ⟨y, hθ, hφ⟩
  rcases nested b c with hbc | hcb
  · exact (gap c (hbc θ y hy) hz).trans ((cover c b).trans_eq (add_comm _ _))
  · exact (gap b hy (hcb φ y hz)).trans (cover b c)

/-- If each guarantee is at least δ times any other, adaptation costs at most
a factor of 2 / (1 + δ). Taking δ = 0 gives factor two for any nonnegative
schedule, even when some of the guarantees require exact recovery. -/
theorem exists_adaptive_scaled (A : B → Θ → Y → Prop) (T : Θ → ℝ) (e : B → ℝ)
    (nested : ∀ b c, (∀ θ y, A b θ y → A c θ y) ∨ (∀ θ y, A c θ y → A b θ y))
    (oracle : ∀ b, ∃ g : Y → ℝ, ∀ θ y, A b θ y → |g y - T θ| ≤ e b)
    (δ : ℝ) (hδ : 0 ≤ δ) (hrel : ∀ b c, δ * e b ≤ e c) :
    ∃ g : Y → ℝ, ∀ b θ y, A b θ y → |g y - T θ| ≤ 2 / (1 + δ) * e b := by
  apply exists_adaptive_of_nested A T e (fun b ↦ 2 / (1 + δ) * e b) nested oracle
  intro b c
  rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + δ)]
  linarith [hrel b c]

/-- Exact elimination of the shared observation for arbitrary signals with state-dependent
noise bounds, failure budgets and desired precision. -/
theorem exists_robust_estimator_iff (m r : Θ → I → ℝ) (hr : ∀ θ i, 0 ≤ r θ i)
    (k : Θ → ℕ) (T e : Θ → ℝ) :
    (∃ g : (I → ℝ) → ℝ, ∀ θ y, Admissible (r θ) (k θ) (m θ) y → |g y - T θ| ≤ e θ) ↔
      ∀ θ φ, (violations (fun i ↦ r θ i + r φ i) (m θ) (m φ)).card ≤ k θ + k φ →
        |T θ - T φ| ≤ e θ + e φ := by
  rw [exists_estimator_iff (fun θ ↦ Admissible (r θ) (k θ) (m θ)) T e]
  simp only [exists_common_report_iff_add _ _ (hr _) (hr _)]

/-- Affine readings of a scalar level with known loadings and offsets. -/
def readings (a b : I → ℝ) (x : ℝ) : I → ℝ := fun i ↦ a i * x + b i

/-- A row resolves any two levels more than `d` apart. An uninformative row with
zero loading never counts, even when its radius is zero. -/
def resolvingRows (a r : I → ℝ) (d : ℝ) : Finset I :=
  Finset.univ.filter fun i ↦ a i ≠ 0 ∧ 2 * r i ≤ d * |a i|

omit [Fintype I] in
private theorem reading_gap (a b : I → ℝ) (x z : ℝ) (i : I) :
    |readings a b x i - readings a b z i| = |x - z| * |a i| := by
  unfold readings
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, mul_comm]

/-- Finiteness lets us increase the diameter strictly without losing any row that
fails to resolve it. This is the step needed for necessity at a closed threshold. -/
private theorem increase_diameter (a r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (d : ℝ)
    (s : Finset I) : ∃ t > d, ∀ i ∈ s, i ∉ resolvingRows a r d → t * |a i| ≤ 2 * r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨d + 1, by linarith, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨t, ht, hs⟩ := ih
    have hi : ∃ u > d, i ∉ resolvingRows a r d → u * |a i| ≤ 2 * r i := by
      by_cases h : i ∈ resolvingRows a r d
      · exact ⟨t, ht, fun hn ↦ (hn h).elim⟩
      by_cases ha : a i = 0
      · exact ⟨t, ht, fun _ ↦ by rw [ha, abs_zero, mul_zero]; linarith [hr i]⟩
      have hp := abs_pos.mpr ha
      have hn : d * |a i| < 2 * r i := lt_of_not_ge fun hle ↦
        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hle⟩)
      exact ⟨_, (lt_div_iff₀ hp).mpr hn, fun _ ↦ (div_mul_cancel₀ _ hp.ne').le⟩
    obtain ⟨u, hu, hi⟩ := hi
    refine ⟨min t u, lt_min ht hu, ?_⟩
    intro j hj hn
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (hi hn)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hs j hjs hn)

private theorem affine_gap_iff (a b r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (∀ x z, (violations (fun i ↦ r i + r i) (readings a b x) (readings a b z)).card ≤ n →
      |x - z| ≤ d) ↔ n < (resolvingRows a r d).card := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨t, ht, hs⟩ := increase_diameter a r hr d Finset.univ
    have sub : violations (fun i ↦ r i + r i) (readings a b t) (readings a b 0) ⊆
        resolvingRows a r d := by
      intro i hi
      have hg : r i + r i < |readings a b t i - readings a b 0 i| := (Finset.mem_filter.mp hi).2
      rw [reading_gap, sub_zero, abs_of_nonneg (hd.trans ht.le)] at hg
      by_contra hn
      linarith [hs i (Finset.mem_univ i) hn]
    have bound := h t 0 ((Finset.card_le_card sub).trans hc)
    rw [sub_zero, abs_of_nonneg (hd.trans ht.le)] at bound
    exact ht.not_ge bound
  · intro hc x z h
    by_contra! hgap
    have sub : resolvingRows a r d ⊆
        violations (fun i ↦ r i + r i) (readings a b x) (readings a b z) := by
      intro i hi
      obtain ⟨_, ha, hr'⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [reading_gap]
      change r i + r i < _
      rw [← two_mul]
      exact hr'.trans_lt (mul_lt_mul_of_pos_right hgap (abs_pos.mpr ha))
    exact hc.not_ge ((Finset.card_le_card sub).trans h)

/-- One estimator must work without knowing which budget applies. Each pair of
budgets imposes a cross-condition, including the diagonal single-budget tests. -/
theorem exists_adaptive_affine_iff (a b r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (k : B → ℕ) (e : B → ℝ) (he : ∀ u, 0 ≤ e u) :
    (∃ g : (I → ℝ) → ℝ, ∀ u x y, Admissible r (k u) (readings a b x) y →
      |g y - x| ≤ e u) ↔
      ∀ u v, k u + k v < (resolvingRows a r (e u + e v)).card := by
  have h := exists_robust_estimator_iff (fun p : B × ℝ ↦ readings a b p.2)
    (fun _ ↦ r) (fun _ ↦ hr) (fun p ↦ k p.1) Prod.snd (fun p ↦ e p.1)
  constructor
  · rintro ⟨g, hg⟩ u v
    apply (affine_gap_iff a b r hr _ _ (add_nonneg (he u) (he v))).mp
    exact fun x z ↦ h.mp ⟨g, fun p ↦ hg p.1 p.2⟩ (u, x) (v, z)
  · intro hc
    obtain ⟨g, hg⟩ := h.mpr fun p q ↦
      (affine_gap_iff a b r hr _ _ (add_nonneg (he p.1) (he q.1))).mpr
        (hc p.1 q.1) p.2 q.2
    exact ⟨g, fun u x ↦ hg (u, x)⟩

/-- With a known failure budget `k`, a uniform error `ε` is attainable exactly when
at least `2*k+1` informative rows have calibrated error at most `ε`. -/
theorem exists_affine_iff (a b r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∃ g : (I → ℝ) → ℝ, ∀ x y, Admissible r k (readings a b x) y → |g y - x| ≤ ε) ↔
      2 * k < (resolvingRows a r (2 * ε)).card := by
  simpa only [forall_const, two_mul] using
    (exists_adaptive_affine_iff a b r hr (fun _ : Unit ↦ k) (fun _ ↦ ε) (fun _ ↦ hε))

end MathEconLib.ForMathlib.RobustRecovery
