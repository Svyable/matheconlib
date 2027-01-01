/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.DirectedEstimator

/-!
# Directed adjustment when some reports may be corrupted

A statistical agency must publish one estimate for each received report.
The admissible reports can depend on the underlying model. For panels with
hidden failures we eliminate the quantifiers over corrupted data entirely.
It suffices to price changes in coordinates reliable in both scenarios.
-/

@[expose] public section

namespace MathEconLib.Identification

variable {X Z : Type*} {M : Set X} {T : X → ℝ} {c : Z → Z → ℝ}

/-- Lift the directed criterion to set-valued reporting, allowing missing models. -/
theorem exists_contaminated_estimator_iff (R : X → Z → Prop)
    (hne : ∃ x ∈ M, ∃ z, R x z) (hc : ∀ p, c p p = 0)
    (ht : ∀ p q r, c p r ≤ c p q + c q r) (e : X → ℝ) :
    (∃ f : Z → ℝ, (∀ p q, f q - f p ≤ c p q) ∧
      ∀ x ∈ M, ∀ z, R x z → |f z - T x| ≤ e x) ↔
      ∀ x ∈ M, ∀ y ∈ M, ∀ p q, R x p → R y q →
        T y - T x ≤ e x + c p q + e y := by
  let A : Set (X × Z) := {u | u.1 ∈ M ∧ R u.1 u.2}
  obtain ⟨x, hx, z, hz⟩ := hne
  have hA : A.Nonempty := ⟨(x, z), hx, hz⟩
  have h := exists_directed_estimator_iff (O := Prod.snd) (T := fun u : X × Z => T u.1)
    hA hc ht (fun u => e u.1)
  constructor
  · rintro ⟨f, hf, he⟩ a ha b hb p q hp hq
    exact h.mp ⟨f, hf, fun u hu => he _ hu.1 _ hu.2⟩ (a, p) ⟨ha, hp⟩ (b, q) ⟨hb, hq⟩
  · intro H
    obtain ⟨f, hf, he⟩ := h.mpr (fun u hu v hv => H _ hu.1 _ hv.1 _ _ hu.2 hv.2)
    exact ⟨f, hf, fun a ha p hp => he (a, p) ⟨ha, hp⟩⟩

variable {I V S : Type*} [Nonempty S] {k : (I → V) → (I → V) → ℝ}

/-- With truthful readings on a hidden set, only changes on the intersection
of two such sets are unavoidable. The cost must weakly decrease when some
changes are replaced by agreement at any common value. This includes
nonnegative weighted counts of changed entries. -/
theorem exists_panel_estimator_iff (O : X → I → V) (good : S → I → Prop)
    [∀ s i, Decidable (good s i)] (hM : M.Nonempty)
    (hc : ∀ p, k p p = 0) (ht : ∀ p q r, k p r ≤ k p q + k q r)
    (hm : ∀ p q u v : I → V, (∀ i, p i = q i ∨ (p i = u i ∧ q i = v i)) → k p q ≤ k u v)
    (e : X → ℝ) :
    (∃ f : (I → V) → ℝ, (∀ p q, f q - f p ≤ k p q) ∧
      ∀ x ∈ M, ∀ z, (∃ s, ∀ i, good s i → z i = O x i) → |f z - T x| ≤ e x) ↔
      ∀ x ∈ M, ∀ y ∈ M, ∀ s t,
        T y - T x ≤ e x + k (fun i => if good s i then O x i else O y i)
          (fun i => if good s i ∧ good t i then O y i else
            if good s i then O x i else O y i) + e y := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨s₀⟩ := ‹Nonempty S›
  rw [exists_contaminated_estimator_iff
    (fun x (z : I → V) => ∃ s, ∀ i, good s i → z i = O x i)
    ⟨a, ha, O a, s₀, fun _ _ => rfl⟩ hc ht]
  constructor
  · intro H x hx y hy s t
    apply H x hx y hy
    · exact ⟨s, fun i hi => ite_eq_left hi⟩
    · refine ⟨t, fun i hi => ?_⟩
      by_cases h : good s i <;> simp [h, hi]
  · rintro H x hx y hy p q ⟨s, hs⟩ ⟨t, ht'⟩
    apply (H x hx y hy s t).trans
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    apply hm
    intro i
    by_cases h : good s i ∧ good t i
    · right
      rw [ite_eq_left h.1, ite_eq_left h]
      exact ⟨(hs i h.1).symm, (ht' i h.2).symm⟩
    · left
      rw [ite_eq_right h]

end MathEconLib.Identification
