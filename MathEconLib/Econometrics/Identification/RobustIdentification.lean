/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# How many extra reports make a scalar estimate reliable?

A statistician observes `O m`. An informed source can additionally send one of `n + 1` messages.
The estimate must lie within `r m` of the target `T m` for every admissible model. The exact
obstruction consists of `n + 2` models with identical observations whose acceptable intervals
are successively disjoint. Touching intervals can share a message. The model class can be
infinite and no probability, compactness or measurability assumptions are needed.

The proof removes the minimal elements of the interval order on each observation fiber.
A supremum supplies a common estimate even when no interval has a least right endpoint.
The encoder may depend on the model. This does not ensure feasibility by a prescribed survey.

The related `AgriLib.Risk.minimum_report` treats finite models and common widths. See
`Svyable/AgriLib`, `AgriLib/ReportCover.lean` at `a59d521eb3cd43d3bcb83399ee1758bb0ac3078b`.
The constant-width, one-report case is also related to
`FormalChem.Foundations.WorstCaseRecovery.mem_recoveryError_iff` at
`6029b57fc7e42eb180d53476cecc911c203ceb92`.
-/

public section

namespace MathEconLib.Identification

variable {Model Obs : Type*}

/-- A model-dependent error guarantee exists exactly when observationally equivalent
models permit a common estimate. -/
theorem exists_estimator_iff (M : Set Model) (O : Model → Obs) (T r : Model → ℝ) :
    (∃ g : Obs → ℝ, ∀ x ∈ M, |g (O x) - T x| ≤ r x) ↔
      ∀ x ∈ M, ∀ y ∈ M, O x = O y → |T x - T y| ≤ r x + r y := by
  constructor
  · rintro ⟨g, hg⟩ x hx y hy hxy
    have h₁ := abs_le.mp (hg x hx)
    rw [hxy] at h₁
    have h₂ := abs_le.mp (hg y hy)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let S (p : Obs) : Set ℝ := {a | ∃ x ∈ M, O x = p ∧ T x - r x = a}
    refine ⟨fun p => sSup (S p), fun x hx => ?_⟩
    have hmem : T x - r x ∈ S (O x) := ⟨x, hx, rfl, rfl⟩
    have hub : T x + r x ∈ upperBounds (S (O x)) := by
      rintro _ ⟨y, hy, hxy, rfl⟩
      linarith [(abs_le.mp (h y hy x hx hxy)).2]
    have hlo := le_csSup (show BddAbove (S (O x)) from ⟨_, hub⟩) hmem
    have hhi := csSup_le (show (S (O x)).Nonempty from ⟨_, hmem⟩) hub
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_estimator_of_no_gap (M : Set Model) (O : Model → Obs) (T r : Model → ℝ)
    (h : ∀ x ∈ M, ∀ y ∈ M, O x = O y → T y - r y ≤ T x + r x) :
    ∃ g : Obs → ℝ, ∀ x ∈ M, |g (O x) - T x| ≤ r x := by
  apply (exists_estimator_iff M O T r).mpr
  intro x hx y hy he
  have h₁ := h x hx y hy he
  have h₂ := h y hy x hx he.symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An informed source can guarantee the specified accuracy with `n + 1` messages iff no
observation fiber contains `n + 2` strictly separated acceptable intervals. -/
theorem exists_refined_estimator_iff (M : Set Model) (O : Model → Obs) (T r : Model → ℝ)
    (hr : ∀ x ∈ M, 0 ≤ r x) (n : ℕ) :
    (∃ (q : Model → Fin (n + 1)) (g : Obs → Fin (n + 1) → ℝ),
      ∀ x ∈ M, |g (O x) (q x) - T x| ≤ r x) ↔
      ∀ (p : Obs) (m : Fin (n + 2) → Model), (∀ i, m i ∈ M ∧ O (m i) = p) →
        ¬ ∀ i j, i < j → T (m i) + r (m i) < T (m j) - r (m j) := by
  classical
  constructor
  · rintro ⟨q, g, hg⟩ p m hm hsep
    have hfit (i) : |g p (q (m i)) - T (m i)| ≤ r (m i) := by
      rw [← (hm i).2]
      exact hg _ (hm i).1
    have hne (i j) (hij : i < j) : q (m i) ≠ q (m j) := by
      intro he
      have hi := abs_le.mp (hfit i)
      rw [he] at hi
      linarith [(abs_le.mp (hfit j)).1, hsep i j hij]
    have hinj : Function.Injective (fun i => q (m i)) := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact (hne i j h he).elim
      · exact h
      · exact (hne j i h he.symm).elim
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  · induction n generalizing M with
    | zero =>
      intro h
      obtain ⟨g, hg⟩ := exists_estimator_of_no_gap M O T r (by
        intro x hx y hy he
        apply le_of_not_gt
        intro hlt
        apply h (O y) (fun i => if i = 0 then x else y)
        · intro i
          split
          · exact ⟨hx, he⟩
          · exact ⟨hy, rfl⟩
        · intro i j hij
          have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
          rw [ite_eq_left hi, ite_eq_right hj]
          exact hlt)
      exact ⟨fun _ => 0, fun p _ => g p, hg⟩
    | succ n ih =>
      intro h
      let S := {x | x ∈ M ∧ ∃ y ∈ M, O y = O x ∧ T y + r y < T x - r x}
      obtain ⟨g₀, hg₀⟩ := exists_estimator_of_no_gap (M \ S) O T r (by
        intro x hx y hy he
        exact le_of_not_gt fun hlt => hy.2 ⟨hy.1, x, hx.1, he, hlt⟩)
      obtain ⟨q, g, hg⟩ := ih S (fun x hx => hr x hx.1) (by
        intro p m hm hsep
        obtain ⟨x, hx, he, hlt⟩ := (hm 0).1.2
        apply h p (fun i => Fin.cases (motive := fun _ => Model) x m i)
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hx, he.trans (hm 0).2⟩
          | succ i => exact ⟨(hm i).1.1, (hm i).2⟩
        · intro i j hij
          cases j using Fin.cases with
          | zero => exact (Fin.not_lt_zero i hij).elim
          | succ j =>
            cases i using Fin.cases with
            | zero =>
              simp only [Fin.cases_zero, Fin.cases_succ]
              by_cases hj : j = 0
              · rwa [hj]
              · linarith [hsep 0 j (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj)), hr _ (hm 0).1.1]
            | succ i => exact hsep i j (Fin.succ_lt_succ_iff.mp hij))
      refine ⟨fun x => if x ∈ S then (q x).succ else 0,
        fun p i => Fin.cases (motive := fun _ => ℝ) (g₀ p) (g p) i, ?_⟩
      intro x hx
      by_cases hsx : x ∈ S
      · simpa only [ite_eq_left hsx, Fin.cases_succ] using hg x hsx
      · simpa only [ite_eq_right hsx, Fin.cases_zero] using hg₀ x ⟨hx, hsx⟩

/-- With common tolerance, the finite-message guarantee depends only on the identified sets. -/
theorem exists_refined_estimator_iff_identifiedSet (M : Set Model) (O : Model → Obs)
    (T : Model → ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (∃ (q : Model → Fin (n + 1)) (g : Obs → Fin (n + 1) → ℝ),
      ∀ x ∈ M, |g (O x) (q x) - T x| ≤ r) ↔
      ∀ (p : Obs) (t : Fin (n + 2) → ℝ), (∀ i, t i ∈ identifiedSet M O T p) →
        ¬ ∀ i j, i < j → t i + r < t j - r := by
  rw [exists_refined_estimator_iff M O T (fun _ => r) (fun _ _ => hr) n]
  constructor
  · intro h p t ht
    obtain ⟨m, hm⟩ := Classical.axiomOfChoice fun i => mem_identifiedSet.mp (ht i)
    intro hsep
    apply h p m (fun i => ⟨(hm i).1, (hm i).2.1⟩)
    intro i j hij
    rw [(hm i).2.2, (hm j).2.2]
    exact hsep i j hij
  · intro h p m hm
    exact h p (fun i => T (m i)) fun i =>
      mem_identifiedSet.mpr ⟨m i, (hm i).1, (hm i).2, rfl⟩

/-- For interval-valued identified sets, `n + 1` messages suffice exactly when every fiber
has width at most `2 * (n + 1) * r`. The intervals may be empty, open, or unbounded. -/
theorem exists_refined_estimator_iff_of_ordConnected (M : Set Model) (O : Model → Obs)
    (T : Model → ℝ) (hc : ∀ p, (identifiedSet M O T p).OrdConnected)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (∃ (q : Model → Fin (n + 1)) (g : Obs → Fin (n + 1) → ℝ),
      ∀ x ∈ M, |g (O x) (q x) - T x| ≤ r) ↔
      ∀ p, ∀ a ∈ identifiedSet M O T p, ∀ b ∈ identifiedSet M O T p,
        b - a ≤ 2 * (n + 1 : ℝ) * r := by
  rw [exists_refined_estimator_iff_identifiedSet M O T hr n]
  constructor
  · intro h p a ha b hb
    apply le_of_not_gt
    intro hlt
    let δ := (b - a) / (n + 1 : ℝ)
    have hp : 0 < (n + 1 : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    have hδ : 2 * r < δ := (lt_div_iff₀ hp).mpr (by linarith)
    have hd : 0 ≤ δ := by linarith
    have he : δ * (n + 1 : ℝ) = b - a := div_mul_cancel₀ _ hp.ne'
    let t (i : Fin (n + 2)) := a + δ * (i.val : ℝ)
    have ht (i) : t i ∈ identifiedSet M O T p := by
      have hi : (i.val : ℝ) ≤ n + 1 := by
        rw [← Nat.cast_succ, Nat.cast_le]
        exact i.is_le
      apply (hc p).out' ha hb
      exact ⟨le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg _)),
        by dsimp only [t]; linarith [mul_le_mul_of_nonneg_left hi hd]⟩
    apply h p t ht
    intro i j hij
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by
      rw [← Nat.cast_succ, Nat.cast_le]
      exact hij
    dsimp only [t]
    linarith [mul_le_mul_of_nonneg_left hstep hd]
  · intro h p t ht hsep
    have hstep (k : ℕ) (hk : k < n + 2) : t 0 + 2 * (k : ℝ) * r ≤ t ⟨k, hk⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n + 2 := by omega
        have hs := hsep ⟨k, hk'⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
        rw [Nat.cast_succ]
        linarith [ih hk']
    have hs := hsep ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (Nat.lt_succ_self n)
    linarith [hstep n (by omega), h p _ (ht 0) _ (ht ⟨n + 1, by omega⟩)]

/-- At an observation with identified interval `[a, b]`, the minimum worst-case absolute
error with `n + 1` messages is `(b - a) / (2 * (n + 1))`. In particular a single additional
bit halves the optimal error. The result includes singleton intervals. -/
theorem isLeast_refined_error_of_identifiedSet_eq_Icc (M : Set Model) (O : Model → Obs)
    (T : Model → ℝ) (p : Obs) {a b : ℝ} (hab : a ≤ b)
    (hI : identifiedSet M O T p = Set.Icc a b) (n : ℕ) :
    IsLeast {r : ℝ | ∃ (q : Model → Fin (n + 1)) (g : Fin (n + 1) → ℝ),
      ∀ x ∈ M, O x = p → |g (q x) - T x| ≤ r} ((b - a) / (2 * (n + 1 : ℝ))) := by
  let S := {x | x ∈ M ∧ O x = p}
  let U := fun _ : Model => ()
  have hid (u : Unit) : identifiedSet S U T u = Set.Icc a b := by
    rw [← hI]
    ext t
    simp only [mem_identifiedSet, S, U, Set.mem_ofPred_eq,
      true_and, and_assoc]
  have hc (u) : (identifiedSet S U T u).OrdConnected := by
    rw [hid]
    exact ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩⟩
  have hp : 0 < 2 * (n + 1 : ℝ) :=
    mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  constructor
  · have hr := div_nonneg (sub_nonneg.mpr hab) hp.le
    obtain ⟨q, g, hg⟩ := (exists_refined_estimator_iff_of_ordConnected S U T hc hr n).mpr (by
      intro u x hx y hy
      rw [hid] at hx hy
      rw [mul_div_cancel₀ _ hp.ne']
      exact sub_le_sub hy.2 hx.1)
    exact ⟨q, g (), fun x hx he => hg x ⟨hx, he⟩⟩
  · rintro r ⟨q, g, hg⟩
    have ha : a ∈ identifiedSet S U T () := by rw [hid]; exact ⟨le_rfl, hab⟩
    have hb : b ∈ identifiedSet S U T () := by rw [hid]; exact ⟨hab, le_rfl⟩
    obtain ⟨x, hx, _, _⟩ := mem_identifiedSet.mp ha
    have hr := (abs_nonneg _).trans (hg x hx.1 hx.2)
    have hw := (exists_refined_estimator_iff_of_ordConnected S U T hc hr n).mp
      ⟨q, fun _ => g, fun z hz => hg z hz.1 hz.2⟩ () a ha b hb
    exact (div_le_iff₀ hp).mpr (by rwa [mul_comm r])

end MathEconLib.Identification
