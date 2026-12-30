/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.FibreResampling

/-!
# Which disclosures survive anonymization?

Two agencies receive deterministic messages about a record. A curator publishes a report
and replaces the record by a uniform draw consistent with it. The joint law received by the
agencies survives for every population exactly when the report determines both messages.
For example, a benefits office may need an eligibility bit and a payment office a rate band.
Publishing the pair permits anonymizing an additional identifier. Publishing eligibility
alone can change the rate band.
-/

@[expose] public section

namespace MathEconLib.Examples.SharedDisclosure

open MathEconLib.Probability FinDist FinDist.FibreResampling

variable {S R A B : Type*} [Fintype S] [Nonempty S] [DecidableEq R]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Exactly the joint messages determined by the public report survive for every prior. -/
theorem shared_disclosure_iff (r : S → R) (a : S → A) (b : S → B) :
    (∀ d, finMixture (finMixture d (kernel r)) (fun s ↦ FinDist.pure (a s, b s)) =
      finMixture d (fun s ↦ FinDist.pure (a s, b s))) ↔
      ∀ x y, r x = r y → a x = a y ∧ b x = b y := by
  rw [disclosure_iff]
  constructor
  · intro h x y hxy
    have he := congrArg (fun d : FinDist (A × B) ↦ d (a y, b y)) (h x y hxy)
    simpa [Prod.mk.injEq] using he
  · intro h x y hxy
    exact congrArg FinDist.pure (Prod.ext (h x y hxy).1 (h x y hxy).2)

/-- For records (eligible, band, identifier), releasing the two required bits keeps their
joint law and makes the output law independent of the old identifier within each cell. -/
theorem pooled_release (d : FinDist (Bool × Bool × Bool)) :
    let r := fun s : Bool × Bool × Bool ↦ (s.1, s.2.1)
    finMixture (finMixture d (kernel r)) (fun s ↦ FinDist.pure (r s)) =
        finMixture d (fun s ↦ FinDist.pure (r s)) ∧
      ∀ e b, kernel r (e, b, false) = kernel r (e, b, true) := by
  intro r
  exact ⟨report_preserved r d, fun _ _ ↦ kernel_eq_of_report_eq r rfl⟩

/-- Omitting the rate band fails the universal guarantee, even with only binary fields. -/
theorem eligibility_alone_insufficient :
    ¬ ∀ d : FinDist (Bool × Bool × Bool),
      finMixture (finMixture d (kernel Prod.fst)) (fun s ↦ FinDist.pure (s.1, s.2.1)) =
        finMixture d (fun s ↦ FinDist.pure (s.1, s.2.1)) := by
  intro h
  have hh := (shared_disclosure_iff (S := Bool × Bool × Bool) Prod.fst Prod.fst
    (fun s ↦ s.2.1)).mp h (true, true, false) (true, false, false) rfl
  exact Bool.false_ne_true hh.2.symm

/-- On two states with a constant report, the full-support law (3/4, 1/4) is changed
to (1/2, 1/2). Reversibility on the augmented space cannot prevent this loss. -/
theorem nonuniform_two_states :
    let d := mixture ⟨3 / 4, by norm_num⟩
      (FinDist.pure true) (FinDist.pure false)
    let k := kernel (fun _ : Bool ↦ ())
    finMixture d k = uniform ∧ finMixture d k ≠ d := by
  intro d k
  have hmass : d.pmf true = 3 / 4 ∧ d.pmf false = 1 / 4 := by
    norm_num [d, ← pmf_eq_coe, mixture_pmf, pure_pmf]
  constructor
  · apply FinDist.ext
    intro y
    have hrow (x : Bool) : (k x).pmf y = (uniform : FinDist Bool).pmf y := by
      simp [pmf_eq_coe, k, kernel_apply]
    simp only [finMixture_pmf, hrow, ← Finset.sum_mul, sum_one, one_mul]
  · intro h
    have he : d.pmf true = d.pmf false :=
      (invariant_iff (fun _ : Bool ↦ ()) d).mp h true false rfl
    rw [hmass.1, hmass.2] at he
    norm_num at he

end MathEconLib.Examples.SharedDisclosure
