/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Resampling within a public report

A report partitions the states. The reversible operation keeps a table as part of the state.
Discarding the updated table after a uniform draw implements a stochastic kernel. That kernel
forgets the input within each fibre, preserves every public report and fixes precisely the laws
whose masses are constant within fibres.

## Source

Adapted from the anonymous GL(n) release, `constantterm/gln` (Apache-2.0), revision
`9924a353b78b2920c20fdf585ae0e302d6206451`, `ForMathlib/Probability/FibreResampling.lean`,
`Discrete.Table`, `Table.lookUp`, `Table.apply_lookUp` and `Table.bijective_lookUp`.
The finite update is packaged as an equivalence. The distributional results below use MEL
conditioning and finite mixtures directly.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.FibreResampling

open Function

variable {S R : Type*} (r : S → R)

/-- A table specifies one admissible replacement at each state. Entries can repeat. -/
abbrev Table := {f : S → S // ∀ x, r (f x) = r x}

instance : Nonempty (Table r) := ⟨id, fun _ ↦ rfl⟩

section Reversible

variable [Nonempty S] [DecidableEq S]

omit [DecidableEq S] in
private theorem report_rep (x : S) : r (invFun r (r x)) = r x := invFun_eq ⟨x, rfl⟩

/-- Read the entry at `x`, move the representative's entry there and store `x` at the
representative. The order of the two writes matters when the indices coincide. -/
noncomputable def lookUp : S × Table r → S × Table r := fun (x, f) ↦
  (f.1 x, ⟨update (update f.1 x (f.1 (invFun r (r x)))) (invFun r (r x)) x, fun t ↦ by
    simp only [update_apply]
    split_ifs <;> simp [*, f.2, report_rep]⟩)

/-- The output state discloses the same report as the input state. -/
theorem report_lookUp (x : S) (f : Table r) : r (lookUp r (x, f)).1 = r x :=
  f.2 x

/-- Recover the original state from the updated table using only the public report. -/
theorem recover_lookUp (x : S) (f : Table r) :
    (lookUp r (x, f)).2.1 (invFun r (r x)) = x := update_self ..

/-- On the augmented space no information is lost, including the old table entries. -/
theorem bijective_lookUp [Finite S] : Bijective (lookUp r) := by
  refine Finite.injective_iff_bijective.mp ?_
  rintro ⟨x, f⟩ ⟨y, g⟩ h
  obtain ⟨entry : f.1 x = g.1 y, tables⟩ := Prod.ext_iff.mp h
  have sameReport : r x = r y := by rw [← f.2 x, entry, g.2]
  obtain rfl : x = y := by
    rw [← recover_lookUp r x f, tables, sameReport, recover_lookUp]
  have same (t) := congr($(tables).1 t)
  simp only [lookUp, update_apply] at same
  exact Prod.ext rfl (Subtype.ext (funext fun t ↦ by grind only [same t, same x]))

/-- The finite permutation acts on a state **and** a table. -/
noncomputable def lookUpEquiv [Finite S] : Equiv.Perm (S × Table r) :=
  Equiv.ofBijective _ (bijective_lookUp r)

end Reversible

section Kernel

variable [Fintype S] [Nonempty S] [DecidableEq R]

/-- Every realized report has positive probability under the uniform reference law. -/
theorem fibre_pos (x : S) :
    0 < (uniform : FinDist S).probEvent {y | r y = r x} := by
  rw [probEvent_uniform]
  have h : 0 < (Finset.univ.filter (fun y ↦ r y = r x)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr Fintype.card_pos)

/-- The conditional uniform law on the input's report fibre. Even a state with zero
prior probability has a well-defined row, since the conditioning law is uniform. -/
noncomputable def kernel (x : S) : FinDist S :=
  (uniform : FinDist S).conditionalOn {y | r y = r x} (fibre_pos r x)

/-- Every state in the fibre receives one equal share, and all other masses vanish. -/
theorem kernel_apply (x y : S) :
    kernel r x y =
      if r y = r x then ((Finset.univ.filter fun z ↦ r z = r x).card : ℝ)⁻¹ else 0 := by
  have hc : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [kernel, conditionalOn_apply, condProb_eq_ite]
  simp only [fibre_pos, and_true, Set.mem_ofPred_eq, uniform_apply]
  simp only [probEvent_uniform, Set.mem_ofPred_eq]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm, inv_mul_cancel₀ hc,
    mul_one]

/-- Positive probability is equivalent to agreement of public reports. -/
theorem kernel_pos_iff (x y : S) : 0 < kernel r x y ↔ r y = r x := by
  rw [kernel, conditionalOn_apply, condProb_eq_ite]
  simp only [fibre_pos, and_true, Set.mem_ofPred_eq, uniform_apply]
  split
  next h =>
    exact iff_of_true (div_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (fibre_pos r x)) h
  next h => exact iff_of_false (lt_irrefl _) h

/-- An observer of the new state cannot distinguish inputs with the same report. -/
theorem kernel_eq_of_report_eq {x y : S} (h : r x = r y) : kernel r x = kernel r y := by
  apply FinDist.ext
  intro z
  simp only [pmf_eq_coe, kernel_apply, h]

/-- Transitions across a fibre have the same probability in both directions. -/
theorem kernel_symmetric (x y : S) : kernel r x y = kernel r y x := by
  by_cases h : r x = r y
  · simp [kernel_apply, h]
  · simp [kernel_apply, h, Ne.symm h]

omit [Nonempty S] [DecidableEq R] in
/-- Mixing over one fibre leaves any channel constant on that fibre unchanged. -/
private theorem mix_of_supported {B : Type*} [Fintype B] {x : S} (d : FinDist S)
    (hd : ∀ y, 0 < d y → r y = r x) (k : S → FinDist B)
    (hk : ∀ y, r y = r x → k y = k x) : finMixture d k = k x := by
  apply FinDist.ext
  intro b
  rw [finMixture_pmf]
  calc
    _ = ∑ y, d.pmf y * (k x).pmf b := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases (d.nonneg y).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hk y (hd y h)]
    _ = _ := by rw [← Finset.sum_mul, d.sum_one, one_mul]

/-- Applying the uniform resampling kernel twice is the same as applying it once. -/
theorem kernel_idempotent (x : S) : finMixture (kernel r x) (kernel r) = kernel r x :=
  mix_of_supported r _ (fun y ↦ (kernel_pos_iff r x y).mp) _ fun _ ↦ kernel_eq_of_report_eq r

/-- A single step makes masses constant within each fibre, including null fibres. -/
theorem resampled_eq_of_report_eq (d : FinDist S) {x y : S} (h : r x = r y) :
    finMixture d (kernel r) x = finMixture d (kernel r) y := by
  change (finMixture d (kernel r)).pmf x = (finMixture d (kernel r)).pmf y
  rw [finMixture_pmf, finMixture_pmf]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pmf_eq_coe (kernel r z) x, pmf_eq_coe (kernel r z) y,
    kernel_symmetric r z x, kernel_symmetric r z y, kernel_eq_of_report_eq r h]

/-- The invariant laws are precisely those with equal masses within each report fibre.
Different fibres need not have the same total mass. -/
theorem invariant_iff (d : FinDist S) :
    finMixture d (kernel r) = d ↔ ∀ x y, r x = r y → d x = d y := by
  constructor
  · intro h x y hxy
    simpa only [h] using resampled_eq_of_report_eq r d hxy
  · intro hd
    apply FinDist.ext
    intro y
    rw [finMixture_pmf]
    calc
      _ = ∑ x, d.pmf y * (kernel r y).pmf x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [pmf_eq_coe, kernel_symmetric r x y]
        rcases ((kernel r y).nonneg x).eq_or_lt with h | h
        · simp only [pmf_eq_coe] at h
          rw [← h, mul_zero, mul_zero]
        · rw [hd x y ((kernel_pos_iff r y x).mp h)]
      _ = _ := by rw [← Finset.mul_sum, sum_one, mul_one]

/-- The uniform law is invariant without any equal-fibre-size hypothesis. -/
theorem uniform_invariant :
    finMixture (uniform : FinDist S) (kernel r) = uniform :=
  (invariant_iff r _).mpr fun _ _ _ ↦ rfl

/-- A downstream randomized disclosure survives for every prior exactly when its law
depends only on the public report. Point masses suffice to test the converse. -/
theorem disclosure_iff {B : Type*} [Fintype B] (q : S → FinDist B) :
    (∀ d, finMixture (finMixture d (kernel r)) q = finMixture d q) ↔
      ∀ x y, r x = r y → q x = q y := by
  classical
  constructor
  · intro h x y hxy
    have step (z : S) : finMixture (kernel r z) q = q z := by
      simpa only [finMixture_pure_left] using h (FinDist.pure z)
    rw [← step x, ← step y, kernel_eq_of_report_eq r hxy]
  · intro h d
    rw [finMixture_assoc]
    exact congrArg (finMixture d) (funext fun x ↦
      mix_of_supported r _ (fun y ↦ (kernel_pos_iff r x y).mp) q fun y ↦ h y x)

/-- The marginal law of the report survives resampling under every input law. -/
theorem report_preserved [Fintype R] (d : FinDist S) :
    finMixture (finMixture d (kernel r)) (fun x ↦ FinDist.pure (r x)) =
      finMixture d (fun x ↦ FinDist.pure (r x)) :=
  (disclosure_iff r _).mpr (fun _ _ h ↦ congrArg FinDist.pure h) d

/-- A singleton report fibre leaves its unique member untouched. -/
theorem kernel_singleton [DecidableEq S] (x : S) (h : ∀ y, r y = r x → y = x) :
    kernel r x = FinDist.pure x := by
  rw [← finMixture_pure_right (kernel r x)]
  exact mix_of_supported r _ (fun y ↦ (kernel_pos_iff r x y).mp) _ fun y hy ↦
    congrArg FinDist.pure (h y hy)

/-! ### From the reversible update to conditional sampling -/

variable [DecidableEq S]

/-- Reindex the joint sum by the permutation. In the inverse direction the original
state is read from the representative's entry, so only the report of `y` matters. -/
private theorem lookUp_mass (x y : S) :
    finMixture (uniform : FinDist (Table r)) (fun f ↦ FinDist.pure (lookUpEquiv r (x, f)).1) y =
      ∑ g : Table r, if g.1 (invFun r (r y)) = x then (uniform : FinDist (Table r)) g else 0 := by
  let w := (Fintype.card (Table r) : ℝ)⁻¹
  let a : S × Table r → ℝ := fun p ↦
    if p.2.1 (invFun r (r p.1)) = x then w else 0
  let b : S × Table r → ℝ := fun p ↦ if p.1 = y then a p else 0
  have ha (z : S) (f : Table r) :
      a (lookUpEquiv r (z, f)) = if z = x then w else 0 := by
    change (if (lookUp r (z, f)).2.1 (invFun r (r (lookUp r (z, f)).1)) = x then w else 0) = _
    rw [report_lookUp r z f, recover_lookUp r z f]
  have hb (z : S) (f : Table r) : b (lookUpEquiv r (z, f)) =
      if z = x then w * (FinDist.pure (lookUpEquiv r (z, f)).1 : FinDist S) y else 0 := by
    simp only [b, ha, pure_apply]
    split_ifs <;> simp
  calc
    _ = ∑ p : S × Table r, b (lookUpEquiv r p) := by
      rw [Fintype.sum_prod_type]
      simp only [hb, ← Finset.ite_sum_zero, Fintype.sum_ite_eq']
      rfl
    _ = ∑ p : S × Table r, b p := Equiv.sum_comp (lookUpEquiv r) b
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp [b, a, w]

/-- Draw a uniform table, perform the reversible update and discard the table.
The resulting law is exactly the uniform law conditioned on the public report. -/
theorem uniform_lookUp_eq_kernel (x : S) :
    finMixture (uniform : FinDist (Table r)) (fun f ↦ FinDist.pure (lookUpEquiv r (x, f)).1) =
      kernel r x := by
  let d := finMixture (uniform : FinDist (Table r)) (fun f ↦ FinDist.pure (lookUpEquiv r (x, f)).1)
  have hd (y : S) : d y = ∑ g : Table r,
      if g.1 (invFun r (r y)) = x then (uniform : FinDist (Table r)) g else 0 :=
    lookUp_mass r x y
  have hfix : finMixture d (kernel r) = d := by
    refine (invariant_iff r d).mpr fun y z h ↦ ?_
    rw [hd, hd, h]
  have hs (y : S) (hy : 0 < d y) : r y = r x := by
    by_contra h
    have hz : d y = 0 := by
      rw [hd]
      apply Finset.sum_eq_zero
      intro g _
      refine ite_eq_right fun he ↦ h ?_
      rw [← he, g.2, report_rep r y]
    exact hy.ne' hz
  exact hfix.symm.trans (mix_of_supported r d hs _ fun _ ↦ kernel_eq_of_report_eq r)

end Kernel

end MathEconLib.Probability.FinDist.FibreResampling
