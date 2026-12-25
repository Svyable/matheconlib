/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.KullbackLeiblerChainRule
public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shannon entropy of finite distributions: the entropy Bellman step and lossless coarsening

For a finite distribution `d`, `FinDist.shannon d = ∑ a, -d(a) log d(a)` is its Shannon entropy.
This file proves three facts that entropy arguments for sum–difference bounds and dynamic
programming both rest on.

* **The entropy Bellman step.** For a first-stage law `μ` and a kernel `κ`, the entropy of the
  two-stage law is the first-stage entropy plus the `μ`-expected second-stage entropy. This is the
  entropy twin of the divergence chain rule `FinDist.klDivReal_compProd`: path entropy accumulates
  like a Markov reward whose per-state value is the entropy of the next step.
* **Lossless coarsening criterion.** Pushing a law forward never raises its entropy, and keeps it
  exactly when the map is injective on the support. Any two charged outcomes with the same image
  give a strict drop.
* **The difference criterion.** For a law on pairs in a finite abelian group, `H(X − Y) = H(X, Y)`
  holds exactly when `X − Y` determines the pair on the support.

The difference criterion pins down the role of the difference-injectivity hypothesis in
T. Hoogendijk's four-slope Katz–Tao package (Palomar entry `PALOMAR-2026-12-25-000012`,
`TomaszHoogendijk/palomar-proofs` at commit `ed6bd12`, Apache-2.0). There the entropy inequality
`224 H(X − Y) ≤ 108 H(X) + 116 H(Y) + 109 H(X + Y) + 58 H(X + 2Y)` is proved for
difference-injective pairs, through `H(X, Y) = H(X − Y)`, while the set bound
`|A −_E B| ≤ max(|A|, |B|, |A +_E B|, |A +_E 2B|)^(391/224)` carries no such hypothesis, because
the uniform law on one pair per difference is difference-injective. The criterion here says that
the hypothesis is exactly the condition that the difference loses no information, and
`FinDist.diff_entropy_drop_fin_two` shows a law where it fails.

## Main definitions

* `FinDist.shannon`: Shannon entropy in nats.
* `FinDist.DiffLossless`: The difference of a pair determines the pair on the support.

## Main statements

* `FinDist.shannon_compProd`: The entropy Bellman step.
* `FinDist.shannon_le_log_card`: Entropy is at most the log of the number of outcomes.
* `FinDist.shannon_map_le`: Coarsening never raises entropy.
* `FinDist.shannon_map_lt_of_merge`: Merging two charged outcomes strictly lowers entropy.
* `FinDist.shannon_map_eq_iff_injOn`: Lossless coarsening criterion, exact.
* `FinDist.shannon_diff_eq_iff`: The difference criterion.

## Labels

Classical. Shannon (1948). The chain rule is Cover–Thomas (2006, Theorem 2.2.1); entropy of
a function of a random variable is Cover–Thomas (2006, Problem 2.4); the log-cardinality bound
is Jensen's inequality for the concave map `x ↦ -x log x`. The use of a difference decoder to
identify `H(X, Y)` with `H(X − Y)` follows Katz–Tao (1999) and the Hoogendijk package above. No
novelty is claimed for the individual facts; the difference criterion states the exact role of
the hypothesis.

## References

* C. E. Shannon, A mathematical theory of communication, *Bell Syst. Tech. J.* 27 (1948).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.
* N. H. Katz and T. Tao, Bounds on arithmetic projections, and applications to the Kakeya
  conjecture, *Math. Res. Lett.* 6 (1999).

## Tags

Shannon entropy, chain rule, Bellman, coarsening, sufficiency, sum–difference, Katz–Tao
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability

namespace FinDist

/-! ### Superadditivity of `x log x` -/

/-- Merging two masses never raises `-x log x` above the sum of the parts. -/
lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha' (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb' (by linarith)
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  simp only [Real.negMulLog]
  nlinarith

/-- Merging two positive masses strictly lowers `-x log x` below the sum of the parts. -/
lemma negMulLog_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a + b) < Real.negMulLog a + Real.negMulLog b := by
  have h1 : Real.log a < Real.log (a + b) := Real.log_lt_log ha (by linarith)
  have h2 : Real.log b < Real.log (a + b) := Real.log_lt_log hb (by linarith)
  have h1' := mul_lt_mul_of_pos_left h1 ha
  have h2' := mul_lt_mul_of_pos_left h2 hb
  simp only [Real.negMulLog]
  nlinarith

/-- Merging finitely many masses never raises `-x log x` above the sum of the parts. -/
lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h3 := negMulLog_add_le h1 (Finset.sum_nonneg h2)
    have h4 := ih h2
    linarith

/-! ### Shannon entropy -/

section Entropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats, `∑ a, -d(a) log d(a)`. -/
noncomputable def shannon (d : FinDist α) : ℝ :=
  ∑ a, Real.negMulLog (d.pmf a)

/-- Entropy is nonnegative. -/
lemma shannon_nonneg (d : FinDist α) : 0 ≤ shannon d :=
  Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg (d.nonneg a) (d.pmf_le_one a)

/-- Entropy is the sum over the support. -/
lemma shannon_eq_sum_support (d : FinDist α) :
    shannon d = ∑ a ∈ d.support, Real.negMulLog (d.pmf a) := by
  unfold shannon
  refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
  rw [(not_mem_support d).1 ha, Real.negMulLog_zero]

/-- **The entropy Bellman step.** The entropy of the two-stage law of `a ∼ μ`, `b ∼ κ a` is the
first-stage entropy plus the `μ`-expected second-stage entropy. -/
theorem shannon_compProd (μ : FinDist α) (κ : α → FinDist β) :
    shannon (compProd μ κ) = shannon μ + μ.expect fun a ↦ shannon (κ a) := by
  unfold shannon
  rw [expect_eq_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ b, (κ a).pmf b * Real.negMulLog (μ.pmf a) = Real.negMulLog (μ.pmf a) := by
    rw [← Finset.sum_mul, (κ a).sum_one, one_mul]
  have h2 : ∑ b, μ.pmf a * Real.negMulLog ((κ a).pmf b) =
      μ.pmf a * ∑ b, Real.negMulLog ((κ a).pmf b) :=
    (Finset.mul_sum _ _ _).symm
  simp only [compProd_pmf, Real.negMulLog_mul, Finset.sum_add_distrib, smul_eq_mul]
  rw [h1, h2]

/-- **Log-cardinality bound.** Entropy is at most the log of the number of outcomes. -/
theorem shannon_le_log_card (d : FinDist α) : shannon d ≤ Real.log (Fintype.card α) := by
  obtain ⟨a0, -⟩ := d.exists_pmf_pos
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a0⟩
  have hw : ∑ _a : α, (1 / (Fintype.card α : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne']
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ ↦ 1 / (Fintype.card α : ℝ)) (p := fun a ↦ d.pmf a)
    (fun _ _ ↦ by positivity) hw (fun a _ ↦ Set.mem_Ici.2 (d.nonneg a))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, d.sum_one, mul_one] at hJ
  have hnl : Real.negMulLog (1 / (Fintype.card α : ℝ)) =
      1 / (Fintype.card α : ℝ) * Real.log (Fintype.card α) := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hnl] at hJ
  exact le_of_mul_le_mul_left hJ (one_div_pos.2 hn)

end Entropy

/-! ### Coarsening -/

section Coarsening

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- **Coarsening never raises entropy.** -/
theorem shannon_map_le (d : FinDist α) (f : α → β) : shannon (d.map f) ≤ shannon d := by
  unfold shannon
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ Real.negMulLog (d.pmf a))]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  simp only [pmf_eq_coe, map_apply]
  exact negMulLog_sum_le _ _ fun a _ ↦ d.nonneg a

/-- An outcome outside the image of the support gets no mass. -/
lemma map_apply_eq_zero_of_not_mem_image (d : FinDist α) (f : α → β) {b : β}
    (hb : b ∉ d.support.image f) : d.map f b = 0 := by
  rw [map_apply]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hfa : f a = b := (Finset.mem_filter.1 ha).2
  by_contra h
  have ha' : a ∈ d.support :=
    (mem_support d).2 (lt_of_le_of_ne (d.nonneg a) fun h0 ↦ h h0.symm)
  exact hb (Finset.mem_image.2 ⟨a, ha', hfa⟩)

/-- If `f` is injective on the support, the image of a charged outcome carries exactly its
mass. -/
lemma map_apply_self_of_injOn (d : FinDist α) (f : α → β) (hf : Set.InjOn f d.support)
    {a : α} (ha : a ∈ d.support) : d.map f (f a) = d a := by
  rw [map_apply]
  refine Finset.sum_eq_single_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩) ?_
  intro a' ha' hne
  have hfa : f a' = f a := (Finset.mem_filter.1 ha').2
  by_contra h
  have ha'' : a' ∈ d.support :=
    (mem_support d).2 (lt_of_le_of_ne (d.nonneg a') fun h0 ↦ h h0.symm)
  exact hne (hf ha'' ha hfa)

/-- **Lossless relabeling.** A map injective on the support keeps the entropy. -/
theorem shannon_map_of_injOn (d : FinDist α) (f : α → β) (hf : Set.InjOn f d.support) :
    shannon (d.map f) = shannon d := by
  have hM : shannon (d.map f) = ∑ b ∈ d.support.image f, Real.negMulLog ((d.map f).pmf b) := by
    unfold shannon
    refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
    rw [pmf_eq_coe, map_apply_eq_zero_of_not_mem_image d f hb, Real.negMulLog_zero]
  rw [hM, shannon_eq_sum_support, Finset.sum_image hf]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [pmf_eq_coe]
  rw [map_apply_self_of_injOn d f hf ha]

/-- **Merging two charged outcomes strictly lowers entropy.** -/
theorem shannon_map_lt_of_merge (d : FinDist α) (f : α → β) {a₁ a₂ : α}
    (h₁ : a₁ ∈ d.support) (h₂ : a₂ ∈ d.support) (hne : a₁ ≠ a₂) (hf : f a₁ = f a₂) :
    shannon (d.map f) < shannon d := by
  classical
  unfold shannon
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ Real.negMulLog (d.pmf a))]
  refine Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨f a₁, Finset.mem_univ _, ?_⟩
  · simp only [pmf_eq_coe, map_apply]
    exact negMulLog_sum_le _ _ fun a _ ↦ d.nonneg a
  · simp only [pmf_eq_coe, map_apply]
    set s := Finset.univ.filter (fun a ↦ f a = f a₁) with hs
    have ha₁ : a₁ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have ha₂ : a₂ ∈ s.erase a₁ :=
      Finset.mem_erase.2 ⟨hne.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.symm⟩⟩
    rw [← Finset.add_sum_erase s (fun a ↦ d a) ha₁,
      ← Finset.add_sum_erase s (fun a ↦ Real.negMulLog (d a)) ha₁]
    try dsimp only
    have hp₁ : 0 < d a₁ := (mem_support d).1 h₁
    have hrest : 0 < ∑ a ∈ s.erase a₁, d a :=
      lt_of_lt_of_le ((mem_support d).1 h₂)
        (Finset.single_le_sum (f := fun a ↦ d a) (fun a _ ↦ d.nonneg a) ha₂)
    have hlt := negMulLog_add_lt hp₁ hrest
    have hle : Real.negMulLog (∑ a ∈ s.erase a₁, d a) ≤
        ∑ a ∈ s.erase a₁, Real.negMulLog (d a) :=
      negMulLog_sum_le _ _ fun a _ ↦ d.nonneg a
    linarith

/-- **Lossless coarsening criterion, exact.** A pushforward keeps the entropy exactly when the
map is injective on the support. -/
theorem shannon_map_eq_iff_injOn (d : FinDist α) (f : α → β) :
    shannon (d.map f) = shannon d ↔ Set.InjOn f d.support := by
  refine ⟨fun h ↦ ?_, shannon_map_of_injOn d f⟩
  intro a₁ h₁ a₂ h₂ hf
  by_contra hne
  exact (shannon_map_lt_of_merge d f h₁ h₂ hne hf).ne h

end Coarsening

/-! ### The difference criterion -/

section Difference

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The difference `X − Y` determines the pair `(X, Y)` on the support. -/
def DiffLossless (d : FinDist (G × G)) : Prop :=
  Set.InjOn (fun e : G × G ↦ e.1 - e.2) d.support

/-- **The difference criterion.** `H(X − Y) = H(X, Y)` exactly when the difference determines the
pair on the support. This is the exact content of the difference-injectivity hypothesis on the
four-slope entropy inequality. -/
theorem shannon_diff_eq_iff (d : FinDist (G × G)) :
    shannon (d.map fun e ↦ e.1 - e.2) = shannon d ↔ DiffLossless d :=
  shannon_map_eq_iff_injOn d _

/-- Without difference-injectivity the identity `H(X − Y) = H(X, Y)` fails: under the uniform law
on `Fin 2 × Fin 2`, the pairs `(0, 0)` and `(1, 1)` share the difference `0`, and the entropy of
the difference drops strictly below that of the pair. -/
theorem diff_entropy_drop_fin_two :
    shannon ((uniform : FinDist (Fin 2 × Fin 2)).map fun e ↦ e.1 - e.2) <
      shannon (uniform : FinDist (Fin 2 × Fin 2)) := by
  refine shannon_map_lt_of_merge _ _ (a₁ := (0, 0)) (a₂ := (1, 1)) ?_ ?_ (by decide) (by decide)
  all_goals
    exact (mem_support _).2 (by
      rw [uniform_pmf]
      exact inv_pos.2 (by exact_mod_cast Fintype.card_pos))

end Difference

end FinDist

end MathEconLib.Probability
