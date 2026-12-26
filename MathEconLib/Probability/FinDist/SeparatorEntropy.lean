/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ShannonEntropy
public import MathEconLib.Probability.FinDist.ConditionalOn

/-!
# Maximum entropy gluing across a finite separator

The conditional product of two finite laws with a shared separator marginal
preserves both laws. Its entropy is the sum of the local entropies minus
the separator entropy. Every other agreement-supported coupling with the
same marginals loses exactly its Kullback–Leibler divergence from this law.

## Main definitions

* `FinDist.separatorGlue`: conditional-product joint law.

## Main statements

* `FinDist.separatorGlue_map_fst`, `FinDist.separatorGlue_map_snd`: exact marginals.
* `FinDist.separatorGlue_kl_identity`: exact entropy deficit as native KL.
* `FinDist.shannon_separatorGlue`: separator inclusion-exclusion.
* `FinDist.shannon_le_separatorGlue`, `FinDist.shannon_eq_separatorGlue_iff`: optimality
  and uniqueness.

## Tags

finite distributions, maximum entropy, separator, conditional independence, KL divergence
-/

@[expose] public noncomputable section

open Finset BigOperators

namespace MathEconLib.Probability.FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The conditional-product coupling via the existing totalized conditional
law. Null conditioning events are weighted by zero under separator agreement. -/
def separatorGlue (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ) :
    FinDist (α × β) :=
  compProd p (fun a => q.conditionalOnOrSelf {b | g b = f a})

omit [DecidableEq α] in
private lemma map_pmf_apply (p : FinDist α) (f : α → β) (b : β) :
    (p.map f).pmf b = ∑ a with f a = b, p.pmf a :=
  map_apply p f b

omit [DecidableEq α] in
private lemma separator_event_mass (p : FinDist α) (f : α → γ) (c : γ) :
    p.probEvent {a | f a = c} = (p.map f).pmf c := by
  rw [probEvent_eq_sum_filter,map_pmf_apply]
  rfl

omit [DecidableEq α] in
private lemma pmf_le_separator (p : FinDist α) (f : α → γ) (a : α) :
    p.pmf a ≤ (p.map f).pmf (f a) := by
  rw [← separator_event_mass]
  exact p.pmf_le_probEvent _ rfl

omit [DecidableEq α] [DecidableEq β] in
/-- On matching separators the joint mass is the product divided by the
common separator mass, including zero fibers. Off the matching set it is zero. -/
lemma separatorGlue_pmf (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) (b : β) :
    (separatorGlue p q f g).pmf (a,b) =
      if f a = g b then p.pmf a * q.pmf b / (p.map f).pmf (f a) else 0 := by
  have hm : q.probEvent {b | g b = f a} = (p.map f).pmf (f a) := by
    rw [separator_event_mass, h]
  by_cases hzero : (p.map f).pmf (f a) = 0
  · have hp0 : p.pmf a = 0 := le_antisymm (hzero ▸ pmf_le_separator p f a) (p.nonneg a)
    rw [separatorGlue,compProd_pmf,hp0,zero_mul]
    split_ifs <;> simp
  · have hpos : 0 < q.probEvent {b | g b = f a} := by
      rw [hm]
      exact lt_of_le_of_ne ((p.map f).nonneg (f a)) (Ne.symm hzero)
    have hc : (q.conditionalOn {b | g b = f a} hpos).pmf b =
        q.condProb {b | g b = f a} b := conditionalOn_apply q _ hpos b
    rw [separatorGlue,compProd_pmf,← conditionalOn_eq_conditionalOnOrSelf q _ hpos,hc,
      condProb_eq_ite]
    have hmpos : 0 < (p.map f).pmf (f a) := hm ▸ hpos
    simp only [Set.mem_ofPred_eq,hm,hmpos,and_true]
    by_cases he : f a = g b
    · rw [ite_eq_left he,ite_eq_left he.symm,mul_div_assoc]
      rfl
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he),mul_zero]

omit [DecidableEq β] in
private lemma map_fst_mass (r : FinDist (α × β)) (a : α) :
    (r.map Prod.fst).pmf a = ∑ b, r.pmf (a,b) := by
  rw [map_pmf_apply,Finset.sum_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ x : α, if x=a then ∑ y : β, r.pmf (x,y) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp_all
    _ = _ := by simp

omit [DecidableEq α] in
private lemma map_snd_mass (r : FinDist (α × β)) (b : β) :
    (r.map Prod.snd).pmf b = ∑ a, r.pmf (a,b) := by
  rw [map_pmf_apply,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ y : β, if y=b then ∑ x : α, r.pmf (x,y) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp_all
    _ = _ := by simp

omit [DecidableEq β] [Fintype γ] in
/-- The first marginal is preserved by the normalized second-stage law. -/
lemma separatorGlue_map_fst (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ) :
    (separatorGlue p q f g).map Prod.fst = p := by
  ext a
  change ((separatorGlue p q f g).map Prod.fst).pmf a = p.pmf a
  rw [map_fst_mass,separatorGlue]
  simp only [compProd_pmf]
  rw [← Finset.mul_sum,(q.conditionalOnOrSelf {b | g b = f a}).sum_one,mul_one]

omit [DecidableEq α] [DecidableEq β] in
/-- The conditional-product mass is symmetric when separator laws agree. -/
lemma separatorGlue_swap_pmf (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) (b : β) :
    (separatorGlue p q f g).pmf (a,b) = (separatorGlue q p g f).pmf (b,a) := by
  rw [separatorGlue_pmf p q f g h,separatorGlue_pmf q p g f h.symm]
  by_cases he : f a = g b
  · rw [ite_eq_left he,ite_eq_left he.symm,h,he,mul_comm]
  · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]

omit [DecidableEq α] in
/-- The second marginal is exact under agreement of the separator laws. -/
lemma separatorGlue_map_snd (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : (separatorGlue p q f g).map Prod.snd = q := by
  ext b
  change ((separatorGlue p q f g).map Prod.snd).pmf b = q.pmf b
  rw [map_snd_mass]
  simp_rw [separatorGlue_swap_pmf p q f g h]
  rw [← map_fst_mass,separatorGlue_map_fst]

omit [DecidableEq α] [DecidableEq β] in
/-- The glued law charges only pairs with matching separators. -/
lemma separatorGlue_support_agrees (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : ∀ x ∈ (separatorGlue p q f g).support, f x.1 = g x.2 := by
  rintro ⟨a,b⟩ hx
  have hp := (mem_support _).1 hx
  rw [separatorGlue_pmf p q f g h] at hp
  by_contra hn
  rw [ite_eq_right hn] at hp
  exact (lt_irrefl 0) hp

omit [DecidableEq β] in
private lemma joint_atom_le_fst (r : FinDist (α × β)) (a : α) (b : β) :
    r.pmf (a,b) ≤ (r.map Prod.fst).pmf a := by
  rw [map_fst_mass]
  exact Finset.single_le_sum (f := fun y => r.pmf (a,y)) (fun y _ => r.nonneg (a,y)) (mem_univ b)

omit [DecidableEq α] in
private lemma joint_atom_le_snd (r : FinDist (α × β)) (a : α) (b : β) :
    r.pmf (a,b) ≤ (r.map Prod.snd).pmf b := by
  rw [map_snd_mass]
  exact Finset.single_le_sum (f := fun x => r.pmf (x,b)) (fun x _ => r.nonneg (x,b)) (mem_univ a)

/-- Every admissible coupling is supported on the conditional product.
Thus its real KL from the latter is always well-defined, even with null fibers. -/
lemma separatorGlue_support_contains (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (r : FinDist (α × β))
    (hp : r.map Prod.fst = p) (hq : r.map Prod.snd = q)
    (ha : ∀ x ∈ r.support, f x.1 = g x.2) :
    r.support ⊆ (separatorGlue p q f g).support := by
  rintro ⟨a,b⟩ hx
  have hr := (mem_support r).1 hx
  have hp' : 0 < p.pmf a := hr.trans_le (hp ▸ joint_atom_le_fst r a b)
  have hq' : 0 < q.pmf b := hr.trans_le (hq ▸ joint_atom_le_snd r a b)
  apply (mem_support _).2
  rw [separatorGlue_pmf p q f g h,ite_eq_left (ha _ hx)]
  exact div_pos (mul_pos hp' hq') (hp'.trans_le (pmf_le_separator p f a))

omit [DecidableEq α] in
private lemma expect_log_self (p : FinDist α) :
    p.expect (fun a => Real.log (p.pmf a)) = -shannon p := by
  rw [expect_eq_sum,shannon,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [Real.negMulLog,smul_eq_mul]

omit [DecidableEq α] in
private lemma sum_log_map (p : FinDist α) (f : α → β) (v : FinDist β) (h : p.map f = v) :
    ∑ a, p.pmf a * Real.log (v.pmf (f a)) = -shannon v := by
  calc
    _ = (p.map f).expect (fun b => Real.log (v.pmf b)) := by
      rw [expect_map,expect_eq_sum]
      rfl
    _ = _ := by rw [h,expect_log_self]

/-- The finite KL deficit is EXACTLY local entropies minus separator entropy
minus the candidate joint entropy. Uses native support-safe KL and Shannon. -/
theorem separatorGlue_kl_identity (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (r : FinDist (α × β))
    (hp : r.map Prod.fst = p) (hq : r.map Prod.snd = q)
    (ha : ∀ x ∈ r.support, f x.1 = g x.2) :
    klDivReal r (separatorGlue p q f g) (separatorGlue_support_contains p q f g h r hp hq ha) =
      shannon p + shannon q - shannon (p.map f) - shannon r := by
  have hterm (x : α × β) :
      r.pmf x * Real.log (r.pmf x / (separatorGlue p q f g).pmf x) =
        r.pmf x * Real.log (r.pmf x) - r.pmf x * Real.log (p.pmf x.1) -
          r.pmf x * Real.log (q.pmf x.2) + r.pmf x * Real.log ((p.map f).pmf (f x.1)) := by
    rcases eq_or_lt_of_le (r.nonneg x) with hzero | hpos
    · rw [← hzero]
      simp
    · have hx := (mem_support r).2 hpos
      have hP : 0 < p.pmf x.1 := hpos.trans_le (hp ▸ joint_atom_le_fst r x.1 x.2)
      have hQ : 0 < q.pmf x.2 := hpos.trans_le (hq ▸ joint_atom_le_snd r x.1 x.2)
      have hM := hP.trans_le (pmf_le_separator p f x.1)
      have hJ := (mem_support _).1 (separatorGlue_support_contains p q f g h r hp hq ha hx)
      rw [Real.log_div hpos.ne' hJ.ne',separatorGlue_pmf p q f g h,ite_eq_left (ha x hx),
        Real.log_div (mul_pos hP hQ).ne' hM.ne',Real.log_mul hP.ne' hQ.ne']
      ring
  have hrLog : ∑ x, r.pmf x * Real.log (r.pmf x) = -shannon r := by
    simpa [expect_eq_sum,smul_eq_mul] using expect_log_self r
  have hpLog := sum_log_map r Prod.fst p hp
  have hqLog := sum_log_map r Prod.snd q hq
  have hsLog : ∑ x : α × β, r.pmf x * Real.log ((p.map f).pmf (f x.1)) = -shannon (p.map f) := by
    calc
      _ = (r.map Prod.fst).expect (fun a => Real.log ((p.map f).pmf (f a))) := by
        rw [expect_map,expect_eq_sum]
        rfl
      _ = (p.map f).expect (fun c => Real.log ((p.map f).pmf c)) := by
        rw [hp,expect_map]
        rfl
      _ = _ := expect_log_self _
  rw [klDivReal_eq_sum]
  simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,hrLog,hpLog,hqLog,hsLog]
  ring

omit [DecidableEq α] [DecidableEq β] in
/-- Inclusion-exclusion entropy of the conditional product. -/
theorem shannon_separatorGlue (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) :
    shannon (separatorGlue p q f g) = shannon p + shannon q - shannon (p.map f) := by
  classical
  have hk := separatorGlue_kl_identity p q f g h (separatorGlue p q f g)
    (separatorGlue_map_fst p q f g) (separatorGlue_map_snd p q f g h)
    (separatorGlue_support_agrees p q f g h)
  rw [klDivReal_self] at hk
  linarith

/-- The conditional-product joint maximizes entropy among matching couplings
with fixed exact marginals. -/
theorem shannon_le_separatorGlue (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (r : FinDist (α × β))
    (hp : r.map Prod.fst = p) (hq : r.map Prod.snd = q)
    (ha : ∀ x ∈ r.support, f x.1 = g x.2) :
    shannon r ≤ shannon (separatorGlue p q f g) := by
  have hk := klDivReal_nonneg r (separatorGlue p q f g)
    (separatorGlue_support_contains p q f g h r hp hq ha)
  rw [separatorGlue_kl_identity p q f g h r hp hq ha,← shannon_separatorGlue p q f g h] at hk
  linarith

/-- The entropy optimizer is unique, including all null fibers. -/
theorem shannon_eq_separatorGlue_iff (p : FinDist α) (q : FinDist β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (r : FinDist (α × β))
    (hp : r.map Prod.fst = p) (hq : r.map Prod.snd = q)
    (ha : ∀ x ∈ r.support, f x.1 = g x.2) :
    shannon r = shannon (separatorGlue p q f g) ↔ r = separatorGlue p q f g := by
  constructor
  · intro he
    apply (klDivReal_eq_zero_iff r (separatorGlue p q f g)
      (separatorGlue_support_contains p q f g h r hp hq ha)).1
    rw [separatorGlue_kl_identity p q f g h r hp hq ha,← shannon_separatorGlue p q f g h,he]
    ring
  · rintro rfl
    rfl

end MathEconLib.Probability.FinDist
