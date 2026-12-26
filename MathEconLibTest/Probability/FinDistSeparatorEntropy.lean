/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib

/-! # Exact separator entropy regression controls -/

open MathEconLib.Probability.FinDist

namespace SeparatorEntropyTest

noncomputable section

/-- A perfectly correlated fair two-bit law has strictly smaller entropy
than the independent conditional product with the same fair marginals. -/
theorem diagonal_strict_entropy :
    let p : MathEconLib.Probability.FinDist (Fin 2) := uniform
    let f : Fin 2 → Unit := fun _ => ()
    shannon (p.map fun a => (a,a)) < shannon (separatorGlue p p f f) := by
  let p : MathEconLib.Probability.FinDist (Fin 2) := uniform
  let f : Fin 2 → Unit := fun _ => ()
  let r := p.map fun a => (a,a)
  let j := separatorGlue p p f f
  have hp : r.map Prod.fst = p := by
    change (p.map (fun a => (a,a))).map Prod.fst = p
    apply toPMF_injective
    rw [toPMF_map,toPMF_map,PMF.map_comp]
    exact PMF.map_id _
  have hq : r.map Prod.snd = p := by
    change (p.map (fun a => (a,a))).map Prod.snd = p
    apply toPMF_injective
    rw [toPMF_map,toPMF_map,PMF.map_comp]
    exact PMF.map_id _
  have ha : ∀ x ∈ r.support, f x.1 = f x.2 := fun _ _ => rfl
  apply lt_of_le_of_ne (shannon_le_separatorGlue p p f f rfl r hp hq ha)
  intro he
  have heq := (shannon_eq_separatorGlue_iff p p f f rfl r hp hq ha).1 he
  have hr0 : r.pmf (0,1) = 0 := by
    change (p.map (fun a => (a,a))) (0,1) = 0
    rw [map_apply,Finset.sum_filter,Fin.sum_univ_two]
    simp
  have hs : (p.map f).pmf () = 1 := by
    change p.map f () = 1
    rw [map_apply,Finset.sum_filter]
    simp [f]
  have hj : j.pmf (0,1) = 1/4 := by
    change (separatorGlue p p f f).pmf (0,1) = 1/4
    rw [separatorGlue_pmf p p f f rfl,ite_eq_left rfl]
    change p.pmf 0 * p.pmf 1 / (p.map f).pmf () = _
    rw [hs]
    norm_num [p,uniform_pmf]
  have hm : r.pmf (0,1) = j.pmf (0,1) := congrArg (fun d => d.pmf (0,1)) heq
  rw [hr0,hj] at hm
  norm_num at hm

/-- A zero-mass true separator from two deterministic false laws stays zero. -/
theorem null_separator :
    (separatorGlue (pure false) (pure false) id id).pmf (true,true) = 0 := by
  rw [separatorGlue_pmf _ _ _ _ rfl]
  simp

end
end SeparatorEntropyTest

#print axioms MathEconLib.Probability.FinDist.separatorGlue_pmf
#print axioms MathEconLib.Probability.FinDist.separatorGlue_map_fst
#print axioms MathEconLib.Probability.FinDist.separatorGlue_swap_pmf
#print axioms MathEconLib.Probability.FinDist.separatorGlue_map_snd
#print axioms MathEconLib.Probability.FinDist.separatorGlue_support_agrees
#print axioms MathEconLib.Probability.FinDist.separatorGlue_support_contains
#print axioms MathEconLib.Probability.FinDist.separatorGlue_kl_identity
#print axioms MathEconLib.Probability.FinDist.shannon_separatorGlue
#print axioms MathEconLib.Probability.FinDist.shannon_le_separatorGlue
#print axioms MathEconLib.Probability.FinDist.shannon_eq_separatorGlue_iff
#print axioms SeparatorEntropyTest.diagonal_strict_entropy
#print axioms SeparatorEntropyTest.null_separator
