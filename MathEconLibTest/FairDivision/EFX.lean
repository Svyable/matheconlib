import MathEconLib.FairDivision.EFX

open MathEconLib.FairDivision

-- Giving both goods to one agent fails strong EFX. Removing the worthless
-- good leaves a valuable good, even though removing the valuable one works.
example : ¬ IsEFX (fun (_ : Bool) (g : Bool) ↦ if g then 1 else 0)
    (fun _ ↦ true) := by
  intro h
  have he := h false true false (by simp [bundle])
  simp [bundle, value, Fintype.univ_bool] at he
  exact one_pos.not_ge he

-- With one good, any owner works, including when some agents value it at zero.
example {I : Type*} [DecidableEq I] (v : I → Unit → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (a : Unit → I) : IsEFX v a := by
  intro i j g _
  have h : (bundle a j).erase g = ∅ := by
    ext x
    simp [Subsingleton.elim x g]
  rw [h]
  simpa [value] using Finset.sum_nonneg (s := bundle a i) (fun g _ ↦ hv i g)
