import MathEconLib.Matching.Contracts.StableOrder

/-! # Contract sets along increasing sequences of stable outcomes -/

open MathEconLib.Matching

variable {B S X : Type*} {M : Market B S X} {hs : M.Substitutable}

variable (hc : M.Consistent)

/-- Arbitrary-pivot extension of Wang's endpoint-count test. Held uncompiled. -/
theorem audit1974_pivot_bound {k : ℕ} (f : Fin (k + 1) → M.StableOutcomes hs hc) (hf : StrictMono f)
    (hU : (⋃ i, (f i).outcome).Finite) (b : Fin (k + 1)) :
    k + (f b).outcome.ncard ≤ (⋃ i, (f i).outcome).ncard := by
  let U := ⋃ i, (f i).outcome
  have count (b : Fin (k + 1)) (x : Fin k → X) (hinj : Function.Injective x)
      (hx : ∀ i, x i ∈ U \ (f b).outcome) :
      k + (f b).outcome.ncard ≤ U.ncard := by
    have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) x (fun i _ ↦ hx i)
      hinj.injOn (hU.subset Set.sdiff_subset)
    rw [Set.ncard_univ, Nat.card_fin] at h
    exact (Nat.add_le_add_right h _).trans_eq
      (Set.ncard_sdiff_add_ncard_of_subset (Set.subset_iUnion (fun i ↦ (f i).outcome) b) hU)
  have step (i : Fin k) := hf (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have gain (i : Fin k) := Set.not_subset.mp
    (mt (Market.StableOutcomes.outcome_subset_iff hc).mp (step i).ne')
  choose y hy hprev using gain
  have earlier (i : Fin k) (j : Fin (k + 1)) (h : j ≤ i.castSucc) :
      y i ∉ (f j).outcome := fun e ↦ hprev i
    (Market.FixedPointStates.outcome_inter_subset_of_le (hf.monotone h) (step i).le ⟨e, hy i⟩)
  choose x hx hlost using fun i ↦ Market.StableOutcomes.exists_permanent_loss_of_lt hc (step i)
  have hinjY : Function.Injective y := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (earlier j i.succ h (eq ▸ hy i)).elim
    · exact h
    · exact (earlier i j.succ h (eq.symm ▸ hy j)).elim
  have hinjX : Function.Injective x := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (hlost i (f j.castSucc) (hf.monotone h) (eq.symm ▸ hx j)).elim
    · exact h
    · exact (hlost j (f i.castSucc) (hf.monotone h) (eq ▸ hx i)).elim
  have cross (i j : Fin k) (hi : i.castSucc < b) (hj : b ≤ j.castSucc) :
      x i ≠ y j := by
    intro e
    have hmid : x i ∈ (f b).outcome :=
      Market.FixedPointStates.outcome_inter_subset_of_le (hf.monotone hi.le)
        (hf.monotone (hj.trans (Fin.castSucc_lt_succ j).le)) ⟨hx i, e.symm ▸ hy j⟩
    exact hlost i _ (hf.monotone (show i.succ ≤ b from hi)) hmid
  let w (i : Fin k) := if i.castSucc < b then x i else y i
  apply count b w
  · intro i j he
    by_cases hi : i.castSucc < b <;> by_cases hj : j.castSucc < b
    · apply hinjX
      simpa [w,hi,hj] using he
    · exact (cross i j hi (le_of_not_gt hj) (by simpa [w,hi,hj] using he)).elim
    · exact (cross j i hj (le_of_not_gt hi) (by simpa [w,hi,hj] using he.symm)).elim
    · apply hinjY
      simpa [w,hi,hj] using he
  · intro i
    by_cases hi : i.castSucc < b
    · simpa only [w,if_pos hi] using
        (show x i ∈ U \ (f b).outcome from
          ⟨Set.mem_iUnion.mpr ⟨i.castSucc,hx i⟩,
            hlost i _ (hf.monotone (show i.succ ≤ b from hi))⟩)
    · simpa only [w,if_neg hi] using
        (show y i ∈ U \ (f b).outcome from
          ⟨Set.mem_iUnion.mpr ⟨i.succ,hy i⟩,earlier i b (le_of_not_gt hi)⟩)

#print axioms audit1974_pivot_bound
