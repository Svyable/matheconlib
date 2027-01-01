/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLibExamples.Choice.RescueCover
import Mathlib.Data.Fintype.Prod

/-!
# The first useful report alphabet for simultaneous losses

At most k bank–asset nodes lose one unit each. With at most k possible
reports there is no saving. At k + 1 reports the exact saving is the
largest whole number of nodes that can be left unfunded per report with
disjoint omissions. One omitted node common to two reports would let a
single loss rule out both, leaving only k - 1 reports to defeat.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I L : Type*} [Fintype I] [Fintype L]

/-- For any selection of one unfunded location per report, the selected
locations form a shock that defeats all reports. At the first possible
alphabet size this forces every such selection to be injective. -/
theorem omission_bound (O : L → Finset I) {k d : ℕ} (hd : 0 < d)
    (hL : Fintype.card L ≤ k + 1) (ho : ∀ l, d ≤ (O l).card)
    (cover : ∀ D : Finset I, D.card ≤ k → ∃ l, Disjoint D (O l)) :
    Fintype.card L = k + 1 ∧ Fintype.card L * d ≤ Fintype.card I := by
  classical
  have test (f : L → I) (hf : ∀ l, f l ∈ O l) :
      k < (Finset.univ.image f).card := by
    by_contra! hc
    obtain ⟨l, hl⟩ := cover _ hc
    exact Finset.disjoint_left.mp hl (Finset.mem_image_of_mem f (Finset.mem_univ l)) (hf l)
  have small (f : L → I) : (Finset.univ.image f).card ≤ Fintype.card L :=
    le_trans Finset.card_image_le (le_of_eq Finset.card_univ)
  choose pick hp using fun l => Finset.card_pos.mp (hd.trans_le (ho l))
  have hl := (test pick hp).trans_le (small pick)
  have disj : (↑(Finset.univ : Finset L) : Set L).PairwiseDisjoint O := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro i ha hb
    let f (l : L) := if i ∈ O l then i else pick l
    have hf (l : L) : f l ∈ O l := by
      unfold f
      split
      · assumption
      · exact hp l
    have heq : (Finset.univ.image f).card = (Finset.univ : Finset L).card := by
      rw [Finset.card_univ]
      have := test f hf
      have := small f
      omega
    exact hne (Finset.card_image_iff.mp heq (Finset.mem_univ a) (Finset.mem_univ b)
      (by simp [f, ha, hb]))
  refine ⟨by omega, ?_⟩
  calc
    _ = ∑ _l : L, d := by simp
    _ ≤ ∑ l, (O l).card := Finset.sum_le_sum fun l _ => ho l
    _ = (Finset.univ.biUnion O).card := (Finset.card_biUnion disj).symm
    _ ≤ _ := Finset.card_le_univ _

/-- Give each report a disjoint block of omitted nodes. A shock which
hits all blocks would supply an injection of the reports into the shock. -/
theorem disjoint_omission_design {k d : ℕ} (hL : k < Fintype.card L)
    (size : Fintype.card L * d ≤ Fintype.card I) :
    ∃ O : L → Finset I, (∀ l, d ≤ (O l).card) ∧
      ∀ D : Finset I, D.card ≤ k → ∃ l, Disjoint D (O l) := by
  classical
  have h : Fintype.card (L × Fin d) ≤ Fintype.card I := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let O (l : L) := Finset.univ.image fun i => e (l, i)
  refine ⟨O, fun l => ?_, fun D hD => ?_⟩
  · have hi : Function.Injective (fun i => e (l, i)) :=
      fun _ _ he => congrArg Prod.snd (e.injective he)
    unfold O
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  · by_contra! hbad
    have hit (l : L) : ∃ j, e (l, j) ∈ D := by
      by_contra! hn
      apply hbad l
      refine Finset.disjoint_left.mpr ?_
      intro i hi ho
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
      exact hn j hi
    choose j hj using hit
    let f (l : L) : D := ⟨e (l, j l), hj l⟩
    have hi : Function.Injective f := by
      intro a b hab
      have he : e (a, j a) = e (b, j b) := congrArg Subtype.val hab
      exact congrArg Prod.fst (e.injective he)
    have hcard := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe] at hcard
    exact (not_le_of_gt hL) (hcard.trans hD)

/-- Exact joint communication and cash threshold through the first useful
alphabet. Below k + 1 reports the regulator must cover every node. At k + 1
reports the maximum integer saving is the node count divided by k + 1,
rounded down. The formula also covers k = 0 and empty networks. -/
theorem shock_report_threshold (B A L : Type*) [Fintype B] [Fintype A] [Fintype L]
    [DecidableEq (B × A)] [Nonempty L] (k K : ℕ) (hL : Fintype.card L ≤ k + 1) :
    ShockInsurable B A L k K ↔ Fintype.card (B × A) ≤ K ∨
      (Fintype.card L = k + 1 ∧
        Fintype.card L * (Fintype.card (B × A) - K) ≤ Fintype.card (B × A)) := by
  rw [shock_insurable_iff]
  constructor
  · rintro ⟨O, ho, cover⟩
    rcases le_or_gt (Fintype.card (B × A)) K with h | h
    · exact Or.inl h
    · exact Or.inr (omission_bound O (Nat.sub_pos_of_lt h) hL ho cover)
  · rintro (h | ⟨he, hs⟩)
    · obtain ⟨l⟩ := ‹Nonempty L›
      exact ⟨fun _ => ∅, fun _ => by rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _,
        fun _ _ => ⟨l, by simp⟩⟩
    · exact disjoint_omission_design (by omega) hs

/-- Eight nodes and two simultaneous shortfalls. A bit buys nothing.
Three messages save exactly two units, even with fractional injections. -/
theorem two_asset_report_test :
    (¬ ShockInsurable (Fin 4) (Fin 2) (Fin 2) 2 ((7 : ℕ) : ℝ)) ∧
      ShockInsurable (Fin 4) (Fin 2) (Fin 3) 2 ((6 : ℕ) : ℝ) ∧
      ¬ ShockInsurable (Fin 4) (Fin 2) (Fin 3) 2 ((5 : ℕ) : ℝ) := by
  rw [shock_report_threshold _ _ _ _ _ (by decide),
    shock_report_threshold _ _ _ _ _ (by decide),
    shock_report_threshold _ _ _ _ _ (by decide)]
  decide

end MathEconLib.Examples.Choice.InterbankClearing
