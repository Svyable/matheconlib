/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibTest.Fidelity.ZeroVarianceSourceSpec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fidelity ledger for the zero long-run variance theorems

Each new definition beneath `longRunVariance_eq_zero_iff_coboundary`,
`longRunVariance_eq_zero_iff_zeroCirculation` and `longRunVariance_pos_of_walk` is checked
against the frozen source tests of `ZeroVarianceSourceSpec`, following the Golden Library
verification method (Anthropic and David Jordan, December 2026). The definitions shared with
the Poisson criterion are ledgered in `PoissonLedger` and reused.

Two findings about the frozen tests themselves are recorded as theorems.
* The `witness` clause of `LongRunVarianceSpec` uses an i.i.d. chain, where the increment
  variance equals the stationary variance of the potential, so it passes the stationary
  variance `μ(v²) - (μv)²` (`stationaryVariance_passes_witness`); the `absorbing` clause
  catches it.
* The `witness` clause of `SupportWalkSpec` is a closed walk, where charging the states left
  and charging the states entered agree, so it passes the arrival-charged walk
  (`arrivalWalk_passes_witness`); the `formula` clause catches it on an open walk.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Fidelity

open MathEconLib.Probability

/-! ### Computing -/

theorem zv_pure_pos {a b : S} (h : 0 < (FinDist.pure a).pmf b) : b = a := by
  by_contra hne
  rw [FinDist.pure_pmf_of_ne (Ne.symm hne)] at h
  exact lt_irrefl _ h

theorem zvHalf_pmf : zvHalf.pmf = ![1 / 2, 1 / 2, 0] := rfl

theorem zvHalf_apply (i : S) : zvHalf i = ![1 / 2, 1 / 2, 0] i := rfl

/-- A walk appended by one state ends there. -/
theorem srcEnd_concat (i : S) (l : List S) (k : S) : srcEnd i (l ++ [k]) = k := by
  simp only [srcEnd]
  exact List.getLast_concat (l := i :: l)

/-- Appending a state charges the state left. -/
theorem srcCharge_concat (c : S → ℝ) (i : S) (l : List S) (k : S) :
    srcCharge c i (l ++ [k]) = srcCharge c i l + c (srcEnd i l) := by
  have h := List.dropLast_append_getLast (List.cons_ne_nil i l)
  simp only [srcCharge, srcEnd]
  rw [show i :: (l ++ [k]) = (i :: l) ++ [k] from rfl, List.dropLast_concat]
  conv_lhs => rw [← h]
  rw [List.map_append, List.sum_append]
  simp

theorem isChain_concat_iff (P : S → FinDist S) (i : S) (l : List S) (k : S) :
    List.IsChain (Step P) (i :: (l ++ [k])) ↔
      List.IsChain (Step P) (i :: l) ∧ Step P (srcEnd i l) k := by
  rw [show i :: (l ++ [k]) = (i :: l) ++ [k] from rfl, List.isChain_append]
  simp [srcEnd, List.getLast?_eq_some_getLast (List.cons_ne_nil i l)]

/-- The library's inductive walks are the source's lists of positive-probability steps. -/
theorem supportWalk_iff (P : S → FinDist S) (c : S → ℝ) (i k : S) (s : ℝ) :
    SupportWalk P c i k s ↔
      ∃ l : List S, List.IsChain (Step P) (i :: l) ∧ srcEnd i l = k ∧ srcCharge c i l = s := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], List.isChain_singleton i, rfl, by simp [srcCharge]⟩
    | @tail j k s _ hjk ih =>
      obtain ⟨l, hl, he, hc⟩ := ih
      refine ⟨l ++ [k], (isChain_concat_iff P i l k).2 ⟨hl, he ▸ hjk⟩, srcEnd_concat i l k, ?_⟩
      rw [srcCharge_concat, hc, he]
  · rintro ⟨l, hl, he, hc⟩
    induction l using List.reverseRecOn generalizing k s with
    | nil =>
      obtain rfl : i = k := he
      obtain rfl : (0 : ℝ) = s := by simpa [srcCharge] using hc
      exact SupportWalk.refl
    | append_singleton l k' ih =>
      obtain ⟨hl', hstep⟩ := (isChain_concat_iff P i l k').1 hl
      rw [srcEnd_concat] at he
      subst he
      rw [srcCharge_concat] at hc
      subst hc
      exact (ih (srcEnd i l) (srcCharge c i l) hl' rfl rfl).tail hstep

/-! ### The library definitions meet the source tests -/

theorem stepVariance_formula (P : S → FinDist S) (v : S → ℝ) (i : S) :
    stepVariance P v i = ∑ j, (P i).pmf j * (v j - ∑ k, (P i).pmf k * v k) ^ 2 := by
  simp only [stepVariance, FinDist.expect_eq_sum, smul_eq_mul]

theorem stepVariance_meets_source : StepVarianceSpec stepVariance where
  formula := stepVariance_formula
  moments P v i := by
    rw [stepVariance_formula]
    set m := ∑ k, (P i).pmf k * v k
    have h : ∀ j, (P i).pmf j * (v j - m) ^ 2 =
        (P i).pmf j * v j ^ 2 - 2 * m * ((P i).pmf j * v j) + m ^ 2 * (P i).pmf j := by
      intro j; ring
    rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, (P i).sum_one]
    ring
  shift P v c i := by
    rw [stepVariance_formula, stepVariance_formula]
    have h : ∑ k, (P i).pmf k * (v k + c) = ∑ k, (P i).pmf k * v k + c := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (P i).sum_one, one_mul]
    rw [h]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  witness := by
    rw [stepVariance_formula]
    simp only [FinDist.pmf_eq_coe, zvHalf_apply, Fin.sum_univ_three]
    norm_num

theorem longRunVariance_meets_source : LongRunVarianceSpec longRunVariance where
  formula μ P v := by
    simp only [longRunVariance, FinDist.expect_eq_sum, smul_eq_mul, stepVariance_formula]
  absorbing μ v := by
    have h : stepVariance FinDist.pure v = fun _ ↦ 0 := funext fun i ↦ by
      simp [stepVariance, FinDist.expect_pure]
    rw [longRunVariance, h, FinDist.expect_const]
  witness := by
    simp only [longRunVariance, FinDist.expect_eq_sum, smul_eq_mul, stepVariance_formula,
      FinDist.pmf_eq_coe, zvHalf_apply, Fin.sum_univ_three]
    norm_num

theorem supportWalk_meets_source : SupportWalkSpec SupportWalk where
  formula := supportWalk_iff
  stay _ _ _ := SupportWalk.refl
  witness := by
    have h : ∀ j : S, 0 < (zvCycle j).pmf (j + 1) := fun j ↦ by simp [zvCycle]
    have hw := ((SupportWalk.refl (P := zvCycle) (c := ![1, 2, 3]) (i := 0) |>.tail
      (h 0)).tail (h 1)).tail (h 2)
    convert hw using 1
    · decide
    · norm_num

theorem zeroCirculation_iff (μ : FinDist S) (P : S → FinDist S) (c : S → ℝ) :
    ZeroCirculation μ P c ↔ ∀ i, 0 < μ.pmf i → ∀ l : List S,
      List.IsChain (Step P) (i :: l) → srcEnd i l = i → srcCharge c i l = 0 := by
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ⟨fun h l hl he ↦ ?_, fun h s hs ↦ ?_⟩
  · exact h _ ((supportWalk_iff P c i i _).2 ⟨l, hl, he, rfl⟩)
  · obtain ⟨l, hl, he, rfl⟩ := (supportWalk_iff P c i i s).1 hs
    exact h l hl he

/-- On the three-cycle the charges `(1, -1, 0)` telescope against `φ = (0, -1, 0)`. -/
theorem cycle_telescope {i k : S} {s : ℝ} (h : SupportWalk zvCycle ![1, -1, 0] i k s) :
    s = ![0, -1, 0] i - ![0, -1, 0] k := by
  induction h with
  | refl => ring
  | @tail j k s _ hjk ih =>
    obtain rfl := zv_pure_pos hjk
    rw [ih]
    fin_cases j <;> simp

/-- From the absorbing state `1` of the swap chain every walk stays put uncharged. -/
theorem swap_stays {k : S} {s : ℝ} (h : SupportWalk zvSwap ![5, 0, 0] 1 k s) :
    k = 1 ∧ s = 0 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @tail j k s _ hjk ih =>
    obtain ⟨rfl, rfl⟩ := ih
    obtain rfl := zv_pure_pos (a := 1) hjk
    simp

theorem cycle_charged_walk : SupportWalk zvCycle ![1, 0, 0] 0 0 1 := by
  have h : ∀ j : S, 0 < (zvCycle j).pmf (j + 1) := fun j ↦ by simp [zvCycle]
  have hw := ((SupportWalk.refl (P := zvCycle) (c := ![1, 0, 0]) (i := 0) |>.tail
    (h 0)).tail (h 1)).tail (h 2)
  convert hw using 1
  · decide
  · norm_num

theorem uniform_pos (i : S) : 0 < (FinDist.uniform : FinDist S).pmf i := by
  simp

theorem zeroCirculation_meets_source : ZeroCirculationSpec ZeroCirculation where
  formula := zeroCirculation_iff
  cycle_balanced i _ s hs := by rw [cycle_telescope hs, sub_self]
  cycle_charged h := by
    have := h 0 (uniform_pos 0) 1 cycle_charged_walk
    norm_num at this
  off_support i hi s hs := by
    obtain rfl := zv_pure_pos hi
    exact (swap_stays hs).2

/-! ### Planted wrong definitions fail the source tests -/

/-- Planted: the second moment, without centring. -/
noncomputable def uncentred (P : S → FinDist S) (v : S → ℝ) (i : S) : ℝ :=
  ∑ j, (P i).pmf j * v j ^ 2

theorem uncentred_caught : ¬ StepVarianceSpec uncentred := fun h ↦ by
  have := h.witness
  simp only [uncentred, FinDist.pmf_eq_coe, zvHalf_apply, Fin.sum_univ_three] at this
  norm_num at this

/-- Planted: the stationary variance of the potential, `μ(v²) - (μv)²`. -/
noncomputable def stationaryVariance (μ : FinDist S) (_P : S → FinDist S) (v : S → ℝ) : ℝ :=
  ∑ i, μ.pmf i * v i ^ 2 - (∑ i, μ.pmf i * v i) ^ 2

theorem stationaryVariance_caught : ¬ LongRunVarianceSpec stationaryVariance := fun h ↦ by
  have := h.absorbing zvHalf ![0, 1, 7]
  simp only [stationaryVariance, FinDist.pmf_eq_coe, zvHalf_apply, Fin.sum_univ_three] at this
  norm_num at this

/-- Finding: the i.i.d. witness cannot tell the increment variance from the stationary one. -/
theorem stationaryVariance_passes_witness :
    stationaryVariance zvHalf (fun _ ↦ zvHalf) ![0, 1, 7] = 1 / 4 := by
  simp only [stationaryVariance, FinDist.pmf_eq_coe, zvHalf_apply, Fin.sum_univ_three]
  norm_num

/-- Planted: walks charged at the states they enter. -/
inductive ArrivalWalk (P : S → FinDist S) (c : S → ℝ) (i : S) : S → ℝ → Prop
  | refl : ArrivalWalk P c i i 0
  | tail {j k : S} {s : ℝ} : ArrivalWalk P c i j s → 0 < (P j).pmf k →
      ArrivalWalk P c i k (s + c k)

/-- Finding: on the closed witness walk the two charging conventions agree. -/
theorem arrivalWalk_passes_witness : ArrivalWalk zvCycle ![1, 2, 3] 0 0 6 := by
  have h : ∀ j : S, 0 < (zvCycle j).pmf (j + 1) := fun j ↦ by simp [zvCycle]
  have hw := ((ArrivalWalk.refl (P := zvCycle) (c := ![1, 2, 3]) (i := 0) |>.tail
    (h 0)).tail (h 1)).tail (h 2)
  convert hw using 1
  · decide
  · norm_num

/-- State `0` drops into the absorbing state `1`; state `2` is absorbing. -/
noncomputable def zvDrop : S → FinDist S := ![FinDist.pure 1, FinDist.pure 1, FinDist.pure 2]

theorem drop_walk {k : S} {s : ℝ} (h : SupportWalk zvDrop ![1, 0, 0] 0 k s) :
    (k = 0 ∧ s = 0) ∨ (k = 1 ∧ s = 1) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @tail j k s _ hjk ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := zv_pure_pos (a := 1) hjk
      right; norm_num
    · obtain rfl := zv_pure_pos (a := 1) hjk
      right; norm_num

theorem arrivalWalk_caught : ¬ SupportWalkSpec ArrivalWalk := fun h ↦ by
  have ha : ArrivalWalk zvDrop ![1, 0, 0] 0 1 0 := by
    have hw := (ArrivalWalk.refl (P := zvDrop) (c := ![1, 0, 0]) (i := 0)).tail
      (k := 1) (by simp [zvDrop])
    convert hw using 1
    norm_num
  have hs : SupportWalk zvDrop ![1, 0, 0] 0 1 0 :=
    (supportWalk_iff _ _ _ _ _).2 ((h.formula _ _ _ _ _).1 ha)
  rcases drop_walk hs with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 (by decide)
  · norm_num at h2

/-- Planted: zero circulation on every closed walk, ignoring the support of `μ`. -/
def allWalks (_μ : FinDist S) (P : S → FinDist S) (c : S → ℝ) : Prop :=
  ∀ i s, SupportWalk P c i i s → s = 0

theorem allWalks_caught : ¬ ZeroCirculationSpec allWalks := fun h ↦ by
  have h02 : 0 < (zvSwap 0).pmf 2 := by simp [zvSwap]
  have h20 : 0 < (zvSwap 2).pmf 0 := by simp [zvSwap]
  have hw := ((SupportWalk.refl (P := zvSwap) (c := ![5, 0, 0]) (i := 0)).tail h02).tail h20
  have := h.off_support 0 _ hw
  norm_num at this

/-! ### Summary -/

theorem zeroVariance_definitions_meet_sources :
    StepVarianceSpec stepVariance ∧ LongRunVarianceSpec longRunVariance ∧
      SupportWalkSpec SupportWalk ∧ ZeroCirculationSpec ZeroCirculation :=
  ⟨stepVariance_meets_source, longRunVariance_meets_source, supportWalk_meets_source,
    zeroCirculation_meets_source⟩

theorem zeroVariance_planted_definitions_caught :
    ¬ StepVarianceSpec uncentred ∧ ¬ LongRunVarianceSpec stationaryVariance ∧
      ¬ SupportWalkSpec ArrivalWalk ∧ ¬ ZeroCirculationSpec allWalks :=
  ⟨uncentred_caught, stationaryVariance_caught, arrivalWalk_caught, allWalks_caught⟩

end MathEconLib.Probability.FinDist.Fidelity

end
